module

public import AdmissibleEuler.FourierSolenoidal
public import AdmissibleEuler.TimeSeparatedTests
public import Mathlib.Topology.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Smooth representatives in the actual solenoidal Hilbert space

The dense test domain needed in the final existence argument is a real
submodule of the existing gradient-kernel space H. Membership means that
the actual L² class has a smooth periodic, pointwise divergence-free
representative. Closure under addition and scalars is proved for those
representatives, not replaced by an abstract span without regularity.

Finite Fourier approximations preserve H by FourierSolenoidal, and their
already proved ambient convergence gives density in H with its inherited
norm topology. Frequency zero is retained. The construction imposes no
dimension restriction and supplies no evolution equation.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped ContDiff BigOperators Topology

/-- Addition commutes with the genuine descended derivative of smooth
torus fields. -/
theorem spatialDerivative_add_smooth {d : ℕ}
    (f g : Torus d → SpatialVector d)
    (hf : ContDiff ℝ ∞ (fun x : SpatialVector d => f (torusProjection d x)))
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (y : Torus d) :
    spatialDerivative (fun x => f x + g x) y =
      spatialDerivative f y + spatialDerivative g y := by
  have hf' : HasFDerivAt (fun x : SpatialVector d => f (torusProjection d x))
      (spatialDerivative f y) (torusRepresentative y) := by
    simpa only [torusProjection_representative] using
      spatialDerivative_hasFDerivAt f hf (torusRepresentative y)
  have hg' : HasFDerivAt (fun x : SpatialVector d => g (torusProjection d x))
      (spatialDerivative g y) (torusRepresentative y) := by
    simpa only [torusProjection_representative] using
      spatialDerivative_hasFDerivAt g hg (torusRepresentative y)
  have hadd := (hf'.add hg').fderiv
  have heq :
      (fun x : SpatialVector d => f (torusProjection d x)) +
        (fun x : SpatialVector d => g (torusProjection d x)) =
      fun x : SpatialVector d => f (torusProjection d x) + g (torusProjection d x) := by
    funext x
    rfl
  rw [heq] at hadd
  exact hadd

/-- Divergence is additive on actual smooth periodic fields. -/
theorem spatialDivergence_add_smooth {d : ℕ}
    (f g : Torus d → SpatialVector d)
    (hf : ContDiff ℝ ∞ (fun x : SpatialVector d => f (torusProjection d x)))
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (y : Torus d) :
    spatialDivergence (fun x => f x + g x) y =
      spatialDivergence f y + spatialDivergence g y := by
  simp only [spatialDivergence, spatialDerivative_add_smooth f g hf hg,
    ContinuousLinearMap.add_apply, PiLp.add_apply, Finset.sum_add_distrib]

/-- The continuous-field embedding preserves addition of the actual fields.
-/
theorem continuousFieldL2_add {d : ℕ} (f g : Torus d → SpatialVector d)
    (hf : Continuous f) (hg : Continuous g) :
    continuousFieldL2 (fun x => f x + g x) (hf.add hg) =
      continuousFieldL2 f hf + continuousFieldL2 g hg := by
  exact (ContinuousMap.toLp 2 (torusVolume d) ℝ).map_add
    (⟨f, hf⟩ : C(Torus d, SpatialVector d)) (⟨g, hg⟩ : C(Torus d, SpatialVector d))

/-- The continuous-field embedding preserves real scalar multiplication.
-/
theorem continuousFieldL2_smul {d : ℕ} (c : ℝ) (f : Torus d → SpatialVector d)
    (hf : Continuous f) :
    continuousFieldL2 (fun x => c • f x) (by
      have h := (continuous_const : Continuous (fun _ : Torus d => c)).smul hf
      have heq : ((fun _ : Torus d => c) • f) = (fun x => c • f x) := by
        funext x
        rfl
      rwa [heq] at h) =
      c • continuousFieldL2 f hf := by
  exact (ContinuousMap.toLp 2 (torusVolume d) ℝ).map_smul c
    (⟨f, hf⟩ : C(Torus d, SpatialVector d))

/-- An H element belongs to the smooth test domain when the same L² class
has an actual smooth, pointwise divergence-free torus representative. -/
def HasSmoothSolenoidalRepresentative {d : ℕ} (u : SolenoidalL2 d) : Prop :=
  ∃ (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x))),
    (∀ y : Torus d, spatialDivergence g y = 0) ∧
      continuousFieldL2 g (continuous_of_contDiff_torusLift g hg) = (u : VelocityL2 d)

/-- Actual smooth solenoidal classes form a real submodule of H. -/
def smoothSolenoidalSubmodule (d : ℕ) : Submodule ℝ (SolenoidalL2 d) where
  carrier := {u | HasSmoothSolenoidalRepresentative u}
  zero_mem' := by
    refine ⟨fun _ => 0, contDiff_const, fun y => spatialDivergence_const 0 y, ?_⟩
    exact (ContinuousMap.toLp 2 (torusVolume d) ℝ).map_zero
  add_mem' := by
    intro u v hu hv
    obtain ⟨f, hf, hdf, hfu⟩ := hu
    obtain ⟨g, hg, hdg, hgv⟩ := hv
    refine ⟨fun x => f x + g x, hf.add hg, ?_, ?_⟩
    · intro y
      rw [spatialDivergence_add_smooth f g hf hg, hdf, hdg, add_zero]
    · rw [continuousFieldL2_add f g
        (continuous_of_contDiff_torusLift f hf)
        (continuous_of_contDiff_torusLift g hg), hfu, hgv]
      rfl
  smul_mem' := by
    intro c u hu
    obtain ⟨f, hf, hdf, hfu⟩ := hu
    have hcf : ContDiff ℝ ∞
        (fun x : SpatialVector d => c • f (torusProjection d x)) := by
      have h := (contDiff_const : ContDiff ℝ ∞
        (fun _ : SpatialVector d => c)).smul hf
      have heq : ((fun _ : SpatialVector d => c) •
          (fun x => f (torusProjection d x))) =
          (fun x : SpatialVector d => c • f (torusProjection d x)) := by
        funext x
        rfl
      rwa [heq] at h
    refine ⟨fun x => c • f x, hcf, ?_, ?_⟩
    · intro y
      rw [spatialDivergence_const_smul f hf c, hdf, mul_zero]
    · rw [continuousFieldL2_smul c f (continuous_of_contDiff_torusLift f hf), hfu]
      rfl

theorem mem_smoothSolenoidalSubmodule_iff {d : ℕ} (u : SolenoidalL2 d) :
    u ∈ smoothSolenoidalSubmodule d ↔ HasSmoothSolenoidalRepresentative u := Iff.rfl

/-- The actual L² class of a smooth pointwise solenoidal field, in H. -/
def smoothSolenoidalL2 {d : ℕ} (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (hdiv : ∀ y : Torus d, spatialDivergence g y = 0) : SolenoidalL2 d :=
  ⟨continuousFieldL2 g (continuous_of_contDiff_torusLift g hg),
    smooth_divergenceFree_mem_solenoidal g hg hdiv⟩

theorem smoothSolenoidalL2_mem {d : ℕ} (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (hdiv : ∀ y : Torus d, spatialDivergence g y = 0) :
    smoothSolenoidalL2 g hg hdiv ∈ smoothSolenoidalSubmodule d :=
  ⟨g, hg, hdiv, rfl⟩

/-- Smooth pointwise divergence-free representatives are dense in the
actual H norm. The approximations are genuine finite Fourier polynomials,
and the zero Fourier mode is not removed. -/
theorem smoothSolenoidalSubmodule_dense (d : ℕ) :
    Dense (smoothSolenoidalSubmodule d : Set (SolenoidalL2 d)) := by
  classical
  intro u
  let w : Finset (TorusFrequency d) → SolenoidalL2 d := fun s =>
    ⟨velocityFourierApproximation (u : VelocityL2 d) s,
      velocityFourierApproximation_mem_solenoidal (u : VelocityL2 d) u.property s⟩
  have hw : Tendsto w atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr (velocityFourierApproximation_tendsto (u : VelocityL2 d))
  have hmem (s : Finset (TorusFrequency d)) : w s ∈ smoothSolenoidalSubmodule d := by
    refine ⟨velocityFourierPolynomial s (velocityFourierCoefficient (u : VelocityL2 d)),
      velocityFourierPolynomial_contDiff_lift s (velocityFourierCoefficient (u : VelocityL2 d)),
      velocityFourierPolynomial_divergence_free (u : VelocityL2 d) u.property s, ?_⟩
    rfl
  exact isClosed_closure.mem_of_tendsto hw
    (Filter.Eventually.of_forall fun s => subset_closure (hmem s))

end AdmissibleEuler

module

public import AdmissibleEuler.TorusEnergy
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Tactic.Ring

/-!
# Spatial integrals in the Euler weak formulation

A continuous vector field on the compact torus determines an actual element
of `VelocityL2`. Pairing with this element agrees with integration against
the continuous field. In particular, the linear spatial term in Definition 1
is integrable for every `L²` velocity.

For a continuous field of linear operators, compactness supplies a uniform
operator-norm bound. The quadratic expression `inner ℝ u (A u)` is then
dominated by a constant times the squared Euclidean norm of `u`, which is
integrable by `TorusEnergy`. No integrability premise is added to either
result. The final lemmas transfer both integrability and the integral value
to any almost-everywhere equal representative of the velocity.

These are spatial facts. They do not assert time integrability or the Euler
equation, and do not impose solenoidality, a zero mean, or a dimension bound.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter

/-- Continuity on the compact torus implies square integrability with
respect to its actual finite volume measure. -/
theorem continuousField_memLp {d : ℕ} (b : Torus d → SpatialVector d)
    (hb : Continuous b) : MemLp b 2 (torusVolume d) := by
  exact ContinuousMap.memLp (μ := torusVolume d) (p := 2) ℝ
    (⟨b, hb⟩ : C(Torus d, SpatialVector d))

/-- A continuous spatial field, regarded as an almost-everywhere equivalence
class in the actual velocity Hilbert space. -/
def continuousFieldL2 {d : ℕ} (b : Torus d → SpatialVector d)
    (hb : Continuous b) : VelocityL2 d :=
  ContinuousMap.toLp 2 (torusVolume d) ℝ
    (⟨b, hb⟩ : C(Torus d, SpatialVector d))

/-- The `L²` embedding has the original continuous field as a representative.
-/
theorem continuousFieldL2_coeFn_ae {d : ℕ} (b : Torus d → SpatialVector d)
    (hb : Continuous b) :
    (continuousFieldL2 b hb : Torus d → SpatialVector d) =ᵐ[torusVolume d] b := by
  exact ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℝ)
    (⟨b, hb⟩ : C(Torus d, SpatialVector d))

/-- The linear spatial integrand against a continuous test field is
genuinely integrable. -/
theorem velocity_inner_continuous_integrable {d : ℕ} (u : VelocityL2 d)
    (b : Torus d → SpatialVector d) (hb : Continuous b) :
    Integrable (fun x : Torus d => inner ℝ (u x) (b x)) (torusVolume d) := by
  refine (L2.integrable_inner (𝕜 := ℝ) u (continuousFieldL2 b hb)).congr ?_
  filter_upwards [continuousFieldL2_coeFn_ae b hb] with x hx
  rw [hx]

/-- The Hilbert pairing with a continuous test field is exactly the spatial
integral used in the distributional formulation. -/
theorem inner_continuousFieldL2_eq_integral {d : ℕ} (u : VelocityL2 d)
    (b : Torus d → SpatialVector d) (hb : Continuous b) :
    inner ℝ u (continuousFieldL2 b hb) =
      ∫ x : Torus d, inner ℝ (u x) (b x) ∂torusVolume d := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [continuousFieldL2_coeFn_ae b hb] with x hx
  rw [hx]

/-- A continuous operator field gives an integrable quadratic spatial term.
The operator bound is derived from compactness, and domination uses the
already proved integrability of the squared Euclidean norm. -/
theorem velocity_inner_operator_integrable {d : ℕ} (u : VelocityL2 d)
    (A : Torus d → SpatialVector d →L[ℝ] SpatialVector d) (hA : Continuous A) :
    Integrable (fun x : Torus d => inner ℝ (u x) (A x (u x))) (torusVolume d) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Torus d))).exists_bound_of_continuousOn
      hA.continuousOn
  have happ : Continuous
      (fun p : (SpatialVector d →L[ℝ] SpatialVector d) × SpatialVector d => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hAu : AEStronglyMeasurable (fun x : Torus d => A x (u x)) (torusVolume d) :=
    happ.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u))
  refine ((velocity_integrable_norm_sq u).const_mul C).mono'
    ((Lp.aestronglyMeasurable u).inner hAu) ?_
  filter_upwards with x
  calc
    ‖inner ℝ (u x) (A x (u x))‖ ≤ ‖u x‖ * ‖A x (u x)‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖u x‖ * (‖A x‖ * ‖u x‖) :=
      mul_le_mul_of_nonneg_left ((A x).le_opNorm (u x)) (norm_nonneg _)
    _ ≤ ‖u x‖ * (C * ‖u x‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hC x (Set.mem_univ x)) (norm_nonneg _))
        (norm_nonneg _)
    _ = C * ‖u x‖ ^ 2 := by ring

/-- Replacing the chosen `L²` representative preserves integrability of the
linear spatial term and its identification with the Hilbert pairing. -/
theorem velocity_inner_continuous_of_aeEq {d : ℕ} (u : VelocityL2 d)
    (f : Torus d → SpatialVector d)
    (hf : f =ᵐ[torusVolume d] (u : Torus d → SpatialVector d))
    (b : Torus d → SpatialVector d) (hb : Continuous b) :
    Integrable (fun x : Torus d => inner ℝ (f x) (b x)) (torusVolume d) ∧
      (∫ x : Torus d, inner ℝ (f x) (b x) ∂torusVolume d) =
        inner ℝ u (continuousFieldL2 b hb) := by
  have heq : (fun x : Torus d => inner ℝ (f x) (b x)) =ᵐ[torusVolume d]
      (fun x : Torus d => inner ℝ (u x) (b x)) := by
    filter_upwards [hf] with x hx
    rw [hx]
  refine ⟨(velocity_inner_continuous_integrable u b hb).congr heq.symm, ?_⟩
  calc
    (∫ x : Torus d, inner ℝ (f x) (b x) ∂torusVolume d) =
        ∫ x : Torus d, inner ℝ (u x) (b x) ∂torusVolume d :=
      integral_congr_ae heq
    _ = inner ℝ u (continuousFieldL2 b hb) :=
      (inner_continuousFieldL2_eq_integral u b hb).symm

/-- Replacing the chosen `L²` representative preserves both integrability
and the value of the quadratic spatial integral. -/
theorem velocity_inner_operator_of_aeEq {d : ℕ} (u : VelocityL2 d)
    (f : Torus d → SpatialVector d)
    (hf : f =ᵐ[torusVolume d] (u : Torus d → SpatialVector d))
    (A : Torus d → SpatialVector d →L[ℝ] SpatialVector d) (hA : Continuous A) :
    Integrable (fun x : Torus d => inner ℝ (f x) (A x (f x))) (torusVolume d) ∧
      (∫ x : Torus d, inner ℝ (f x) (A x (f x)) ∂torusVolume d) =
        ∫ x : Torus d, inner ℝ (u x) (A x (u x)) ∂torusVolume d := by
  have heq : (fun x : Torus d => inner ℝ (f x) (A x (f x))) =ᵐ[torusVolume d]
      (fun x : Torus d => inner ℝ (u x) (A x (u x))) := by
    filter_upwards [hf] with x hx
    rw [hx]
  exact ⟨(velocity_inner_operator_integrable u A hA).congr heq.symm,
    integral_congr_ae heq⟩

end AdmissibleEuler

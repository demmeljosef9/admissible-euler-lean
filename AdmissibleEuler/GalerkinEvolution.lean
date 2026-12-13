module

public import AdmissibleEuler.GalerkinSpaces
public import AdmissibleEuler.SpatialAdvection
public import AdmissibleEuler.EnergyConservingODE
public import AdmissibleEuler.SolenoidalTopology
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Actual finite-dimensional Galerkin evolution

Each constructed Galerkin space consists of actual smooth, divergence-free
L² classes. Continuous representatives are unique because the actual torus
volume is positive on every nonempty open set. Selecting those representatives
therefore gives a genuine linear map, not an arbitrary nonlinear selection.

The vector field is minus the actual spatial advection, embedded into L² and
orthogonally projected first to H and then to the finite Galerkin space. Its
bilinearity is proved from linearity of the representatives and the genuine
spatial derivative. Finite dimensionality makes the bilinear map continuous,
so its diagonal is smooth. Periodic integration by parts gives both the
finite-test Euler identity and energy cancellation. The proved ODE
continuation theorem then constructs a global trajectory for the projected
initial datum and proves its exact energy equality and initial energy bound.

This is the finite-dimensional evolution part of source Lemma 1. The frequency
boxes, including zero, are those of GalerkinSpaces. Uniform derivative bounds
as the cutoff grows, subsequence extraction, and the limiting subsolution are
separate remaining steps.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory
open scoped ContDiff InnerProductSpace

/-- The actual finite-dimensional Hilbert space, with the norm and inner
product inherited from H and ambient L². -/
abbrev GalerkinSpace (d N : ℕ) := ↥(galerkinSubspace d N)

-- Cache the existing topological-group property explicitly. The Mac
-- diagnostic synthesizes IsTopologicalAddGroup for this subtype but fails
-- to find its ContinuousAdd parent through the concrete operator layer.
-- This proposition changes no additive operation, topology, or norm.
local instance galerkinSpaceContinuousAdd (d N : ℕ) :
    ContinuousAdd (GalerkinSpace d N) :=
  ((inferInstance : IsTopologicalAddGroup (GalerkinSpace d N)).toContinuousAdd :)

theorem continuousToLp_injective (d : ℕ) :
    Function.Injective
      (ContinuousMap.toLp 2 (torusVolume d) ℝ :
        C(Torus d, SpatialVector d) →L[ℝ] VelocityL2 d) := by
  letI : (torusVolume d).IsOpenPosMeasure := by
    change (Measure.pi (fun _ : Fin d =>
      (volume : Measure (AddCircle (1 : ℝ))))).IsOpenPosMeasure
    infer_instance
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (torusVolume d)

theorem exists_galerkin_continuousRepresentative {d N : ℕ}
    (u : GalerkinSpace d N) :
    ∃ g : C(Torus d, SpatialVector d),
      ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)) ∧
      (∀ y : Torus d, spatialDivergence g y = 0) ∧
      ContinuousMap.toLp 2 (torusVolume d) ℝ g =
        ((u : SolenoidalL2 d) : VelocityL2 d) := by
  obtain ⟨g, hg, hdiv, hLp⟩ := (galerkinSubspace_le_smooth d N) u.property
  exact ⟨⟨g, continuous_of_contDiff_torusLift g hg⟩, hg, hdiv, hLp⟩

def selectedGalerkinRepresentative {d N : ℕ}
    (u : GalerkinSpace d N) : C(Torus d, SpatialVector d) :=
  (exists_galerkin_continuousRepresentative u).choose

theorem selectedGalerkinRepresentative_spec {d N : ℕ}
    (u : GalerkinSpace d N) :
    ContDiff ℝ ∞ (fun x : SpatialVector d =>
      selectedGalerkinRepresentative u (torusProjection d x)) ∧
    (∀ y : Torus d, spatialDivergence (selectedGalerkinRepresentative u) y = 0) ∧
    ContinuousMap.toLp 2 (torusVolume d) ℝ (selectedGalerkinRepresentative u) =
      ((u : SolenoidalL2 d) : VelocityL2 d) :=
  (exists_galerkin_continuousRepresentative u).choose_spec

def galerkinRepresentativeLinear (d N : ℕ) :
    GalerkinSpace d N →ₗ[ℝ] C(Torus d, SpatialVector d) where
  toFun := selectedGalerkinRepresentative
  map_add' u v := by
    apply continuousToLp_injective d
    rw [(selectedGalerkinRepresentative_spec (u + v)).2.2, map_add,
      (selectedGalerkinRepresentative_spec u).2.2,
      (selectedGalerkinRepresentative_spec v).2.2]
    rfl
  map_smul' c u := by
    apply continuousToLp_injective d
    rw [(selectedGalerkinRepresentative_spec (c • u)).2.2, map_smul,
      (selectedGalerkinRepresentative_spec u).2.2]
    rfl

/-- The unique continuous representative of each actual Galerkin class,
as a continuous real-linear map. Its continuity follows from the proved
finite dimensionality of the actual source space. -/
def galerkinRepresentative (d N : ℕ) :
    GalerkinSpace d N →L[ℝ] C(Torus d, SpatialVector d) where
  toLinearMap := galerkinRepresentativeLinear d N
  cont := LinearMap.continuous_of_finiteDimensional
    (𝕜 := ℝ) (E := GalerkinSpace d N) (F' := C(Torus d, SpatialVector d))
    (galerkinRepresentativeLinear d N)

/-- The representative has an actual smooth periodic Euclidean lift. -/
theorem galerkinRepresentative_contDiff_lift {d N : ℕ} (u : GalerkinSpace d N) :
    ContDiff ℝ ∞ (fun x : SpatialVector d =>
      galerkinRepresentative d N u (torusProjection d x)) :=
  (selectedGalerkinRepresentative_spec u).1

/-- Its pointwise spatial divergence is zero, proved for the same selected
representative that is used in the vector field. -/
theorem galerkinRepresentative_divergence_free {d N : ℕ}
    (u : GalerkinSpace d N) (y : Torus d) :
    spatialDivergence (galerkinRepresentative d N u) y = 0 :=
  (selectedGalerkinRepresentative_spec u).2.1 y

/-- The representative embeds as exactly the original ambient L² class. -/
theorem galerkinRepresentative_toLp {d N : ℕ} (u : GalerkinSpace d N) :
    ContinuousMap.toLp 2 (torusVolume d) ℝ (galerkinRepresentative d N u) =
      ((u : SolenoidalL2 d) : VelocityL2 d) :=
  (selectedGalerkinRepresentative_spec u).2.2

/-- The quotient representative and the smooth field agree almost
everywhere for the actual spatial measure. -/
theorem galerkinRepresentative_coeFn_ae {d N : ℕ} (u : GalerkinSpace d N) :
    (((u : SolenoidalL2 d) : VelocityL2 d) : Torus d → SpatialVector d) =ᵐ[torusVolume d]
      galerkinRepresentative d N u := by
  have h := ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℝ)
    (galerkinRepresentative d N u)
  rw [galerkinRepresentative_toLp] at h
  exact h

/-- Ambient L² projection onto the actual finite solenoidal space. Both
factors are genuine orthogonal projections on the previously defined spaces.
-/
def galerkinAmbientProjection (d N : ℕ) : VelocityL2 d →L[ℝ] GalerkinSpace d N :=
  (galerkinSubspace d N).orthogonalProjectionOnto.comp (solenoidalProjection d)

/-- Testing the ambient projection against a finite-space element leaves
the actual Hilbert pairing unchanged. -/
theorem inner_galerkinAmbientProjection {d N : ℕ}
    (u : GalerkinSpace d N) (v : VelocityL2 d) :
    ⟪u, galerkinAmbientProjection d N v⟫_ℝ =
      ⟪((u : SolenoidalL2 d) : VelocityL2 d), v⟫_ℝ := by
  change ⟪u, (galerkinSubspace d N).orthogonalProjectionOnto
    ((solenoidalSubspace d).orthogonalProjectionOnto v)⟫_ℝ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

def galerkinAdvectionField {d N : ℕ}
    (u v : GalerkinSpace d N) : C(Torus d, SpatialVector d) :=
  ⟨spatialAdvection (galerkinRepresentative d N u) (galerkinRepresentative d N v),
    spatialAdvection_continuous _ _ (galerkinRepresentative d N u).continuous
      (galerkinRepresentative_contDiff_lift v)⟩

theorem galerkinAdvectionField_add_left {d N : ℕ}
    (u v w : GalerkinSpace d N) :
    galerkinAdvectionField (u + v) w = galerkinAdvectionField u w +
      galerkinAdvectionField v w := by
  apply ContinuousMap.ext
  intro y
  change spatialDerivative (galerkinRepresentative d N w) y
      (galerkinRepresentative d N (u + v) y) =
    spatialDerivative (galerkinRepresentative d N w) y (galerkinRepresentative d N u y) +
      spatialDerivative (galerkinRepresentative d N w) y (galerkinRepresentative d N v y)
  rw [map_add, ContinuousMap.add_apply, map_add]

theorem galerkinAdvectionField_smul_left {d N : ℕ}
    (c : ℝ) (u v : GalerkinSpace d N) :
    galerkinAdvectionField (c • u) v = c • galerkinAdvectionField u v := by
  apply ContinuousMap.ext
  intro y
  change spatialDerivative (galerkinRepresentative d N v) y
      (galerkinRepresentative d N (c • u) y) =
    c • spatialDerivative (galerkinRepresentative d N v) y (galerkinRepresentative d N u y)
  rw [map_smul, ContinuousMap.smul_apply, map_smul]

theorem galerkinAdvectionField_add_right {d N : ℕ}
    (u v w : GalerkinSpace d N) :
    galerkinAdvectionField u (v + w) = galerkinAdvectionField u v +
      galerkinAdvectionField u w := by
  apply ContinuousMap.ext
  intro y
  have heq : (galerkinRepresentative d N (v + w) : Torus d → SpatialVector d) =
      fun z => galerkinRepresentative d N v z + galerkinRepresentative d N w z := by
    funext z
    exact congrArg (fun g : C(Torus d, SpatialVector d) => g z)
      ((galerkinRepresentative d N).map_add v w)
  change spatialDerivative (galerkinRepresentative d N (v + w)) y
      (galerkinRepresentative d N u y) =
    spatialDerivative (galerkinRepresentative d N v) y (galerkinRepresentative d N u y) +
      spatialDerivative (galerkinRepresentative d N w) y (galerkinRepresentative d N u y)
  rw [heq, spatialDerivative_add_smooth _ _
    (galerkinRepresentative_contDiff_lift v) (galerkinRepresentative_contDiff_lift w)]
  rfl

theorem galerkinAdvectionField_smul_right {d N : ℕ}
    (c : ℝ) (u v : GalerkinSpace d N) :
    galerkinAdvectionField u (c • v) = c • galerkinAdvectionField u v := by
  apply ContinuousMap.ext
  intro y
  have heq : (galerkinRepresentative d N (c • v) : Torus d → SpatialVector d) =
      fun z => c • galerkinRepresentative d N v z := by
    funext z
    exact congrArg (fun g : C(Torus d, SpatialVector d) => g z)
      ((galerkinRepresentative d N).map_smul c v)
  change spatialDerivative (galerkinRepresentative d N (c • v)) y
      (galerkinRepresentative d N u y) =
    c • spatialDerivative (galerkinRepresentative d N v) y (galerkinRepresentative d N u y)
  rw [heq, spatialDerivative_const_smul _ (galerkinRepresentative_contDiff_lift v)]
  rfl

def galerkinAdvectionLinear (d N : ℕ) :
    GalerkinSpace d N →ₗ[ℝ] GalerkinSpace d N →ₗ[ℝ] GalerkinSpace d N :=
  LinearMap.mk₂ ℝ
    (fun u v => galerkinAmbientProjection d N
      (ContinuousMap.toLp 2 (torusVolume d) ℝ (galerkinAdvectionField u v)))
    (by intro u v w; rw [galerkinAdvectionField_add_left, map_add, map_add])
    (by intro c u v; rw [galerkinAdvectionField_smul_left, map_smul, map_smul])
    (by intro u v w; rw [galerkinAdvectionField_add_right, map_add, map_add])
    (by intro c u v; rw [galerkinAdvectionField_smul_right, map_smul, map_smul])

/-- Actual projected advection, as a proved continuous bilinear map. No
boundedness or smoothness of an unspecified vector field is assumed. -/
-- Infer the canonical nested-map structures from the existing bilinear
-- map before matching concrete subtype instances. This is the same
-- finite-dimensional conversion; no alternative norm is selected.
def galerkinAdvection (d N : ℕ) :=
  (LinearMap.toContinuousBilinearMap (𝕜 := ℝ)
    (E := GalerkinSpace d N) (F := GalerkinSpace d N) (G := GalerkinSpace d N)
    (galerkinAdvectionLinear d N) :)

/-- The bilinear map is exactly the projected L² class of the genuine
advective derivative of the selected smooth representatives. -/
theorem galerkinAdvection_apply {d N : ℕ} (u v : GalerkinSpace d N) :
    galerkinAdvection d N u v =
      galerkinAmbientProjection d N
        (continuousFieldL2
          (spatialAdvection (galerkinRepresentative d N u) (galerkinRepresentative d N v))
          (spatialAdvection_continuous _ _ (galerkinRepresentative d N u).continuous
            (galerkinRepresentative_contDiff_lift v))) := rfl

/-- The projected bilinear map has the actual spatial integral as its
pairing with every element of the finite Galerkin space. -/
theorem inner_galerkinAdvection_eq_integral {d N : ℕ}
    (u v w : GalerkinSpace d N) :
    ⟪w, galerkinAdvection d N u v⟫_ℝ =
      ∫ x : Torus d, ⟪galerkinRepresentative d N w x,
        spatialAdvection (galerkinRepresentative d N u) (galerkinRepresentative d N v) x⟫_ℝ
          ∂torusVolume d := by
  rw [galerkinAdvection_apply, inner_galerkinAmbientProjection,
    inner_continuousFieldL2_eq_integral]
  apply integral_congr_ae
  filter_upwards [galerkinRepresentative_coeFn_ae w] with x hx
  rw [hx]

/-- The actual autonomous finite-dimensional Euler vector field. -/
def galerkinVectorField (d N : ℕ) (u : GalerkinSpace d N) : GalerkinSpace d N :=
  -(galerkinAdvection d N u u)

private theorem contDiff_neg_bilinear_diagonal
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : H →L[ℝ] H →L[ℝ] H) :
    ContDiff ℝ ∞ (fun u : H => -(B u u)) := by
  have hB : ContDiff ℝ ∞ (fun u : H => B u) := B.contDiff
  have hid : ContDiff ℝ ∞ (fun u : H => u) := contDiff_id
  have hdiag : ContDiff ℝ ∞ (fun u : H => B u u) := hB.clm_apply hid
  exact hdiag.neg

/-- Smoothness is obtained from the constructed continuous bilinear map. -/
theorem galerkinVectorField_contDiff (d N : ℕ) :
    ContDiff ℝ ∞ (galerkinVectorField d N) := by
  exact (contDiff_neg_bilinear_diagonal (H := GalerkinSpace d N)
    (galerkinAdvection d N) :)

/-- The actual finite-test Euler identity. The minus sign of the projected
advection becomes the positive quadratic weak-form integral by periodic
integration by parts, with all spatial integrals genuinely integrable. -/
theorem inner_galerkinVectorField_eq_integral {d N : ℕ}
    (u w : GalerkinSpace d N) :
    ⟪w, galerkinVectorField d N u⟫_ℝ =
      ∫ x : Torus d, ⟪galerkinRepresentative d N u x,
        spatialDerivative (galerkinRepresentative d N w) x
          (galerkinRepresentative d N u x)⟫_ℝ ∂torusVolume d := by
  change ⟪w, -(galerkinAdvection d N u u)⟫_ℝ = _
  rw [inner_neg_right (𝕜 := ℝ) w (galerkinAdvection d N u u),
    inner_galerkinAdvection_eq_integral,
    integral_spatialAdvection_skew
      (galerkinRepresentative d N u) (galerkinRepresentative d N u)
      (galerkinRepresentative d N w)
      (galerkinRepresentative_contDiff_lift u) (galerkinRepresentative_contDiff_lift u)
      (galerkinRepresentative_contDiff_lift w) (galerkinRepresentative_divergence_free u),
    neg_neg]
  rfl

/-- The constructed vector field is orthogonal to its state. This is a
consequence of the actual torus integral cancellation. -/
theorem inner_galerkinVectorField_eq_zero {d N : ℕ} (u : GalerkinSpace d N) :
    ⟪u, galerkinVectorField d N u⟫_ℝ = 0 := by
  rw [inner_galerkinVectorField_eq_integral]
  exact integral_spatialAdvection_energy_eq_zero (galerkinRepresentative d N u)
    (galerkinRepresentative_contDiff_lift u) (galerkinRepresentative_divergence_free u)

/-- The projected initial datum, as an element of the actual finite space.
-/
def galerkinInitial (d N : ℕ) (u₀ : SolenoidalL2 d) : GalerkinSpace d N :=
  (galerkinSubspace d N).orthogonalProjectionOnto u₀

/-- Its inclusion in H is precisely the already constructed orthogonal
Fourier-space projection. -/
theorem galerkinInitial_coe {d N : ℕ} (u₀ : SolenoidalL2 d) :
    (galerkinInitial d N u₀ : SolenoidalL2 d) = galerkinProjection d N u₀ := rfl

private theorem hasDerivAt_const_inner_real
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α : ℝ → H} {α' : H} {t : ℝ} (hα : HasDerivAt α α' t) (w : H) :
    HasDerivAt (fun s : ℝ => ⟪w, α s⟫_ℝ) ⟪w, α'⟫_ℝ t := by
  have h := (hasDerivAt_const t w).inner ℝ hα
  simpa only [inner_zero_left, add_zero] using h

/-- Along an actual Galerkin trajectory, pairing with any H element obeys
the source scalar equation with the genuine finite-space projection of
that test. No differentiability or smoothness of the original H test is
assumed. Uniform control of its projected spatial derivative as N grows is
a separate question. -/
theorem galerkin_scalar_pairing_hasDerivAt {d N : ℕ}
    (α : ℝ → GalerkinSpace d N)
    (hα : ∀ t : ℝ, HasDerivAt α (galerkinVectorField d N (α t)) t)
    (g : SolenoidalL2 d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪(α s : SolenoidalL2 d), g⟫_ℝ)
      (∫ x : Torus d, ⟪galerkinRepresentative d N (α t) x,
        spatialDerivative (galerkinRepresentative d N (galerkinInitial d N g)) x
          (galerkinRepresentative d N (α t) x)⟫_ℝ ∂torusVolume d) t := by
  let w : GalerkinSpace d N := galerkinInitial d N g
  have h := hasDerivAt_const_inner_real (hα t) w
  have heq : (fun s : ℝ => ⟪w, α s⟫_ℝ) =
      fun s : ℝ => ⟪(α s : SolenoidalL2 d), g⟫_ℝ := by
    funext s
    calc
      ⟪w, α s⟫_ℝ = ⟪g, (α s : SolenoidalL2 d)⟫_ℝ := by
        change ⟪(galerkinSubspace d N).orthogonalProjectionOnto g, α s⟫_ℝ = _
        exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (α s) g
      _ = _ := real_inner_comm _ _
  rw [heq, inner_galerkinVectorField_eq_integral] at h
  exact h

/-- Genuine global finite-dimensional Euler evolution for every initial
datum in H. The same trajectory solves the constructed equation at every
real time and has the source energy equality and bound. -/
theorem exists_global_galerkin_evolution (d N : ℕ) (u₀ : SolenoidalL2 d) :
    ∃ α : ℝ → GalerkinSpace d N,
      α 0 = galerkinInitial d N u₀ ∧
      (∀ t : ℝ, HasDerivAt α (galerkinVectorField d N (α t)) t) ∧
      (∀ t : ℝ,
        kineticEnergy ((α t : SolenoidalL2 d) : VelocityL2 d) =
          kineticEnergy (galerkinProjection d N u₀ : VelocityL2 d)) ∧
      ∀ t : ℝ,
        kineticEnergy ((α t : SolenoidalL2 d) : VelocityL2 d) ≤
          kineticEnergy (u₀ : VelocityL2 d) := by
  obtain ⟨α, hα₀, hα, hnorm⟩ := ODE.exists_global_solution_of_energy_cancellation
    (galerkinVectorField d N) ((galerkinVectorField_contDiff d N).of_le (by simp))
    inner_galerkinVectorField_eq_zero (galerkinInitial d N u₀)
  have henergy (t : ℝ) :
      kineticEnergy ((α t : SolenoidalL2 d) : VelocityL2 d) =
        kineticEnergy (galerkinProjection d N u₀ : VelocityL2 d) := by
    change (1 / 2 : ℝ) * ‖α t‖ ^ 2 =
      (1 / 2 : ℝ) * ‖galerkinInitial d N u₀‖ ^ 2
    rw [hnorm t]
  refine ⟨α, hα₀, hα, henergy, ?_⟩
  intro t
  rw [henergy t]
  exact kineticEnergy_galerkinProjection_le N u₀

end AdmissibleEuler

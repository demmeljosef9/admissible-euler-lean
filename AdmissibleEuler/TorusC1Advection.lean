module

public import AdmissibleEuler.TorusC1Calculus
public import AdmissibleEuler.SpatialAdvection
public import AdmissibleEuler.SmoothSolenoidal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# C¹ pressure and transport cancellation in the actual solenoidal space

The gradient of a scalar C¹ periodic field is continuous on the torus and
therefore defines an actual L² test. Its pairing is continuous on the
existing solenoidal Hilbert space. The proved density of smooth solenoidal
representatives and C¹ periodic integration by parts show that this pairing
vanishes for every member of that same space.

The C¹ chain rule for the squared Euclidean norm gives the self-advection
energy cancellation and the mixed cancellation against any rough solenoidal
velocity. All spatial integrability is derived from the actual C¹ fields
and L² classes. No higher regularity, pointwise representative of a rough
velocity, or replacement divergence predicate is assumed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace Topology

/-- The actual Riesz gradient of a scalar C¹ torus field is continuous. -/
theorem scalarTestGradient_continuous_c1 {d : ℕ} (p : Torus d → ℝ)
    (hp : ContDiff ℝ 1 (fun x : SpatialVector d => p (torusProjection d x))) :
    Continuous (scalarTestGradient p) :=
  (InnerProductSpace.toDual ℝ (SpatialVector d)).symm.continuous.comp
    (spatialDerivative_continuous_c1 p hp)

/-- Every actual L² velocity has an integrable pairing with the derivative
of a C¹ scalar field. This statement does not require solenoidality. -/
theorem divergenceTest_integrable_c1 {d : ℕ} (u : VelocityL2 d) (p : Torus d → ℝ)
    (hp : ContDiff ℝ 1 (fun x : SpatialVector d => p (torusProjection d x))) :
    Integrable (fun x : Torus d => spatialDerivative p x (u x)) (torusVolume d) := by
  refine (velocity_inner_continuous_integrable u (scalarTestGradient p)
    (scalarTestGradient_continuous_c1 p hp)).congr ?_
  filter_upwards with x
  rw [real_inner_comm, scalarTestGradient_inner]

/-- The original smooth-test solenoidal space annihilates every actual C¹
scalar gradient. Density is applied in the velocity, so no additional
regularity or pointwise divergence condition is imposed on that velocity. -/
theorem integral_spatialDerivative_eq_zero_of_solenoidal_c1 {d : ℕ}
    (u : SolenoidalL2 d) (p : Torus d → ℝ)
    (hp : ContDiff ℝ 1 (fun x : SpatialVector d => p (torusProjection d x))) :
    (∫ x : Torus d, spatialDerivative p x ((u : VelocityL2 d) x)
      ∂torusVolume d) = 0 := by
  let P : VelocityL2 d := continuousFieldL2 (scalarTestGradient p)
    (scalarTestGradient_continuous_c1 p hp)
  let F : SolenoidalL2 d → ℝ := fun w => inner ℝ (w : VelocityL2 d) P
  have hF : Continuous F := continuous_subtype_val.inner continuous_const
  have hFIntegral (w : SolenoidalL2 d) :
      F w = ∫ x : Torus d, spatialDerivative p x ((w : VelocityL2 d) x)
        ∂torusVolume d := by
    change inner ℝ (w : VelocityL2 d)
      (continuousFieldL2 (scalarTestGradient p) (scalarTestGradient_continuous_c1 p hp)) = _
    rw [inner_continuousFieldL2_eq_integral]
    apply integral_congr_ae
    filter_upwards with x
    rw [real_inner_comm, scalarTestGradient_inner]
  have hsmooth : (smoothSolenoidalSubmodule d : Set (SolenoidalL2 d)) ⊆
      {w : SolenoidalL2 d | F w = 0} := by
    intro w hw
    obtain ⟨g, hg, hdiv, hrep⟩ :=
      (mem_smoothSolenoidalSubmodule_iff w).mp hw
    change F w = 0
    rw [hFIntegral w]
    have hrepAE : ((w : VelocityL2 d) : Torus d → SpatialVector d) =ᵐ[torusVolume d] g := by
      rw [← hrep]
      exact continuousFieldL2_coeFn_ae g (continuous_of_contDiff_torusLift g hg)
    calc
      (∫ x : Torus d, spatialDerivative p x ((w : VelocityL2 d) x)
          ∂torusVolume d) =
          ∫ x : Torus d, spatialDerivative p x (g x) ∂torusVolume d := by
        apply integral_congr_ae
        filter_upwards [hrepAE] with x hx
        rw [hx]
      _ = -(∫ x : Torus d, p x * spatialDivergence g x ∂torusVolume d) :=
        spatial_integral_gradient_eq_neg_divergence_c1 p g hp (hg.of_le (by simp))
      _ = 0 := by simp only [hdiv, mul_zero, integral_zero, neg_zero]
  have hclosure : closure (smoothSolenoidalSubmodule d : Set (SolenoidalL2 d)) ⊆
      {w : SolenoidalL2 d | F w = 0} :=
    closure_minimal hsmooth (isClosed_eq hF continuous_const)
  have hzero : F u = 0 := hclosure ((smoothSolenoidalSubmodule_dense d) u)
  exact (hFIntegral u).symm.trans hzero

/-- The C¹ pressure-gradient cancellation in the actual Euclidean pairing
convention used by the Euler equation. -/
theorem integral_inner_scalarTestGradient_eq_zero_c1 {d : ℕ}
    (u : SolenoidalL2 d) (p : Torus d → ℝ)
    (hp : ContDiff ℝ 1 (fun x : SpatialVector d => p (torusProjection d x))) :
    (∫ x : Torus d, inner ℝ ((u : VelocityL2 d) x) (scalarTestGradient p x)
      ∂torusVolume d) = 0 := by
  calc
    _ = ∫ x : Torus d, spatialDerivative p x ((u : VelocityL2 d) x)
        ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with x
      rw [real_inner_comm, scalarTestGradient_inner]
    _ = 0 := integral_spatialDerivative_eq_zero_of_solenoidal_c1 u p hp

/-- The actual advective derivative is continuous when its advected field
has a C¹ periodic lift and its advecting field is continuous. -/
theorem spatialAdvection_continuous_c1 {d : ℕ} (b g : Torus d → SpatialVector d)
    (hb : Continuous b)
    (hg : ContDiff ℝ 1 (fun x : SpatialVector d => g (torusProjection d x))) :
    Continuous (spatialAdvection b g) :=
  (spatialDerivative_continuous_c1 g hg).clm_apply hb

/-- The squared Euclidean norm obeys the actual periodic C¹ chain rule. -/
theorem spatialDerivative_norm_sq_apply_c1 {d : ℕ} (U : Torus d → SpatialVector d)
    (hU : ContDiff ℝ 1 (fun x : SpatialVector d => U (torusProjection d x)))
    (x : Torus d) (a : SpatialVector d) :
    spatialDerivative (fun y => ‖U y‖ ^ 2) x a =
      2 * inner ℝ (U x) (spatialDerivative U x a) := by
  have hd := (((hU.differentiable (by simp))
    (torusRepresentative x)).hasFDerivAt).norm_sq
  unfold spatialDerivative
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    torusProjection_representative, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]

/-- The actual cubic self-advection integrand is integrable for a C¹
spatial field, without a solenoidality hypothesis. -/
theorem spatialAdvection_energy_integrable_c1 {d : ℕ}
    (U : Torus d → SpatialVector d)
    (hU : ContDiff ℝ 1 (fun x : SpatialVector d => U (torusProjection d x))) :
    Integrable (fun x : Torus d => inner ℝ (U x) (spatialAdvection U U x))
      (torusVolume d) := by
  have hc : Continuous U := continuous_of_contDiff_torusLift_c1 U hU
  exact continuous_torus_integrable _ (hc.inner (spatialAdvection_continuous_c1 U U hc hU))

/-- A C¹ pointwise divergence-free field has zero cubic energy flux on
the actual torus, with its Euclidean derivative and spatial measure. -/
theorem integral_spatialAdvection_energy_eq_zero_c1 {d : ℕ}
    (U : Torus d → SpatialVector d)
    (hU : ContDiff ℝ 1 (fun x : SpatialVector d => U (torusProjection d x)))
    (hdiv : ∀ x : Torus d, spatialDivergence U x = 0) :
    (∫ x : Torus d, inner ℝ (U x) (spatialAdvection U U x)
      ∂torusVolume d) = 0 := by
  have h := spatial_integral_gradient_eq_neg_divergence_c1
    (fun x => ‖U x‖ ^ 2) U (hU.norm_sq ℝ) hU
  simp_rw [spatialDerivative_norm_sq_apply_c1 U hU, hdiv, mul_zero] at h
  rw [integral_zero, neg_zero, integral_const_mul] at h
  change (∫ x : Torus d, inner ℝ (U x) (spatialDerivative U x (U x))
    ∂torusVolume d) = 0
  linarith

/-- The mixed energy integrand for a C¹ field and an arbitrary actual L²
velocity is integrable. The norm-square chain rule reduces it to a linear
pairing with a continuous gradient. -/
theorem spatialAdvection_mixed_energy_integrable_c1 {d : ℕ}
    (v : VelocityL2 d) (U : Torus d → SpatialVector d)
    (hU : ContDiff ℝ 1 (fun x : SpatialVector d => U (torusProjection d x))) :
    Integrable (fun x : Torus d => inner ℝ (U x) (spatialDerivative U x (v x)))
      (torusVolume d) := by
  refine ((divergenceTest_integrable_c1 v (fun x => ‖U x‖ ^ 2)
    (hU.norm_sq ℝ)).const_mul (1 / 2 : ℝ)).congr ?_
  filter_upwards with x
  rw [spatialDerivative_norm_sq_apply_c1 U hU]
  ring

/-- Advection of a C¹ field along any velocity in the original solenoidal
space has zero mixed energy integral. The C¹ field itself need not be
divergence free. -/
theorem integral_spatialAdvection_mixed_energy_eq_zero_c1 {d : ℕ}
    (v : SolenoidalL2 d) (U : Torus d → SpatialVector d)
    (hU : ContDiff ℝ 1 (fun x : SpatialVector d => U (torusProjection d x))) :
    (∫ x : Torus d, inner ℝ (U x)
      (spatialDerivative U x ((v : VelocityL2 d) x)) ∂torusVolume d) = 0 := by
  have h := integral_spatialDerivative_eq_zero_of_solenoidal_c1 v
    (fun x => ‖U x‖ ^ 2) (hU.norm_sq ℝ)
  simp_rw [spatialDerivative_norm_sq_apply_c1 U hU] at h
  rw [integral_const_mul] at h
  linarith

end AdmissibleEuler

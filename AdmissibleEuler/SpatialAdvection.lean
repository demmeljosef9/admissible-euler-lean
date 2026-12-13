module

public import AdmissibleEuler.TorusIntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Actual periodic advection and its energy cancellation

The Galerkin energy identity in source Lemma 1 uses integration by parts on
the actual torus. Here the spatial advective derivative is defined through
the descended Euclidean derivative. Differentiating the squared Euclidean
norm and applying the proved periodic gradient-divergence identity gives
the cancellation, and the final statements transport it to the actual L²
classes. No evolution, projection cancellation or smoothness of rough data
is assumed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory
open scoped ContDiff InnerProductSpace

/-- The actual directional spatial derivative of g along b. -/
def spatialAdvection {d : ℕ} (b g : Torus d → SpatialVector d)
    (x : Torus d) : SpatialVector d :=
  spatialDerivative g x (b x)

/-- Continuity of the advective field follows from the actual descended
derivative, without any coordinate norm identification. -/
theorem spatialAdvection_continuous {d : ℕ} (b g : Torus d → SpatialVector d)
    (hb : Continuous b)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x))) :
    Continuous (spatialAdvection b g) :=
  (spatialDerivative_continuous g hg).clm_apply hb

/-- The squared Euclidean norm obeys the actual periodic chain rule. -/
theorem spatialDerivative_norm_sq_apply {d : ℕ} (v : Torus d → SpatialVector d)
    (hv : ContDiff ℝ ∞ (fun x : SpatialVector d => v (torusProjection d x)))
    (y : Torus d) (a : SpatialVector d) :
    spatialDerivative (fun x => ‖v x‖ ^ 2) y a =
      2 * ⟪v y, spatialDerivative v y a⟫_ℝ := by
  have hd := (((hv.differentiable (by simp))
    (torusRepresentative y)).hasFDerivAt).norm_sq
  unfold spatialDerivative
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    torusProjection_representative, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]

/-- The derivative of the actual pointwise Euclidean pairing. -/
theorem spatialDerivative_inner_apply {d : ℕ} (v g : Torus d → SpatialVector d)
    (hv : ContDiff ℝ ∞ (fun x : SpatialVector d => v (torusProjection d x)))
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (y : Torus d) (a : SpatialVector d) :
    spatialDerivative (fun x => ⟪v x, g x⟫_ℝ) y a =
      ⟪v y, spatialDerivative g y a⟫_ℝ +
        ⟪g y, spatialDerivative v y a⟫_ℝ := by
  unfold spatialDerivative
  rw [fderiv_inner_apply ℝ ((hv.differentiable (by simp)) (torusRepresentative y))
    ((hg.differentiable (by simp)) (torusRepresentative y)) a]
  simp only [torusProjection_representative]
  rw [real_inner_comm
    (fderiv ℝ (fun x : SpatialVector d => v (torusProjection d x))
      (torusRepresentative y) a) (g y)]

/-- Advection by a smooth divergence-free field is skew-adjoint for the
actual spatial integral. Integrability is established before splitting the
derivative of the product. -/
theorem integral_spatialAdvection_skew {d : ℕ}
    (b v g : Torus d → SpatialVector d)
    (hb : ContDiff ℝ ∞ (fun x : SpatialVector d => b (torusProjection d x)))
    (hv : ContDiff ℝ ∞ (fun x : SpatialVector d => v (torusProjection d x)))
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (hdiv : ∀ x, spatialDivergence b x = 0) :
    (∫ x : Torus d, ⟪g x, spatialAdvection b v x⟫_ℝ ∂torusVolume d) =
      -(∫ x : Torus d, ⟪v x, spatialAdvection b g x⟫_ℝ ∂torusVolume d) := by
  have hbc : Continuous b := continuous_of_contDiff_torusLift b hb
  have hvc : Continuous v := continuous_of_contDiff_torusLift v hv
  have hgc : Continuous g := continuous_of_contDiff_torusLift g hg
  have hi₁ : Integrable (fun x => ⟪v x, spatialAdvection b g x⟫_ℝ)
      (torusVolume d) := continuous_torus_integrable _
    (hvc.inner (spatialAdvection_continuous b g hbc hg))
  have hi₂ : Integrable (fun x => ⟪g x, spatialAdvection b v x⟫_ℝ)
      (torusVolume d) := continuous_torus_integrable _
    (hgc.inner (spatialAdvection_continuous b v hbc hv))
  have h := spatial_integral_gradient_eq_neg_divergence
    (fun x => ⟪v x, g x⟫_ℝ) b (hv.inner ℝ hg) hb
  simp_rw [spatialDerivative_inner_apply v g hv hg, hdiv, mul_zero] at h
  change (∫ x : Torus d, (⟪v x, spatialAdvection b g x⟫_ℝ +
    ⟪g x, spatialAdvection b v x⟫_ℝ) ∂torusVolume d) = -(∫ _ : Torus d, 0 ∂torusVolume d) at h
  rw [integral_add hi₁ hi₂, integral_zero, neg_zero] at h
  linarith

/-- A smooth divergence-free spatial velocity has zero cubic energy flux
on the actual periodic domain. -/
theorem integral_spatialAdvection_energy_eq_zero {d : ℕ}
    (v : Torus d → SpatialVector d)
    (hv : ContDiff ℝ ∞ (fun x : SpatialVector d => v (torusProjection d x)))
    (hdiv : ∀ x, spatialDivergence v x = 0) :
    (∫ x : Torus d, ⟪v x, spatialAdvection v v x⟫_ℝ ∂torusVolume d) = 0 := by
  have h := spatial_integral_gradient_eq_neg_divergence
    (fun x => ‖v x‖ ^ 2) v (hv.norm_sq ℝ) hv
  simp_rw [spatialDerivative_norm_sq_apply v hv, hdiv, mul_zero] at h
  rw [integral_zero, neg_zero, integral_const_mul] at h
  change (∫ x : Torus d, ⟪v x, spatialDerivative v x (v x)⟫_ℝ ∂torusVolume d) = 0
  linarith

/-- The same cancellation holds with the actual L² representative inside
the quadratic weak-form integral. -/
theorem continuousFieldL2_quadratic_energy_eq_zero {d : ℕ}
    (v : Torus d → SpatialVector d)
    (hv : ContDiff ℝ ∞ (fun x : SpatialVector d => v (torusProjection d x)))
    (hdiv : ∀ x, spatialDivergence v x = 0) :
    let u := continuousFieldL2 v (continuous_of_contDiff_torusLift v hv)
    (∫ x : Torus d, ⟪u x, spatialDerivative v x (u x)⟫_ℝ ∂torusVolume d) = 0 := by
  dsimp only
  calc
    (∫ x : Torus d,
        ⟪continuousFieldL2 v (continuous_of_contDiff_torusLift v hv) x,
          spatialDerivative v x
            (continuousFieldL2 v (continuous_of_contDiff_torusLift v hv) x)⟫_ℝ
          ∂torusVolume d) =
        ∫ x : Torus d, ⟪v x, spatialAdvection v v x⟫_ℝ ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards [continuousFieldL2_coeFn_ae v
        (continuous_of_contDiff_torusLift v hv)] with x hx
      simp only [hx, spatialAdvection]
    _ = 0 := integral_spatialAdvection_energy_eq_zero v hv hdiv

/-- The smooth velocity and its actual advective L² field are orthogonal.
This is the input needed after orthogonal Galerkin projection. -/
theorem inner_continuousFieldL2_spatialAdvection_eq_zero {d : ℕ}
    (v : Torus d → SpatialVector d)
    (hv : ContDiff ℝ ∞ (fun x : SpatialVector d => v (torusProjection d x)))
    (hdiv : ∀ x, spatialDivergence v x = 0) :
    ⟪continuousFieldL2 v (continuous_of_contDiff_torusLift v hv),
      continuousFieldL2 (spatialAdvection v v)
        (spatialAdvection_continuous v v (continuous_of_contDiff_torusLift v hv) hv)⟫_ℝ = 0 := by
  rw [inner_continuousFieldL2_eq_integral]
  calc
    (∫ x : Torus d,
        ⟪continuousFieldL2 v (continuous_of_contDiff_torusLift v hv) x,
          spatialAdvection v v x⟫_ℝ ∂torusVolume d) =
        ∫ x : Torus d, ⟪v x, spatialAdvection v v x⟫_ℝ ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards [continuousFieldL2_coeFn_ae v
        (continuous_of_contDiff_torusLift v hv)] with x hx
      rw [hx]
    _ = 0 := integral_spatialAdvection_energy_eq_zero v hv hdiv

end AdmissibleEuler

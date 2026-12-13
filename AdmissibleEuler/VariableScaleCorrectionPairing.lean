module

public import AdmissibleEuler.SpatialVelocityCorrectionPairing
public import AdmissibleEuler.VariableScaleVelocityCorrection
import Mathlib.Tactic.Linarith

/-!
# Pairing the actual time-averaged correction

The continuous-matrix-field density pairing commutes with the genuine
time average defining the correction. The same compact time bump removes
the explicit clamp when the activation time is nonnegative. The result
identifies the literal source time integral with the existing correction,
including its genuine scalar integrability.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

-- Match the existing matrix structure used by the correction's actual
-- continuous-map-valued Bochner integral; no velocity norm is changed.
local instance timeCorrectionPairingMatrixSeminormedAddCommGroup (d : ℕ) :
    SeminormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ)).toSeminormedAddCommGroup

local instance timeCorrectionPairingMatrixContinuousENorm (d : ℕ) :
    ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (ContinuousENorm (Fin d → Fin d → ℝ))

local instance timeCorrectionPairingMatrixPseudoMetrizableSpace (d : ℕ) :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

local instance timeCorrectionPairingMapNormedAddCommGroup (d : ℕ) :
    NormedAddCommGroup C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (NormedAddCommGroup C(Torus d, Fin d → Fin d → ℝ))

local instance timeCorrectionPairingMapContinuousENorm (d : ℕ) :
    ContinuousENorm C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (ContinuousENorm C(Torus d, Fin d → Fin d → ℝ))

local instance timeCorrectionPairingMapNormedSpace (d : ℕ) :
    NormedSpace ℝ C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (NormedSpace ℝ C(Torus d, Fin d → Fin d → ℝ))

private theorem pairing_time_bump_mem {τ : ℝ}
    (hτ : smoothingTimeBump.normed (volume : Measure ℝ) τ ≠ 0) :
    τ ∈ Ioo (0 : ℝ) 1 := by
  have ht := subset_tsupport (smoothingTimeBump.normed (volume : Measure ℝ)) hτ
  rw [smoothingTimeBump.tsupport_normed_eq] at ht
  change dist τ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) at ht
  rw [Real.dist_eq] at ht
  have hb := abs_le.mp ht
  constructor <;> linarith [hb.1, hb.2]

/-- The actual correction has exactly the source time pairing formula,
and the displayed scalar integrand is genuinely integrable. The velocity
is the original actual L² path; no spatial representative is substituted. -/
theorem IsSubsolution.variableScaleVelocityCorrection_pairing_time_integral
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (F : MatrixTestField d) :
    Integrable (fun τ : ℝ => smoothingTimeBump.normed volume τ *
      matrixMeasurePairing (SmoothLinearWeakEquation.matrixDensity
        (spatialVelocityCorrection
          (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
          (variableScaleMomentRadius a h t))) F) ∧
    matrixMeasurePairing (SmoothLinearWeakEquation.matrixDensity
      (variableScaleVelocityCorrection v a h t)) F =
      ∫ τ : ℝ, smoothingTimeBump.normed volume τ *
        matrixMeasurePairing (SmoothLinearWeakEquation.matrixDensity
          (spatialVelocityCorrection
            (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
            (variableScaleMomentRadius a h t))) F := by
  let L := matrixDensityPairingCLM F
  have hi := variableScaleVelocityCorrectionIntegrand_integrable v a h
    hsub.weakly_continuous hsub.kineticEnergy_le t
  have heq (τ : ℝ) :
      L (variableScaleVelocityCorrectionIntegrand v a h t τ) =
        smoothingTimeBump.normed volume τ *
          matrixMeasurePairing (SmoothLinearWeakEquation.matrixDensity
            (spatialVelocityCorrection
              (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
              (variableScaleMomentRadius a h t))) F := by
    change L (smoothingTimeBump.normed volume τ •
      variableScaleVelocityCorrectionSpatialMap v a h t τ) = _
    rw [map_smul, smul_eq_mul]
    by_cases hz : smoothingTimeBump.normed volume τ = 0
    · simp only [hz, zero_mul]
    · have hτ : 0 < τ := (pairing_time_bump_mem hz).1
      have hs : 0 ≤ (t : ℝ) + variableScaleMomentRadius a h t * τ :=
        add_nonneg (ha.trans t.property.le)
          (mul_nonneg (variableScaleMomentRadius a h t).property.le hτ.le)
      change smoothingTimeBump.normed volume τ *
          matrixDensityPairingCLM F
            (spatialVelocityCorrectionMap (variableScaleMomentRadius a h t)
              (v (max 0 ((t : ℝ) + variableScaleMomentRadius a h t * τ)) : VelocityL2 d)) = _
      rw [max_eq_right hs, matrixDensityPairingCLM_apply]
      rfl
  refine ⟨(L.integrable_comp hi).congr (Eventually.of_forall heq), ?_⟩
  calc
    _ = L (variableScaleVelocityCorrectionMap v a h t) :=
      (matrixDensityPairingCLM_apply F (variableScaleVelocityCorrectionMap v a h t)).symm
    _ = ∫ τ : ℝ, L (variableScaleVelocityCorrectionIntegrand v a h t τ) :=
      (L.integral_comp_comm hi).symm
    _ = _ := integral_congr_ae (Eventually.of_forall heq)

end AdmissibleEuler

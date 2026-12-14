module

public import AdmissibleEuler.VariableScaleVelocityPairing
public import AdmissibleEuler.VariableScaleCorrectionPairing
public import AdmissibleEuler.VariableScalePrincipalPairing
public import AdmissibleEuler.SpatialMomentTranslationPairing
public import AdmissibleEuler.VariableScaleSubsolution
import Mathlib.Tactic.Ring

/-!
# The genuine weak equation for the actual variable-scale tail

The separately proved integrability of the moving linear, principal and
drift terms justifies the actual kernel and time Fubini steps. Their
averages are identified with the same constructed velocity, singular
principal-moment regularization and velocity correction. The isotropic
trace correction has zero contraction against each original
divergence-free test. The exact activation trace is retained.

The final theorem supplies the previously isolated tail equation from
the original subsolution alone. It assumes neither a desired averaging
identity nor any joint integrability, density of the input moment,
dimension bound, trace slack or smallness of the positive scale.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter MovingSubsolutionEquation MovingWeakIntegrability
open SpatialMomentRegularization SpatialMomentTranslationPairing SmoothLinearWeakEquation

variable {d : ℕ}

private theorem kernel_integral_iterated
    (f : ℝ × SpatialVector d → ℝ) (hf : Integrable f (smoothingKernelVolume d)) :
    (∫ p, f p ∂smoothingKernelVolume d) =
      ∫ τ : ℝ, smoothingTimeBump.normed volume τ *
        ∫ z : SpatialVector d, (smoothingSpatialBump d).normed volume z * f (τ, z) := by
  have hm := (smoothingKernel_contDiff d).continuous.measurable.ennreal_ofReal
  have hi : Integrable (fun p => smoothingKernel d p * f p)
      ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := by
    have h := (integrable_withDensity_iff_integrable_smul' hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (μ := (volume : Measure ℝ).prod (volume : Measure (SpatialVector d)))
      (g := f)).mp hf
    simpa only [ENNReal.toReal_ofReal (smoothingKernel_nonneg d _), smul_eq_mul] using h
  rw [smoothingKernelVolume_integral]
  change (∫ p, smoothingKernel d p * f p
    ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d)))) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro τ
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [smoothingKernel]
    ring

private theorem moving_source_time (a : ℝ) (h : Ioi (0 : ℝ))
    (t : Ioi a) (τ : ℝ) :
    affineTimeChange a (1 + (h : ℝ) * τ) (t : ℝ) =
      (t : ℝ) + variableScaleMomentRadius a h t * τ := by
  change a + (1 + (h : ℝ) * τ) * ((t : ℝ) - a) =
    (t : ℝ) + ((h : ℝ) * ((t : ℝ) - a)) * τ
  ring

private theorem moving_spatial_shift (a : ℝ) (h : Ioi (0 : ℝ))
    (t : Ioi a) (z : SpatialVector d) :
    ((t : ℝ) - a) • ((h : ℝ) • z) =
      (variableScaleMomentRadius a h t : ℝ) • z := by
  rw [smul_smul]
  change (((t : ℝ) - a) * (h : ℝ)) • z =
    ((h : ℝ) * ((t : ℝ) - a)) • z
  rw [mul_comm]

private theorem principal_kernel_pairing
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (F : MatrixTestField d)
    (hi : Integrable (fun p : ℝ × SpatialVector d =>
      (1 + (h : ℝ) * p.1) * matrixMeasurePairing
        (V (affineTimeChange a (1 + (h : ℝ) * p.1) (t : ℝ)))
        (translatedMatrixTest (torusProjection d (((t : ℝ) - a) • ((h : ℝ) • p.2))) F))
      (smoothingKernelVolume d)) :
    (∫ p : ℝ × SpatialVector d,
      (1 + (h : ℝ) * p.1) * matrixMeasurePairing
        (V (affineTimeChange a (1 + (h : ℝ) * p.1) (t : ℝ)))
        (translatedMatrixTest (torusProjection d (((t : ℝ) - a) • ((h : ℝ) • p.2))) F)
      ∂smoothingKernelVolume d) =
      matrixMeasurePairing (matrixDensity (variableScalePrincipalMoment a h V t)) F := by
  rw [kernel_integral_iterated _ hi]
  calc
    _ = ∫ τ : ℝ, smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
        matrixMeasurePairing (matrixDensity
          (smoothedMatrix (V ((t : ℝ) + variableScaleMomentRadius a h t * τ))
            (variableScaleMomentRadius a h t))) F := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro τ
      dsimp only
      rw [moving_source_time]
      simp_rw [moving_spatial_shift]
      rw [matrixDensity_smoothedMatrix_pairing]
      rw [mul_assoc]
      congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by ring
    _ = _ := (hsub.variableScalePrincipalMoment_pairing_time_integral a ha h t F).2.symm

private theorem drift_kernel_pairing
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (F : MatrixTestField d)
    (hi : Integrable (fun p : ℝ × SpatialVector d =>
      matrixMeasurePairing (symmetricDriftDensity ((h : ℝ) • p.2)
        (movingVelocity v a (1 + (h : ℝ) * p.1) ((h : ℝ) • p.2) (t : ℝ) : VelocityL2 d)) F)
      (smoothingKernelVolume d)) :
    (∫ p : ℝ × SpatialVector d,
      matrixMeasurePairing (symmetricDriftDensity ((h : ℝ) • p.2)
        (movingVelocity v a (1 + (h : ℝ) * p.1) ((h : ℝ) • p.2) (t : ℝ) : VelocityL2 d)) F
      ∂smoothingKernelVolume d) =
      (h : ℝ) * matrixMeasurePairing
        (matrixDensity (variableScaleVelocityCorrection v a h t)) F := by
  rw [kernel_integral_iterated _ hi]
  calc
    _ = ∫ τ : ℝ, smoothingTimeBump.normed volume τ *
        ((h : ℝ) * matrixMeasurePairing (matrixDensity
          (spatialVelocityCorrection
            (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
            (variableScaleMomentRadius a h t))) F) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro τ
      dsimp only
      congr 1
      rw [matrixDensity_spatialVelocityCorrection_pairing, ← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only
      rw [symmetricDriftDensity_pairing_smul]
      have hu : (movingVelocity v a (1 + (h : ℝ) * τ) ((h : ℝ) • z) (t : ℝ) : VelocityL2 d) =
          torusVelocityTranslation
            (torusProjection d ((variableScaleMomentRadius a h t : ℝ) • z))
            (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d) := by
        change torusVelocityTranslation
          (torusProjection d (((t : ℝ) - a) • ((h : ℝ) • z)))
          (v (affineTimeChange a (1 + (h : ℝ) * τ) (t : ℝ)) : VelocityL2 d) = _
        rw [moving_source_time, moving_spatial_shift]
      rw [hu]
      ring
    _ = (h : ℝ) * ∫ τ : ℝ, smoothingTimeBump.normed volume τ *
        matrixMeasurePairing (matrixDensity
          (spatialVelocityCorrection
            (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
            (variableScaleMomentRadius a h t))) F := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun τ => by ring
    _ = _ := by
      rw [← (hsub.variableScaleVelocityCorrection_pairing_time_integral a ha h t F).2]

private theorem normalized_moment_pairing
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ) :
    matrixMeasurePairing (matrixDensity (variableScaleNormalizedMoment E v V a h t))
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.1.contDiff_space t))) =
      matrixMeasurePairing (matrixDensity (variableScalePrincipalMoment a h V t))
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.1.contDiff_space t))) -
      (h : ℝ) * matrixMeasurePairing (matrixDensity (variableScaleVelocityCorrection v a h t))
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.1.contDiff_space t))) := by
  let F : MatrixTestField d := operatorTestField (spatialDerivative (φ t))
    (spatialDerivative_continuous (φ t) (hφ.1.1.contDiff_space t))
  have hargs : Continuous (fun x : Torus d => (t, x)) := continuous_const.prodMk continuous_id
  have hc0 := (hsub.variableScalePrincipalMoment_continuous a h).comp hargs
  have hc : Continuous (variableScalePrincipalMoment a h V t) := by
    simpa only [Function.comp_def] using hc0
  let P : C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
    ⟨variableScalePrincipalMoment a h V t, hc⟩
  let C := variableScaleVelocityCorrectionMap v a h t
  let c : ℝ := 2 * TraceNormalization.traceDiscrepancy E
    (variableScaleCorrectedMoment v V a h t) / (d : ℝ)
  let I : C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
    ContinuousMap.const (Torus d) (c • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hI : matrixDensityPairingCLM F I = 0 := by
    rw [matrixDensityPairingCLM_apply]
    exact TraceNormalization.isotropicDensity_spatialDerivative_pairing_zero c (φ t)
      (spatialDerivative_continuous (φ t) (hφ.1.1.contDiff_space t))
      (hφ.2 t (ha.trans t.property.le))
  change matrixMeasurePairing (matrixDensity (variableScaleNormalizedMoment E v V a h t)) F = _
  calc
    _ = matrixDensityPairingCLM F (P - (h : ℝ) • C + I) := by
      rw [matrixDensityPairingCLM_apply]
      rfl
    _ = matrixDensityPairingCLM F P - (h : ℝ) * matrixDensityPairingCLM F C := by
      rw [map_add, map_sub, map_smul, smul_eq_mul, hI, add_zero]
    _ = _ := by
      rw [matrixDensityPairingCLM_apply, matrixDensityPairingCLM_apply]
      rfl

/-- Every original subsolution gives the actual variable-scale tail weak
equation, with genuine integrability and the unchanged activation trace.
No additional positivity slack or dimension hypothesis is needed here. -/
theorem IsSubsolution.hasVariableScaleTailEquation
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) :
    HasVariableScaleTailEquation E v V a h := by
  intro φ hφ
  have hterms := movingTerms_integrable_kernel_product hsub ha h.property.le φ hφ.1
  have hmean : IntegrableOn
      (fun t : ℝ => ∫ p : ℝ × SpatialVector d,
        movingWeakIntegrand v V a (1 + (h : ℝ) * p.1) ((h : ℝ) • p.2) φ hφ.1 t
          ∂smoothingKernelVolume d) (Ici a) :=
    (movingWeakIntegrand_integrable_kernel_product hsub ha h.property.le φ hφ.1).integral_prod_left
  have heq : (fun t : ℝ => ∫ p : ℝ × SpatialVector d,
      movingWeakIntegrand v V a (1 + (h : ℝ) * p.1) ((h : ℝ) • p.2) φ hφ.1 t
        ∂smoothingKernelVolume d) =ᵐ[volume.restrict (Ioi a)]
      subsolutionTestIntegrand (variableScaleVelocity v a (h : ℝ))
        (variableScaleMomentSplice E v V a h) φ hφ.1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hterms.1.prod_right_ae,
      ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hterms.2.1.prod_right_ae,
      ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hterms.2.2.prod_right_ae]
      with t ht hiL hiP hiD
    let t' : Ioi a := ⟨t, ht⟩
    let F : MatrixTestField d := operatorTestField (spatialDerivative (φ t))
      (spatialDerivative_continuous (φ t) (hφ.1.1.contDiff_space t))
    have hg : Continuous (timeDerivative φ t) := by
      have hargs : Continuous (fun x : Torus d => (t, x)) :=
        continuous_const.prodMk continuous_id
      have hc := (timeDerivative_joint_continuous φ hφ.1.1).comp hargs
      simpa only [Function.comp_def] using hc
    have hL := hsub.variableScaleVelocity_linear_pairing ha h.property.le ht.le
      (timeDerivative φ t) hg
    have hP := principal_kernel_pairing hsub a ha h t' F hiP
    have hD := drift_kernel_pairing hsub a ha h t' F hiD
    have hiLP : Integrable (fun p : ℝ × SpatialVector d =>
        kernelMovingLinearTerm v a (h : ℝ) φ (t, p) +
          kernelMovingPrincipalTerm V a (h : ℝ) φ hφ.1 (t, p))
        (smoothingKernelVolume d) := hiL.add hiP
    change (∫ p : ℝ × SpatialVector d,
      kernelMovingLinearTerm v a (h : ℝ) φ (t, p) +
        kernelMovingPrincipalTerm V a (h : ℝ) φ hφ.1 (t, p) -
        kernelMovingDriftTerm v a (h : ℝ) φ hφ.1 (t, p) ∂smoothingKernelVolume d) = _
    rw [integral_sub hiLP hiD, integral_add hiL hiP]
    dsimp only [kernelMovingLinearTerm, kernelMovingPrincipalTerm, kernelMovingDriftTerm]
    rw [hL.2, hP, hD]
    rw [subsolutionTestIntegrand, variableScaleMomentSplice_eq_density E v V a h t']
    rw [normalized_moment_pairing hsub a ha h t' φ hφ]
    ring
  refine ⟨(hmean.mono_set Ioi_subset_Ici_self).congr heq, ?_⟩
  have he := movingWeakEquation_kernel_average hsub ha h.property.le φ hφ
  rw [integral_Ici_eq_integral_Ioi, integral_congr_ae heq] at he
  exact he

end AdmissibleEuler

module

public import AdmissibleEuler.MatrixAverageCovariance
public import AdmissibleEuler.SpatialCovariance
public import AdmissibleEuler.VariableScaleCorrectedMoment
public import AdmissibleEuler.VariableScaleVelocityField
public import AdmissibleEuler.SubsolutionBlend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covariance of the actual variable-scale fields

The fixed normalized time bump defines a genuine probability measure.
The same source-time spatial velocity and corrected matrix are integrable
in this measure, including the squared Euclidean velocity norm. Their
averages are exactly the already constructed velocity field and corrected
moment. Singular source matrix measures are retained through their actual
continuous-test pairings.

The original almost-everywhere Reynolds positivity is pulled through the
positive affine source-time map. The fixed-spatial covariance inequality
and the additional nonnegative `h τ` principal moment then give positivity
of every sampled Reynolds matrix almost everywhere in the time kernel.
The finite-dimensional probability-space covariance theorem proves the
actual corrected-field inequality. The final theorem supplies this proved
covariance to the source trace normalization, with its original small-scale
condition and tail slack.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set SpatialMomentRegularization MatrixAverageCovariance
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

variable {d : ℕ}

-- Use the existing elementwise matrix norm for the matrix-valued Bochner
-- averages, with its inherited seminormed structure selected locally.
local instance covarianceMatrixSeminormedAddCommGroup (d : ℕ) :
    SeminormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ)).toSeminormedAddCommGroup

-- Select the continuous extended norm already carried by the same finite
-- product topology and elementwise supremum norm.
local instance covarianceMatrixContinuousENorm (d : ℕ) :
    ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (ContinuousENorm (Fin d → Fin d → ℝ))

local instance covarianceMatrixPseudoMetrizableSpace (d : ℕ) :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

/-- The literal normalized time factor of the fixed source product kernel. -/
def smoothingTimeKernelVolume : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    (fun τ => ENNReal.ofReal (smoothingTimeBump.normed volume τ))

private theorem covariance_time_bump_continuous :
    Continuous (smoothingTimeBump.normed (volume : Measure ℝ)) := by
  have h : ContDiff ℝ ∞ (smoothingTimeBump.normed (volume : Measure ℝ)) :=
    smoothingTimeBump.contDiff_normed
  exact h.continuous

private theorem covariance_time_bump_hasCompactSupport :
    HasCompactSupport (smoothingTimeBump.normed (volume : Measure ℝ)) := by
  change IsCompact (tsupport (smoothingTimeBump.normed (volume : Measure ℝ)))
  rw [smoothingTimeBump.tsupport_normed_eq]
  exact isCompact_closedBall _ _

private theorem covariance_time_bump_nonzero_mem {τ : ℝ}
    (hτ : smoothingTimeBump.normed (volume : Measure ℝ) τ ≠ 0) :
    τ ∈ Ioo (0 : ℝ) 1 := by
  have ht := subset_tsupport (smoothingTimeBump.normed (volume : Measure ℝ)) hτ
  rw [smoothingTimeBump.tsupport_normed_eq] at ht
  change dist τ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) at ht
  rw [Real.dist_eq] at ht
  have hb := abs_le.mp ht
  constructor <;> linarith [hb.1, hb.2]

/-- The actual time density has exactly unit total mass. -/
theorem smoothingTimeKernelVolume_univ : smoothingTimeKernelVolume univ = 1 := by
  calc
    smoothingTimeKernelVolume univ =
        ∫⁻ τ : ℝ, ENNReal.ofReal (smoothingTimeBump.normed volume τ) := by
      rw [smoothingTimeKernelVolume, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
    _ = ENNReal.ofReal (∫ τ : ℝ, smoothingTimeBump.normed volume τ) :=
      (ofReal_integral_eq_lintegral_ofReal smoothingTimeBump.integrable_normed
        (Eventually.of_forall smoothingTimeBump.nonneg_normed)).symm
    _ = 1 := by rw [smoothingTimeBump.integral_normed]; simp

/-- Genuine integrability in the time probability density is equivalent
to integrability of the literal scalar-weighted source integrand. -/
theorem smoothingTimeKernelVolume_integrable_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    Integrable f smoothingTimeKernelVolume ↔
      Integrable (fun τ => smoothingTimeBump.normed volume τ • f τ) (volume : Measure ℝ) := by
  have hm := covariance_time_bump_continuous.measurable.ennreal_ofReal
  simpa only [smoothingTimeKernelVolume,
    ENNReal.toReal_ofReal (smoothingTimeBump.nonneg_normed _)] using
    (integrable_withDensity_iff_integrable_smul' hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (μ := (volume : Measure ℝ)) (g := f))

/-- The actual time expectation is the original weighted Bochner integral. -/
theorem smoothingTimeKernelVolume_integral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℝ → F) :
    (∫ τ, f τ ∂smoothingTimeKernelVolume) =
      ∫ τ : ℝ, smoothingTimeBump.normed volume τ • f τ := by
  have hm := covariance_time_bump_continuous.measurable.ennreal_ofReal
  simpa only [smoothingTimeKernelVolume,
    ENNReal.toReal_ofReal (smoothingTimeBump.nonneg_normed _)] using
    (integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
      (μ := (volume : Measure ℝ)))

/-- The same expectation is exactly the source time integral on `(0,1)`. -/
theorem smoothingTimeKernelVolume_integral_source
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℝ → F) :
    (∫ τ, f τ ∂smoothingTimeKernelVolume) =
      ∫ τ in Ioo (0 : ℝ) 1, smoothingTimeBump.normed volume τ • f τ := by
  rw [smoothingTimeKernelVolume_integral]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro τ hτ
  have hzero : smoothingTimeBump.normed volume τ = 0 := by
    by_contra hn
    exact hτ (covariance_time_bump_nonzero_mem hn)
  rw [hzero, zero_smul]

private theorem smoothingTimeKernelVolume_ae_of_restrict {p : ℝ → Prop}
    (hp : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) 1), p τ) :
    ∀ᵐ τ ∂smoothingTimeKernelVolume, p τ := by
  change ∀ᵐ τ ∂(volume : Measure ℝ).withDensity
    (fun τ => ENNReal.ofReal (smoothingTimeBump.normed volume τ)), p τ
  apply (ae_withDensity_iff covariance_time_bump_continuous.measurable.ennreal_ofReal).mpr
  have hfull := (ae_restrict_iff' measurableSet_Ioo).mp hp
  filter_upwards [hfull] with τ hτ hnonzero
  apply hτ
  apply covariance_time_bump_nonzero_mem
  intro hzero
  apply hnonzero
  simp only [hzero, ENNReal.ofReal_zero]

private theorem covariance_ae_source_time (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a)
    (p : ℝ → Prop) (hp : ∀ᵐ s ∂volume.restrict (Ioi a), p s) :
    ∀ᵐ τ ∂smoothingTimeKernelVolume,
      p ((t : ℝ) + variableScaleMomentRadius a h t * τ) := by
  let r : ℝ := variableScaleMomentRadius a h t
  have hr : 0 < r := (variableScaleMomentRadius a h t).property
  have hscale : Measure.QuasiMeasurePreserving (fun τ : ℝ => r * τ) volume volume := by
    refine ⟨measurable_const.mul measurable_id, ?_⟩
    have hmap : Measure.map (fun τ : ℝ => r * τ) volume =
        ENNReal.ofReal r⁻¹ • (volume : Measure ℝ) := by
      have heq : affineTimeChange 0 r = (fun τ : ℝ => r * τ) := by
        funext τ
        change 0 + r * (τ - 0) = r * τ
        ring
      rw [← heq]
      exact map_affineTimeChange_volume 0 hr
    rw [hmap]
    exact Measure.smul_absolutelyContinuous
  have hforward : Measure.QuasiMeasurePreserving (fun τ : ℝ => (t : ℝ) + r * τ)
      volume volume :=
    (measurePreserving_add_left (volume : Measure ℝ) (t : ℝ)).quasiMeasurePreserving.comp hscale
  have hpfull : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioi a → p s :=
    (ae_restrict_iff' measurableSet_Ioi).mp hp
  have hpull := hforward.ae hpfull
  apply smoothingTimeKernelVolume_ae_of_restrict
  filter_upwards [ae_restrict_of_ae hpull, ae_restrict_mem measurableSet_Ioo] with τ hτ hmem
  apply hτ
  change a < (t : ℝ) + r * τ
  have hpos : 0 < r * τ := mul_pos hr hmem.1
  have ht : a < (t : ℝ) := t.property
  linarith only [ht, hpos]

private theorem covariance_source_velocity
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (x : Torus d) :
    Integrable (fun τ : ℝ => spatialKernelVelocity
      (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
      (variableScaleMomentRadius a h t) x) smoothingTimeKernelVolume ∧
    (∫ τ, spatialKernelVelocity
      (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
      (variableScaleMomentRadius a h t) x ∂smoothingTimeKernelVolume) =
        variableScaleVelocityField v a h t x := by
  have hs := variableScaleVelocityField_source_time_integral v ha h
    hV.weakly_continuous hV.kineticEnergy_le t x
  constructor
  · apply (smoothingTimeKernelVolume_integrable_iff _).mpr
    simpa only [variableScaleMomentRadius, variableScaleVelocityFieldRadius] using hs.1
  · rw [smoothingTimeKernelVolume_integral_source]
    simpa only [variableScaleMomentRadius, variableScaleVelocityFieldRadius] using hs.2.symm

private theorem covariance_source_velocity_sq_integrable
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (x : Torus d) :
    Integrable (fun τ : ℝ => ‖spatialKernelVelocity
      (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
      (variableScaleMomentRadius a h t) x‖ ^ 2) smoothingTimeKernelVolume := by
  let r := variableScaleMomentRadius a h t
  let G : ℝ → SpatialVector d := fun τ => spatialKernelVelocity
    (v (max 0 ((t : ℝ) + r * τ)) : VelocityL2 d) r x
  have hmap : Continuous (fun τ : ℝ => variableScaleVelocitySpatialMap v a h t τ) := by
    have harg : Continuous (fun τ : ℝ => (t, τ)) :=
      continuous_const.prodMk continuous_id
    have hc := (variableScaleVelocitySpatialMap_joint_continuous v a h
      hV.weakly_continuous hV.kineticEnergy_le).comp harg
    simpa only [Function.comp_def] using hc
  have hG : Continuous G := by
    have heq : G = fun τ : ℝ => variableScaleVelocitySpatialMap v a h t τ x := by
      funext τ
      rfl
    rw [heq]
    have heval : Continuous (fun p : C(Torus d, SpatialVector d) × Torus d => p.1 p.2) :=
      continuous_eval
    exact heval.comp (hmap.prodMk continuous_const)
  have hi : Integrable (fun τ : ℝ => smoothingTimeBump.normed volume τ * ‖G τ‖ ^ 2)
      (volume : Measure ℝ) :=
    (covariance_time_bump_continuous.mul (hG.norm.pow 2)).integrable_of_hasCompactSupport
      covariance_time_bump_hasCompactSupport.mul_right
  apply (smoothingTimeKernelVolume_integrable_iff _).mpr
  apply hi.congr
  filter_upwards with τ
  by_cases hzero : smoothingTimeBump.normed volume τ = 0
  · simp only [hzero, zero_mul, zero_smul]
  · have hτ : 0 < τ := (covariance_time_bump_nonzero_mem hzero).1
    have hs : 0 ≤ (t : ℝ) + r * τ :=
      add_nonneg (ha.trans t.property.le) (mul_nonneg r.property.le hτ.le)
    simp only [G, max_eq_right hs, r, smul_eq_mul]

private theorem covariance_source_principal_entry
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (x : Torus d) (i j : Fin d) :
    Integrable (fun τ : ℝ => (1 + (h : ℝ) * τ) *
      smoothedMatrix (V ((t : ℝ) + variableScaleMomentRadius a h t * τ))
        (variableScaleMomentRadius a h t) x i j) smoothingTimeKernelVolume ∧
    (∫ τ, (1 + (h : ℝ) * τ) *
      smoothedMatrix (V ((t : ℝ) + variableScaleMomentRadius a h t * τ))
        (variableScaleMomentRadius a h t) x i j ∂smoothingTimeKernelVolume) =
      variableScalePrincipalMoment a h V t x i j := by
  have hs := hV.variableScaleMomentEntry_source_time_integral a ha h t x i j
  constructor
  · apply (smoothingTimeKernelVolume_integrable_iff _).mpr
    simpa only [smul_eq_mul, smoothedMatrix, mul_assoc] using hs.1
  · rw [smoothingTimeKernelVolume_integral_source]
    simpa only [smul_eq_mul, smoothedMatrix, mul_assoc] using hs.2.symm

private theorem covariance_source_correction
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (x : Torus d) :
    Integrable (fun τ : ℝ => spatialVelocityCorrection
      (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
      (variableScaleMomentRadius a h t) x) smoothingTimeKernelVolume ∧
    (∫ τ, spatialVelocityCorrection
      (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
      (variableScaleMomentRadius a h t) x ∂smoothingTimeKernelVolume) =
        variableScaleVelocityCorrection v a h t x := by
  have hs := variableScaleVelocityCorrection_source_time_integral v ha h
    hV.weakly_continuous hV.kineticEnergy_le t x
  exact ⟨(smoothingTimeKernelVolume_integrable_iff _).mpr hs.1,
    (smoothingTimeKernelVolume_integral_source _).trans hs.2.symm⟩

private def covarianceEntryCLM (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ))

private theorem covariance_entry_integral
    (C : ℝ → Matrix (Fin d) (Fin d) ℝ) (μ : Measure ℝ) (hC : Integrable C μ)
    (i j : Fin d) :
    Integrable (fun τ => C τ i j) μ ∧
      (∫ τ, C τ i j ∂μ) = (∫ τ, C τ ∂μ) i j :=
  ⟨(covarianceEntryCLM i j).integrable_comp hC,
    (covarianceEntryCLM i j).integral_comp_comm hC⟩

private theorem covariance_combination_data
    (P C : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (Pbar Cbar : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ]
    (hP : ∀ i j : Fin d,
      Integrable (fun τ => (1 + h * τ) * P τ i j) μ ∧
        (∫ τ, (1 + h * τ) * P τ i j ∂μ) = Pbar i j)
    (hC : ∀ i j : Fin d,
      Integrable (fun τ => C τ i j) μ ∧ (∫ τ, C τ i j ∂μ) = Cbar i j) :
    (∀ i j : Fin d,
      Integrable (fun τ => ((1 + h * τ) • P τ - h • C τ + h ^ 2 • 1) i j) μ) ∧
      matrixAverage (fun τ => (1 + h * τ) • P τ - h • C τ + h ^ 2 • 1) μ =
        Pbar - h • Cbar + h ^ 2 • 1 := by
  constructor
  · intro i j
    change Integrable (fun τ => (1 + h * τ) * P τ i j - h * C τ i j +
      h ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j) μ
    exact ((hP i j).1.sub ((hC i j).1.const_mul h)).add (integrable_const _)
  · ext i j
    change (∫ τ, (1 + h * τ) * P τ i j - h * C τ i j +
      h ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j ∂μ) =
        Pbar i j - h * Cbar i j + h ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j
    have hdiff : Integrable
        (fun τ => (1 + h * τ) * P τ i j - h * C τ i j) μ :=
      (hP i j).1.sub ((hC i j).1.const_mul h)
    rw [integral_add hdiff (integrable_const _),
      integral_sub (hP i j).1 ((hC i j).1.const_mul h), integral_const_mul,
      (hP i j).2, (hC i j).2]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private theorem covariance_sample_posSemidef
    (u : VelocityL2 d) (V : MatrixSignedMeasure d)
    (hdefect : IsPosSemidefMeasure (V - velocityMoment u))
    (r : Ioi (0 : ℝ)) (x : Torus d) (h τ : ℝ) (hτ : 0 ≤ h * τ) :
    Matrix.PosSemidef ((1 + h * τ) • smoothedMatrix V r x -
      h • spatialVelocityCorrection u r x + h ^ 2 • 1 -
        Matrix.vecMulVec (spatialKernelVelocity u r x) (spatialKernelVelocity u r x)) := by
  have hmoment : IsPosSemidefMeasure V := by
    have hsum := hdefect.add (velocityMoment_isPosSemidefMeasure u)
    simpa only [sub_add_cancel] using hsum
  have hbase := SpatialCovariance.moment_covariance_posSemidef u V hdefect r x h
  have hextra := (smoothedMatrix_posSemidef V hmoment r x).smul hτ
  have hsum := hbase.add hextra
  convert hsum using 1
  ext i j
  change (1 + h * τ) * smoothedMatrix V r x i j -
    h * spatialVelocityCorrection u r x i j + h ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j -
      spatialKernelVelocity u r x i * spatialKernelVelocity u r x j =
    (smoothedMatrix V r x i j - h * spatialVelocityCorrection u r x i j +
      h ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j -
        spatialKernelVelocity u r x i * spatialKernelVelocity u r x j) +
          (h * τ) * smoothedMatrix V r x i j
  ring

/-- The literal source corrected moment satisfies the covariance inequality
for the already constructed continuous velocity field. All source-time
integrability and almost-everywhere positivity follow from the actual
subsolution hypotheses, including for singular matrix moments. -/
theorem IsSubsolution.variableScaleCorrectedMoment_covariance
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (x : Torus d) :
    Matrix.PosSemidef (variableScaleCorrectedMoment v V a h t x + (h : ℝ) ^ 2 • 1 -
      Matrix.vecMulVec (variableScaleVelocityField v a h t x)
        (variableScaleVelocityField v a h t x)) := by
  letI : IsProbabilityMeasure smoothingTimeKernelVolume := ⟨smoothingTimeKernelVolume_univ⟩
  let r := variableScaleMomentRadius a h t
  let s : ℝ → ℝ := fun τ => (t : ℝ) + r * τ
  let u : ℝ → SpatialVector d := fun τ => spatialKernelVelocity (v (s τ) : VelocityL2 d) r x
  let P : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ => smoothedMatrix (V (s τ)) r x
  let C : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ =>
    spatialVelocityCorrection (v (s τ) : VelocityL2 d) r x
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ =>
    (1 + (h : ℝ) * τ) • P τ - (h : ℝ) • C τ + (h : ℝ) ^ 2 • 1
  have hu : Integrable u smoothingTimeKernelVolume :=
    (covariance_source_velocity hV a ha h t x).1
  have hu2 : Integrable (fun τ => ‖u τ‖ ^ 2) smoothingTimeKernelVolume :=
    covariance_source_velocity_sq_integrable hV a ha h t x
  have huMean : (∫ τ, u τ ∂smoothingTimeKernelVolume) =
      variableScaleVelocityField v a h t x :=
    (covariance_source_velocity hV a ha h t x).2
  have hC : Integrable C smoothingTimeKernelVolume :=
    (covariance_source_correction hV a ha h t x).1
  have hCMean : (∫ τ, C τ ∂smoothingTimeKernelVolume) =
      variableScaleVelocityCorrection v a h t x :=
    (covariance_source_correction hV a ha h t x).2
  have hCent (i j : Fin d) :
      Integrable (fun τ => C τ i j) smoothingTimeKernelVolume ∧
        (∫ τ, C τ i j ∂smoothingTimeKernelVolume) =
          variableScaleVelocityCorrection v a h t x i j := by
    obtain ⟨hi, hm⟩ := covariance_entry_integral C smoothingTimeKernelVolume hC i j
    refine ⟨hi, ?_⟩
    rw [hm, hCMean]
  have hP (i j : Fin d) :
      Integrable (fun τ => (1 + (h : ℝ) * τ) * P τ i j) smoothingTimeKernelVolume ∧
        (∫ τ, (1 + (h : ℝ) * τ) * P τ i j ∂smoothingTimeKernelVolume) =
          variableScalePrincipalMoment a h V t x i j :=
    covariance_source_principal_entry hV a ha h t x i j
  have hMD := covariance_combination_data P C (variableScalePrincipalMoment a h V t x)
    (variableScaleVelocityCorrection v a h t x) (h : ℝ) smoothingTimeKernelVolume hP hCent
  have hM (i j : Fin d) : Integrable (fun τ => M τ i j) smoothingTimeKernelVolume :=
    hMD.1 i j
  have hMMean : matrixAverage M smoothingTimeKernelVolume =
      variableScaleCorrectedMoment v V a h t x + (h : ℝ) ^ 2 • 1 := hMD.2
  have htail : ∀ᵐ q ∂volume.restrict (Ioi a),
      IsPosSemidefMeasure (V q - velocityMoment (v q : VelocityL2 d)) :=
    ae_restrict_of_ae_restrict_of_subset (fun q hq => ha.trans hq.le) hV.positive_defect
  have hsource := covariance_ae_source_time a h t _ htail
  have htime : ∀ᵐ τ ∂smoothingTimeKernelVolume, τ ∈ Ioo (0 : ℝ) 1 :=
    smoothingTimeKernelVolume_ae_of_restrict (ae_restrict_mem measurableSet_Ioo)
  have hpos : ∀ᵐ τ ∂smoothingTimeKernelVolume,
      (MatrixPerturbation.reynoldsStress (fun i => u τ i) (M τ)).PosSemidef := by
    filter_upwards [hsource, htime] with τ hτ hτmem
    exact covariance_sample_posSemidef (v (s τ) : VelocityL2 d) (V (s τ)) hτ r x
      (h : ℝ) τ (mul_nonneg h.property.le hτmem.1.le)
  have havg := matrixAverage_reynolds_posSemidef u M smoothingTimeKernelVolume hu hu2 hM hpos
  simpa only [MatrixPerturbation.reynoldsStress, huMean, hMMean] using havg

/-- The proved covariance and the original source trace slack give strict
positivity of the actual normalized Reynolds matrix at every point after
activation, under the source small-scale condition. -/
theorem IsSubsolution.variableScaleNormalizedMoment_posDef
    (hd : 0 < d) {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (slack : ℝ)
    (hslack0 : 0 < slack)
    (hslack : ∀ᵐ s ∂volume.restrict (Ioi a),
      (1 / 2 : ℝ) * (∑ i : Fin d, V s i i univ) ≤ E - slack)
    (hsmall : (h : ℝ) < min 1 (slack / (2 * E + (d : ℝ)))) (x : Torus d) :
    Matrix.PosDef (variableScaleNormalizedMoment E v V a h t x -
      Matrix.vecMulVec (variableScaleVelocityField v a h t x)
        (variableScaleVelocityField v a h t x)) := by
  exact hV.variableScaleNormalizedMoment_posDef_of_covariance hd a ha h t slack
    hslack0 hslack hsmall (variableScaleVelocityField v a h t)
    (fun y => hV.variableScaleCorrectedMoment_covariance a ha h t y) x

end AdmissibleEuler

module

public import AdmissibleEuler.VariableScaleVelocity
public import AdmissibleEuler.WeightedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jensen's inequality for the actual variable-scale velocity average

The fixed normalized kernel defines a genuine probability measure on its
Euclidean parameter space. The same Bochner average is its expectation.
The source energy ceiling supplies integrability of both the samples and
their squared Hilbert norms. Expanding a nonnegative variance gives the
actual Jensen bound, with no pointwise spatial representative of the path.

The final inequality retains the original source time and spatial shift;
its scalar integrand is genuinely integrable. This is a pointwise-in-time
estimate, not yet the weighted strong-convergence conclusion of Lemma 3.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set

/-- The actual fixed product kernel as a probability density. -/
def smoothingKernelVolume (d : ℕ) : Measure (ℝ × SpatialVector d) :=
  ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))).withDensity
    (fun p => ENNReal.ofReal (smoothingKernel d p))

/-- Its mass is the already established exact normalization. -/
theorem smoothingKernelVolume_univ (d : ℕ) : smoothingKernelVolume d univ = 1 := by
  calc
    smoothingKernelVolume d univ =
        ∫⁻ p, ENNReal.ofReal (smoothingKernel d p)
          ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := by
      rw [smoothingKernelVolume, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
    _ = ENNReal.ofReal (∫ p, smoothingKernel d p
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d)))) :=
      (ofReal_integral_eq_lintegral_ofReal (smoothingKernel_integrable d)
        (Eventually.of_forall (smoothingKernel_nonneg d))).symm
    _ = 1 := by rw [smoothingKernel_integral]; simp

instance smoothingKernelVolume_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (smoothingKernelVolume d) :=
  ⟨smoothingKernelVolume_univ d⟩

/-- Integrating against the probability measure is exactly the original
kernel-weighted Bochner integral. Integrability is handled separately. -/
theorem smoothingKernelVolume_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (d : ℕ) (f : ℝ × SpatialVector d → F) :
    (∫ p, f p ∂smoothingKernelVolume d) =
      ∫ p, smoothingKernel d p • f p
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := by
  have hm := (smoothingKernel_contDiff d).continuous.measurable.ennreal_ofReal
  simpa only [smoothingKernelVolume,
    ENNReal.toReal_ofReal (smoothingKernel_nonneg d _)] using
    (integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
      (μ := (volume : Measure ℝ).prod (volume : Measure (SpatialVector d))))

private theorem sample_norm_le {d : ℕ}
    (v : ℝ → SolenoidalL2 d) (a h t : ℝ) {E : ℝ}
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (p : ℝ × SpatialVector d) :
    ‖variableScaleVelocitySample v a h t p‖ ≤ Real.sqrt (2 * E) := by
  unfold variableScaleVelocitySample
  rw [LinearIsometry.norm_map]
  apply Real.le_sqrt_of_sq_le
  have hb := hE (max 0 (t + h * (t - a) * p.1)) (le_max_left _ _)
  change (1 / 2 : ℝ) * ‖v (max 0 (t + h * (t - a) * p.1))‖ ^ 2 ≤ E at hb
  linarith

/-- Actual sample integrability in the normalized kernel measure follows
from weak measurability and the source norm ceiling. -/
theorem variableScaleVelocitySample_integrable_kernel {d : ℕ}
    (v : ℝ → SolenoidalL2 d) (a h t : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Integrable (variableScaleVelocitySample v a h t) (smoothingKernelVolume d) := by
  refine (integrable_const (Real.sqrt (2 * E))).mono'
    (variableScaleVelocitySample_stronglyMeasurable v a h t hv).aestronglyMeasurable ?_
  exact Eventually.of_forall (sample_norm_le v a h t hE)

/-- The same energy ceiling supplies genuine squared-sample integrability. -/
theorem variableScaleVelocitySample_sq_integrable_kernel {d : ℕ}
    (v : ℝ → SolenoidalL2 d) (a h t : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Integrable (fun p => ‖variableScaleVelocitySample v a h t p‖ ^ 2)
      (smoothingKernelVolume d) := by
  have hm := (variableScaleVelocitySample_stronglyMeasurable v a h t hv).norm.pow 2
  refine (integrable_const (2 * E)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  unfold variableScaleVelocitySample
  rw [LinearIsometry.norm_map]
  have hb := hE (max 0 (t + h * (t - a) * p.1)) (le_max_left _ _)
  change (1 / 2 : ℝ) * ‖v (max 0 (t + h * (t - a) * p.1))‖ ^ 2 ≤ E at hb
  linarith

private theorem probability_norm_sq_integral_le
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → H}
    (hf : Integrable f μ) (hs : Integrable (fun p => ‖f p‖ ^ 2) μ) :
    ‖∫ p, f p ∂μ‖ ^ 2 ≤ ∫ p, ‖f p‖ ^ 2 ∂μ := by
  let m := ∫ p, f p ∂μ
  have hpair : Integrable (fun p => inner ℝ m (f p)) μ :=
    (innerSL ℝ m).integrable_comp hf
  have hmean : (∫ p, inner ℝ m (f p) ∂μ) = ‖m‖ ^ 2 := by
    have hc : (∫ p, inner ℝ m (f p) ∂μ) = inner ℝ m m := by
      simpa only [innerSL_apply_apply] using (innerSL ℝ m).integral_comp_comm hf
    simpa only [real_inner_self_eq_norm_sq] using hc
  have hnonneg : 0 ≤ ∫ p, ‖f p‖ ^ 2 - 2 * inner ℝ m (f p) + ‖m‖ ^ 2 ∂μ := by
    apply integral_nonneg
    intro p
    change 0 ≤ ‖f p‖ ^ 2 - 2 * inner ℝ m (f p) + ‖m‖ ^ 2
    have h := sq_nonneg ‖m - f p‖
    rw [norm_sub_sq_real] at h
    linarith
  have hsubInt : Integrable (fun p => ‖f p‖ ^ 2 - 2 * inner ℝ m (f p)) μ :=
    hs.sub (hpair.const_mul 2)
  have hsub : (∫ p, ‖f p‖ ^ 2 - 2 * inner ℝ m (f p) ∂μ) =
      (∫ p, ‖f p‖ ^ 2 ∂μ) - 2 * (∫ p, inner ℝ m (f p) ∂μ) := by
    calc
      _ = (∫ p, ‖f p‖ ^ 2 ∂μ) - (∫ p, 2 * inner ℝ m (f p) ∂μ) :=
        integral_sub hs (hpair.const_mul 2)
      _ = _ := by rw [integral_const_mul]
  have hsum : (∫ p, ‖f p‖ ^ 2 - 2 * inner ℝ m (f p) + ‖m‖ ^ 2 ∂μ) =
      (∫ p, ‖f p‖ ^ 2 ∂μ) - 2 * (∫ p, inner ℝ m (f p) ∂μ) + ‖m‖ ^ 2 := by
    calc
      _ = (∫ p, ‖f p‖ ^ 2 - 2 * inner ℝ m (f p) ∂μ) + (∫ _ : X, ‖m‖ ^ 2 ∂μ) :=
        integral_add hsubInt (integrable_const _)
      _ = _ := by
        rw [hsub]
        simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hsum, hmean] at hnonneg
  change ‖m‖ ^ 2 ≤ _
  linarith

/-- The actual squared norm of the Bochner average is bounded by the
average of the actual squared Hilbert norms of its translated samples. -/
theorem variableScaleVelocity_norm_sq_le_average {d : ℕ}
    (v : ℝ → SolenoidalL2 d) (a h t : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    ‖variableScaleVelocity v a h t‖ ^ 2 ≤
      ∫ p, smoothingKernel d p * ‖variableScaleVelocitySample v a h t p‖ ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := by
  have h := probability_norm_sq_integral_le
    (variableScaleVelocitySample_integrable_kernel v a h t hv hE)
    (variableScaleVelocitySample_sq_integrable_kernel v a h t hv hE)
  simpa only [smoothingKernelVolume_integral, smul_eq_mul,
    variableScaleVelocity, variableScaleVelocityIntegrand] using h

/-- On the source parameter region, Jensen's bound uses exactly the
unclamped source time. Spatial translations preserve the Hilbert norm.
The scalar kernel integral is proved integrable before the estimate. -/
theorem variableScaleVelocity_norm_sq_le_source_average {d : ℕ}
    (v : ℝ → SolenoidalL2 d) {a h t E : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : a ≤ t)
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Integrable (fun p : ℝ × SpatialVector d =>
      smoothingKernel d p * ‖v (t + h * (t - a) * p.1)‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) ∧
    ‖variableScaleVelocity v a h t‖ ^ 2 ≤
      ∫ p : ℝ × SpatialVector d, smoothingKernel d p * ‖v (t + h * (t - a) * p.1)‖ ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := by
  have heq (p : ℝ × SpatialVector d) :
      smoothingKernel d p * ‖variableScaleVelocitySample v a h t p‖ ^ 2 =
        smoothingKernel d p * ‖v (t + h * (t - a) * p.1)‖ ^ 2 := by
    by_cases hk : smoothingKernel d p = 0
    · simp only [hk, zero_mul]
    · have hτ : 0 < p.1 :=
        (smoothingKernel_tsupport_inside d (subset_tsupport _ hk)).1.1
      have hs : 0 ≤ t + h * (t - a) * p.1 :=
        add_nonneg (ha.trans ht) (mul_nonneg (mul_nonneg hh (sub_nonneg.mpr ht)) hτ.le)
      simp only [variableScaleVelocitySample, max_eq_right hs, LinearIsometry.norm_map]
  have hm := (smoothingKernel_contDiff d).continuous.measurable.ennreal_ofReal
  have hi := variableScaleVelocitySample_sq_integrable_kernel v a h t hv hE
  have hir : Integrable (fun p => smoothingKernel d p *
      ‖variableScaleVelocitySample v a h t p‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := by
    have hc := (integrable_withDensity_iff_integrable_smul' hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (μ := (volume : Measure ℝ).prod (volume : Measure (SpatialVector d)))
      (g := fun p => ‖variableScaleVelocitySample v a h t p‖ ^ 2)).mp hi
    simpa only [ENNReal.toReal_ofReal (smoothingKernel_nonneg d _), smul_eq_mul] using hc
  refine ⟨hir.congr (Eventually.of_forall heq), ?_⟩
  calc
    _ ≤ _ := variableScaleVelocity_norm_sq_le_average v a h t hv hE
    _ = _ := integral_congr_ae (Eventually.of_forall heq)

end AdmissibleEuler

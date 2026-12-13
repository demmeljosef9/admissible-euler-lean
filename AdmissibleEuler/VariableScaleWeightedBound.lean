module

public import AdmissibleEuler.BoundedEnergyTimeAverage
public import AdmissibleEuler.VariableScaleVelocityJensen
public import AdmissibleEuler.VariableScaleVelocityContinuity
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The actual weighted energy bound for variable-scale smoothing

The source path is only weakly continuous on nonnegative time and has an
every-time kinetic energy ceiling. Joint strong measurability of its
clamped scalar energy and an integrable exponential majorant justify
Fubini against the actual normalized kernel measure.

Jensen's inequality then reduces the weighted tail estimate to the proved
bounded scalar affine-time estimate, with scale `1 + h * τ`. Almost every
kernel parameter has `0 < τ < 1`. The resulting error is `2 E h exp(-a)`.
Keeping the original path through the activation time gives the same
bound for the source's full weighted squared norm. No pointwise spatial
representative, norm-continuous source path or unrestricted weighted
dilation operator is used.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set

variable {d : ℕ}

private theorem source_norm_sq_le
    (v : ℝ → SolenoidalL2 d) {E s : ℝ}
    (hE : ∀ t : ℝ, 0 ≤ t → kineticEnergy (v t : VelocityL2 d) ≤ E)
    (hs : 0 ≤ s) : ‖v s‖ ^ 2 ≤ 2 * E := by
  have hb := hE s hs
  change (1 / 2 : ℝ) * ‖v s‖ ^ 2 ≤ E at hb
  linarith

private theorem exp_tail_integrable (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ici a) :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_Ioi a)

private theorem kernel_time_ae (d : ℕ) :
    ∀ᵐ p ∂smoothingKernelVolume d, p.1 ∈ Ioo (0 : ℝ) 1 := by
  have hm := (smoothingKernel_contDiff d).continuous.measurable.ennreal_ofReal
  rw [smoothingKernelVolume, ae_withDensity_iff hm]
  filter_upwards with p hp
  have hk : smoothingKernel d p ≠ 0 := by
    intro hz
    exact hp (by rw [hz]; simp)
  exact (smoothingKernel_tsupport_inside d (subset_tsupport _ hk)).1

private def weightedSampleEnergy (v : ℝ → SolenoidalL2 d) (a h : ℝ)
    (r : ℝ × (ℝ × SpatialVector d)) : ℝ :=
  Real.exp (-r.1) * ‖v (max 0 (r.1 + h * (r.1 - a) * r.2.1))‖ ^ 2

private theorem weightedSampleEnergy_stronglyMeasurable
    (v : ℝ → SolenoidalL2 d) (a h : ℝ)
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ))) :
    StronglyMeasurable (weightedSampleEnergy v a h) := by
  have htime : Continuous (fun r : ℝ × (ℝ × SpatialVector d) =>
      r.1 + h * (r.1 - a) * r.2.1) :=
    continuous_fst.add ((continuous_const.mul (continuous_fst.sub continuous_const)).mul
      (continuous_fst.comp continuous_snd))
  have hclamp : Measurable (fun r : ℝ × (ℝ × SpatialVector d) =>
      (⟨max 0 (r.1 + h * (r.1 - a) * r.2.1), le_max_left _ _⟩ : Ici (0 : ℝ))) :=
    ((continuous_const.max htime).subtype_mk
      (fun r : ℝ × (ℝ × SpatialVector d) =>
        le_max_left (0 : ℝ) (r.1 + h * (r.1 - a) * r.2.1))).measurable
  have hvs : StronglyMeasurable (fun s : Ici (0 : ℝ) => v s) :=
    WeakPath.stronglyMeasurable_restrict_of_weak_continuousOn hv
  have hvc : StronglyMeasurable (fun r : ℝ × (ℝ × SpatialVector d) =>
      v (max 0 (r.1 + h * (r.1 - a) * r.2.1))) := by
    simpa only [Function.comp_def] using hvs.comp_measurable hclamp
  have hw : StronglyMeasurable (fun r : ℝ × (ℝ × SpatialVector d) =>
      Real.exp (-r.1)) :=
    (Real.continuous_exp.comp continuous_fst.neg).stronglyMeasurable
  exact hw.mul (hvc.norm.pow 2)

private theorem weightedSampleEnergy_integrable
    (v : ℝ → SolenoidalL2 d) (a h : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Integrable (weightedSampleEnergy v a h)
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) := by
  have hmajorant : Integrable
      (fun r : ℝ × (ℝ × SpatialVector d) => Real.exp (-r.1) * (2 * E))
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) :=
    (exp_tail_integrable a).mul_prod (integrable_const (2 * E))
  refine hmajorant.mono'
    (weightedSampleEnergy_stronglyMeasurable v a h hv).aestronglyMeasurable ?_
  filter_upwards with r
  change ‖Real.exp (-r.1) *
    ‖v (max 0 (r.1 + h * (r.1 - a) * r.2.1))‖ ^ 2‖ ≤ Real.exp (-r.1) * (2 * E)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    (source_norm_sq_le v hE (le_max_left _ _)) (Real.exp_pos _).le

private theorem norm_sq_le_kernel_clamped
    (v : ℝ → SolenoidalL2 d) (a h t : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    ‖variableScaleVelocity v a h t‖ ^ 2 ≤
      ∫ p : ℝ × SpatialVector d,
        ‖v (max 0 (t + h * (t - a) * p.1))‖ ^ 2 ∂smoothingKernelVolume d := by
  calc
    _ ≤ ∫ p : ℝ × SpatialVector d,
        smoothingKernel d p * ‖variableScaleVelocitySample v a h t p‖ ^ 2
          ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) :=
      variableScaleVelocity_norm_sq_le_average v a h t hv hE
    _ = _ := by
      rw [smoothingKernelVolume_integral]
      apply integral_congr_ae
      filter_upwards with p
      simp only [variableScaleVelocitySample, LinearIsometry.norm_map, smul_eq_mul]

private theorem sample_time_integral_le
    (v : ℝ → SolenoidalL2 d) {a h E : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (p : ℝ × SpatialVector d) (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ici a, weightedSampleEnergy v a h (t, p)) ≤
      (∫ t in Ici a, Real.exp (-t) * ‖v t‖ ^ 2) + (2 * E) * h * Real.exp (-a) := by
  have hc : 1 ≤ 1 + h * p.1 :=
    le_add_of_nonneg_right (mul_nonneg hh hp.1.le)
  have hq : AEStronglyMeasurable (fun s => ‖v s‖ ^ 2) (volume.restrict (Ici a)) :=
    (WeakPath.aestronglyMeasurable_restrict_of_weak_continuousOn
      (μ := volume) measurableSet_Ici (hv.mono (Ici_subset_Ici.mpr ha))).norm.pow 2
  have hbound (s : ℝ) (hs : s ∈ Ici a) : 0 ≤ ‖v s‖ ^ 2 ∧ ‖v s‖ ^ 2 ≤ 2 * E :=
    ⟨sq_nonneg _, source_norm_sq_le v hE (ha.trans hs)⟩
  have heq : (∫ t in Ici a, weightedSampleEnergy v a h (t, p)) =
      ∫ t in Ici a, Real.exp (-t) * ‖v (affineTimeChange a (1 + h * p.1) t)‖ ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    have hs : 0 ≤ t + h * (t - a) * p.1 :=
      add_nonneg (ha.trans ht) (mul_nonneg (mul_nonneg hh (sub_nonneg.mpr ht)) hp.1.le)
    have htime : t + h * (t - a) * p.1 = affineTimeChange a (1 + h * p.1) t := by
      unfold affineTimeChange
      ring
    change Real.exp (-t) * ‖v (max 0 (t + h * (t - a) * p.1))‖ ^ 2 =
      Real.exp (-t) * ‖v (affineTimeChange a (1 + h * p.1) t)‖ ^ 2
    rw [max_eq_right hs, htime]
  have hcoef : (1 + h * p.1) - 1 ≤ h := by
    have hm := mul_le_mul_of_nonneg_left hp.2.le hh
    linarith
  have hB : 0 ≤ 2 * E := (sq_nonneg ‖v 0‖).trans (source_norm_sq_le v hE le_rfl)
  calc
    _ = _ := heq
    _ ≤ (∫ t in Ici a, Real.exp (-t) * ‖v t‖ ^ 2) +
        (2 * E) * ((1 + h * p.1) - 1) * Real.exp (-a) :=
      BoundedEnergyTimeAverage.integral_le_error (fun s => ‖v s‖ ^ 2)
        a (1 + h * p.1) (2 * E) hc hq hbound
    _ ≤ _ := by
      have herror : (2 * E) * ((1 + h * p.1) - 1) * Real.exp (-a) ≤
          (2 * E) * h * Real.exp (-a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hB) (Real.exp_pos (-a)).le
      linarith

/-- The actual averaged velocity has a genuinely integrable weighted
squared norm on every nonnegative source tail, for any real scale. -/
theorem variableScaleVelocity_weighted_tail_integrable
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) (h : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    IntegrableOn (fun t => Real.exp (-t) * ‖variableScaleVelocity v a h t‖ ^ 2)
      (Ici a) := by
  have hi := weightedNormSq_integrable_of_bound
    (fun t => (variableScaleVelocity v a h t : VelocityL2 d))
    (solenoidal_weak_continuousOn_inclusion
      (variableScaleVelocity_weak_continuous v a h hv hE).continuousOn)
    (fun t _ => kineticEnergy_variableScaleVelocity_le v a h t hv hE)
  exact hi.mono_set (Ici_subset_Ici.mpr ha)

/-- Jensen, genuine Fubini, and the bounded affine-time estimate give the
source tail energy bound for the same actual Bochner average. -/
theorem variableScaleVelocity_weighted_tail_le
    (v : ℝ → SolenoidalL2 d) {a h E : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    (∫ t in Ici a, Real.exp (-t) * ‖variableScaleVelocity v a h t‖ ^ 2) ≤
      (∫ t in Ici a, Real.exp (-t) * ‖v t‖ ^ 2) + (2 * E) * h * Real.exp (-a) := by
  have hi := weightedSampleEnergy_integrable v a h hv hE
  have havg := variableScaleVelocity_weighted_tail_integrable v ha h hv hE
  calc
    _ ≤ ∫ t in Ici a, ∫ p, weightedSampleEnergy v a h (t, p)
        ∂smoothingKernelVolume d := by
      apply integral_mono_ae havg hi.integral_prod_left
      filter_upwards with t
      change Real.exp (-t) * ‖variableScaleVelocity v a h t‖ ^ 2 ≤
        ∫ p : ℝ × SpatialVector d, Real.exp (-t) *
          ‖v (max 0 (t + h * (t - a) * p.1))‖ ^ 2 ∂smoothingKernelVolume d
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_sq_le_kernel_clamped v a h t hv hE) (Real.exp_pos _).le
    _ = ∫ p, (∫ t in Ici a, weightedSampleEnergy v a h (t, p))
        ∂smoothingKernelVolume d :=
      (integral_prod (weightedSampleEnergy v a h) hi).symm.trans
        (integral_prod_symm (weightedSampleEnergy v a h) hi)
    _ ≤ ∫ _p : ℝ × SpatialVector d,
        ((∫ t in Ici a, Real.exp (-t) * ‖v t‖ ^ 2) + (2 * E) * h * Real.exp (-a))
          ∂smoothingKernelVolume d := by
      apply integral_mono_ae hi.integral_prod_right (integrable_const _)
      filter_upwards [kernel_time_ae d] with p hp
      exact sample_time_integral_le v ha hh hv hE p hp
    _ = _ := by simp

private theorem integral_split_tail (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hf : IntegrableOn f (Ici (0 : ℝ))) :
    (∫ t in Ici (0 : ℝ), f t) =
      (∫ t in Ico (0 : ℝ) a, f t) + ∫ t in Ici a, f t := by
  have hdis : Disjoint (Ico (0 : ℝ) a) (Ici a) := by
    apply Set.disjoint_left.mpr
    intro t ht hta
    exact (not_lt_of_ge hta) ht.2
  rw [← Ico_union_Ici_eq_Ici ha]
  exact setIntegral_union hdis measurableSet_Ici
    (hf.mono_set Ico_subset_Ici_self) (hf.mono_set (Ici_subset_Ici.mpr ha))

/-- Splicing the original prefix to the actual variable-scale average
preserves the full source weighted squared norm up to `2 E h exp(-a)`.
The joining value is the exact activation trace, including the endpoint. -/
theorem variableScaleVelocity_splice_weightedNormSq_le
    (v : ℝ → SolenoidalL2 d) {a h E : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    weightedNormSq (fun t =>
      (((if t ≤ a then v t else variableScaleVelocity v a h t) : SolenoidalL2 d) :
        VelocityL2 d)) ≤
      weightedNormSq (fun t => (v t : VelocityL2 d)) + (2 * E) * h * Real.exp (-a) := by
  let w : ℝ → SolenoidalL2 d := fun t => if t ≤ a then v t else variableScaleVelocity v a h t
  have hwc := variableScaleVelocity_splice_weak_continuousOn v ha h hv hE
  have hwE (t : ℝ) (ht : 0 ≤ t) : kineticEnergy (w t : VelocityL2 d) ≤ E := by
    dsimp [w]
    split_ifs with hta
    · exact hE t ht
    · exact kineticEnergy_variableScaleVelocity_le v a h t hv hE
  have hwi := weightedNormSq_integrable_of_bound (fun t => (w t : VelocityL2 d))
    (solenoidal_weak_continuousOn_inclusion hwc) hwE
  have hvi := weightedNormSq_integrable_of_bound (fun t => (v t : VelocityL2 d))
    (solenoidal_weak_continuousOn_inclusion hv) hE
  have hprefix :
      (∫ t in Ico (0 : ℝ) a, timeWeight t * ‖(w t : VelocityL2 d)‖ ^ 2) =
        ∫ t in Ico (0 : ℝ) a, timeWeight t * ‖(v t : VelocityL2 d)‖ ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro t ht
    simp only [w, if_pos ht.2.le]
  have htail :
      (∫ t in Ici a, timeWeight t * ‖(w t : VelocityL2 d)‖ ^ 2) =
        ∫ t in Ici a, Real.exp (-t) * ‖variableScaleVelocity v a h t‖ ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    have hw : w t = variableScaleVelocity v a h t := by
      dsimp [w]
      by_cases hta : t ≤ a
      · have heq : t = a := le_antisymm hta ht
        subst t
        rw [if_pos le_rfl, variableScaleVelocity_at_activation v ha h]
      · rw [if_neg hta]
    change timeWeight t * ‖(w t : VelocityL2 d)‖ ^ 2 =
      Real.exp (-t) * ‖variableScaleVelocity v a h t‖ ^ 2
    rw [hw]
    rfl
  change weightedNormSq (fun t => (w t : VelocityL2 d)) ≤ _
  unfold weightedNormSq
  rw [integral_split_tail _ ha hwi, integral_split_tail _ ha hvi, hprefix, htail]
  have hb := variableScaleVelocity_weighted_tail_le v ha hh hv hE
  change _ ≤ (∫ t in Ico (0 : ℝ) a, timeWeight t * ‖(v t : VelocityL2 d)‖ ^ 2) +
    (∫ t in Ici a, Real.exp (-t) * ‖v t‖ ^ 2) + (2 * E) * h * Real.exp (-a)
  linarith

end AdmissibleEuler

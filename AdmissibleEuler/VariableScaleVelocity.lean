module

public import AdmissibleEuler.SmoothingKernel
public import AdmissibleEuler.TorusL2Translation
public import AdmissibleEuler.SolenoidalTopology
public import AdmissibleEuler.WeakPath
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The actual Bochner velocity average in variable-scale smoothing

For source Lemma 3 we average the actual solenoidal `L²` classes
`T_{q(h(t-a)z)} v(t + h(t-a)τ)` against the fixed normalized kernel.
Weak continuity on nonnegative time gives strong measurability on that
time subtype; the every-time energy ceiling gives an integrable bound.
No norm continuity of the time path or joint pointwise representative is
assumed.

The globally defined integrand uses `v(max 0 s)` at source time `s`.
This explicitly specified extension makes measurability and the bound
valid for all parameters. When `a ≥ 0`, `h ≥ 0`, and `t ≥ a`, every
nonzero kernel value samples a nonnegative source time. The clamped and
original weighted integrands therefore agree everywhere. The source
iterated integral over `(0,1) × ball 0 1` is proved with actual Bochner
integrability before Fubini is applied.

This module constructs only the velocity average, its energy bound,
pairing identity and activation value. Parameter continuity, smoothing of
the singular moments, and the transformed weak equation remain separate.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped Topology

variable {d : ℕ}

/-- One actual solenoidal velocity sample, with an explicit nonnegative
time extension outside the support-relevant source region. -/
def variableScaleVelocitySample (v : ℝ → SolenoidalL2 d) (a h t : ℝ)
    (p : ℝ × SpatialVector d) : SolenoidalL2 d :=
  torusSolenoidalTranslation (torusProjection d ((h * (t - a)) • p.2))
    (v (max 0 (t + h * (t - a) * p.1)))

/-- The kernel-weighted Hilbert-space integrand. -/
def variableScaleVelocityIntegrand (v : ℝ → SolenoidalL2 d) (a h t : ℝ)
    (p : ℝ × SpatialVector d) : SolenoidalL2 d :=
  smoothingKernel d p • variableScaleVelocitySample v a h t p

/-- The actual Bochner average, valued in the complete source solenoidal
space. Its genuine integrability is established below from source data. -/
def variableScaleVelocity (v : ℝ → SolenoidalL2 d) (a h t : ℝ) : SolenoidalL2 d :=
  ∫ p, variableScaleVelocityIntegrand v a h t p
    ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d)))

private theorem variableScaleVelocitySample_norm_le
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

private theorem variableScaleVelocityIntegrand_norm_le
    (v : ℝ → SolenoidalL2 d) (a h t : ℝ) {E : ℝ}
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (p : ℝ × SpatialVector d) :
    ‖variableScaleVelocityIntegrand v a h t p‖ ≤
      smoothingKernel d p * Real.sqrt (2 * E) := by
  rw [variableScaleVelocityIntegrand, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (smoothingKernel_nonneg d p)]
  exact mul_le_mul_of_nonneg_left
    (variableScaleVelocitySample_norm_le v a h t hE p) (smoothingKernel_nonneg d p)

/-- Weak continuity on the source half-line supplies actual joint strong
measurability of the translated Hilbert-space samples. -/
theorem variableScaleVelocitySample_stronglyMeasurable
    (v : ℝ → SolenoidalL2 d) (a h t : ℝ)
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ))) :
    StronglyMeasurable (variableScaleVelocitySample v a h t) := by
  have htime : Continuous (fun p : ℝ × SpatialVector d => t + h * (t - a) * p.1) :=
    continuous_const.add (continuous_const.mul continuous_fst)
  have hclamp : Measurable (fun p : ℝ × SpatialVector d =>
      (⟨max 0 (t + h * (t - a) * p.1), le_max_left _ _⟩ : Ici (0 : ℝ))) :=
    ((continuous_const.max htime).subtype_mk
      (fun p : ℝ × SpatialVector d => le_max_left (0 : ℝ) (t + h * (t - a) * p.1))).measurable
  have hvs : StronglyMeasurable (fun s : Ici (0 : ℝ) => v s) :=
    WeakPath.stronglyMeasurable_restrict_of_weak_continuousOn hv
  have hvc : StronglyMeasurable (fun p : ℝ × SpatialVector d =>
      v (max 0 (t + h * (t - a) * p.1))) := by
    simpa only [Function.comp_def] using hvs.comp_measurable hclamp
  have hscaled : Continuous (fun p : ℝ × SpatialVector d => (h * (t - a)) • p.2) :=
    (continuous_snd : Continuous (fun p : ℝ × SpatialVector d => p.2)).const_smul (h * (t - a))
  have hshift : Continuous (fun p : ℝ × SpatialVector d =>
      torusProjection d ((h * (t - a)) • p.2)) :=
    (torusProjection_isOpenQuotientMap d).continuous.comp hscaled
  have hm := torusSolenoidalTranslation_joint_continuous.comp_stronglyMeasurable
    (hshift.stronglyMeasurable.prodMk hvc)
  simpa only [variableScaleVelocitySample] using hm

/-- The source weak continuity and every-time energy bound imply genuine
Bochner integrability of the same kernel-weighted solenoidal samples. -/
theorem variableScaleVelocityIntegrand_integrable
    (v : ℝ → SolenoidalL2 d) (a h t : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Integrable (variableScaleVelocityIntegrand v a h t)
      ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := by
  have hm : StronglyMeasurable (variableScaleVelocityIntegrand v a h t) :=
    (smoothingKernel_contDiff d).continuous.stronglyMeasurable.smul
      (variableScaleVelocitySample_stronglyMeasurable v a h t hv)
  refine ((smoothingKernel_integrable d).mul_const (Real.sqrt (2 * E))).mono'
    hm.aestronglyMeasurable ?_
  exact Eventually.of_forall (variableScaleVelocityIntegrand_norm_le v a h t hE)

/-- Normalization of the nonnegative kernel preserves the source norm ceiling. -/
theorem variableScaleVelocity_norm_le
    (v : ℝ → SolenoidalL2 d) (a h t : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    ‖variableScaleVelocity v a h t‖ ≤ Real.sqrt (2 * E) := by
  have hi := variableScaleVelocityIntegrand_integrable v a h t hv hE
  unfold variableScaleVelocity
  calc
    _ ≤ ∫ p, ‖variableScaleVelocityIntegrand v a h t p‖
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ p, smoothingKernel d p * Real.sqrt (2 * E)
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) :=
      integral_mono_ae hi.norm
        ((smoothingKernel_integrable d).mul_const (Real.sqrt (2 * E)))
        (Eventually.of_forall (variableScaleVelocityIntegrand_norm_le v a h t hE))
    _ = _ := by rw [integral_mul_const, smoothingKernel_integral, one_mul]

/-- The averaged velocity has the original energy ceiling in the actual
Euclidean-valued ambient `L²` space, at every parameter value. -/
theorem kineticEnergy_variableScaleVelocity_le
    (v : ℝ → SolenoidalL2 d) (a h t : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    kineticEnergy (variableScaleVelocity v a h t : VelocityL2 d) ≤ E := by
  have hE0 : 0 ≤ E := (kineticEnergy_nonneg (v 0 : VelocityL2 d)).trans (hE 0 le_rfl)
  have hs := (sq_le_sq₀ (norm_nonneg (variableScaleVelocity v a h t))
    (Real.sqrt_nonneg (2 * E))).mpr (variableScaleVelocity_norm_le v a h t hv hE)
  rw [Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hE0)] at hs
  change (1 / 2 : ℝ) * ‖variableScaleVelocity v a h t‖ ^ 2 ≤ E
  linarith

/-- Every fixed ambient Hilbert pairing commutes with the actual Bochner
average, retaining the same kernel, path, shift and source time. -/
theorem variableScaleVelocity_inner
    (v : ℝ → SolenoidalL2 d) (a h t : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (g : VelocityL2 d) :
    inner ℝ g (variableScaleVelocity v a h t : VelocityL2 d) =
      ∫ p, smoothingKernel d p * inner ℝ g
        (torusVelocityTranslation (torusProjection d ((h * (t - a)) • p.2))
          (v (max 0 (t + h * (t - a) * p.1)) : VelocityL2 d))
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := by
  let L : SolenoidalL2 d →L[ℝ] ℝ :=
    (innerSL ℝ g).comp (solenoidalSubspace d).subtypeL
  have hi := variableScaleVelocityIntegrand_integrable v a h t hv hE
  calc
    _ = L (∫ p, variableScaleVelocityIntegrand v a h t p
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d)))) := rfl
    _ = ∫ p, L (variableScaleVelocityIntegrand v a h t p)
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) :=
      (L.integral_comp_comm hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      change L (smoothingKernel d p • variableScaleVelocitySample v a h t p) = _
      rw [map_smul]
      change smoothingKernel d p *
        inner ℝ g (variableScaleVelocitySample v a h t p : VelocityL2 d) = _
      simp only [variableScaleVelocitySample, coe_torusSolenoidalTranslation]

/-- On the source parameter region the weighted integrands agree at every
kernel point: the clamp is inactive on the support, and both sides vanish
off the support. -/
theorem variableScaleVelocityIntegrand_eq_source
    (v : ℝ → SolenoidalL2 d) {a h t : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : a ≤ t)
    (p : ℝ × SpatialVector d) :
    variableScaleVelocityIntegrand v a h t p =
      smoothingKernel d p •
        torusSolenoidalTranslation (torusProjection d ((h * (t - a)) • p.2))
          (v (t + h * (t - a) * p.1)) := by
  by_cases hk : smoothingKernel d p = 0
  · simp only [variableScaleVelocityIntegrand, hk, zero_smul]
  · have hτ : 0 < p.1 :=
      (smoothingKernel_tsupport_inside d (subset_tsupport _ hk)).1.1
    have hs : 0 ≤ t + h * (t - a) * p.1 :=
      add_nonneg (ha.trans ht) (mul_nonneg (mul_nonneg hh (sub_nonneg.mpr ht)) hτ.le)
    simp only [variableScaleVelocityIntegrand, variableScaleVelocitySample, max_eq_right hs]

/-- The unclamped source formula is itself genuinely Bochner integrable. -/
theorem variableScaleVelocity_source_integrable
    (v : ℝ → SolenoidalL2 d) {a h t E : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : a ≤ t)
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Integrable (fun p : ℝ × SpatialVector d => smoothingKernel d p •
      torusSolenoidalTranslation (torusProjection d ((h * (t - a)) • p.2))
        (v (t + h * (t - a) * p.1)))
      ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := by
  apply (variableScaleVelocityIntegrand_integrable v a h t hv hE).congr
  exact Eventually.of_forall (variableScaleVelocityIntegrand_eq_source v ha hh ht)

/-- The constructed element equals the manuscript's actual iterated average
over its original time and spatial kernel domain. Integrability is established
before both the support restriction and Fubini identity are used. -/
theorem variableScaleVelocity_eq_source_integral
    (v : ℝ → SolenoidalL2 d) {a h t E : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : a ≤ t)
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    variableScaleVelocity v a h t =
      ∫ τ in Ioo (0 : ℝ) 1, ∫ z in Metric.ball (0 : SpatialVector d) 1,
        smoothingKernel d (τ, z) •
          torusSolenoidalTranslation (torusProjection d ((h * (t - a)) • z))
            (v (t + h * (t - a) * τ)) := by
  let s : Set ℝ := Ioo 0 1
  let b : Set (SpatialVector d) := Metric.ball 0 1
  let f : ℝ × SpatialVector d → SolenoidalL2 d := fun p => smoothingKernel d p •
    torusSolenoidalTranslation (torusProjection d ((h * (t - a)) • p.2))
      (v (t + h * (t - a) * p.1))
  have hi : Integrable f ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) :=
    variableScaleVelocity_source_integrable v ha hh ht hv hE
  have hir : Integrable f (((volume : Measure ℝ).restrict s).prod
      ((volume : Measure (SpatialVector d)).restrict b)) := by
    rw [Measure.prod_restrict]
    exact hi.integrableOn
  have hzero (p : ℝ × SpatialVector d) (hp : p ∉ s ×ˢ b) : f p = 0 := by
    have hk : smoothingKernel d p = 0 := by
      by_contra hne
      exact hp (smoothingKernel_tsupport_inside d (subset_tsupport _ hne))
    simp only [f, hk, zero_smul]
  calc
    _ = ∫ p, f p ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := by
      apply integral_congr_ae
      exact Eventually.of_forall (variableScaleVelocityIntegrand_eq_source v ha hh ht)
    _ = ∫ p in s ×ˢ b, f p
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ p, f p ∂(((volume : Measure ℝ).restrict s).prod
        ((volume : Measure (SpatialVector d)).restrict b)) := by rw [Measure.prod_restrict]
    _ = _ := integral_prod f hir

/-- At the activation time the radius is zero and the normalized average
is exactly the original source trace, as an actual solenoidal `L²` element. -/
theorem variableScaleVelocity_at_activation
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) (h : ℝ) :
    variableScaleVelocity v a h a = v a := by
  have hs (p : ℝ × SpatialVector d) : variableScaleVelocitySample v a h a p = v a := by
    apply Subtype.ext
    simp only [variableScaleVelocitySample, coe_torusSolenoidalTranslation,
      sub_self, mul_zero, zero_mul, zero_smul, map_zero, add_zero, max_eq_right ha,
      torusVelocityTranslation_zero]
  unfold variableScaleVelocity
  simp_rw [variableScaleVelocityIntegrand, hs]
  rw [integral_smul_const, smoothingKernel_integral, one_smul]

end AdmissibleEuler

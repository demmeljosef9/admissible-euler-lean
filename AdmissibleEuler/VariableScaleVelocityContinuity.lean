module

public import AdmissibleEuler.VariableScaleVelocity
public import AdmissibleEuler.DenseWeakContinuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak continuity of the actual variable-scale velocity average

The source path is only weakly continuous on nonnegative time. Moving a
spatial translation onto a fixed Hilbert test gives a strongly continuous
test vector. The source energy ceiling then controls the error caused by
that moving test. Scalar dominated convergence against the same normalized
kernel proves weak continuity of the actual Bochner average.

The explicit clamped extension in `VariableScaleVelocity` permits arbitrary
continuous real parameter families. On the source region `a ≥ 0`, `h ≥ 0`,
`t ≥ a`, that extension already agrees with the original formula. The
specializations here preserve the actual trace at activation, prove weak
continuity of the prefix splice, and give weak convergence to `v(t)` as
`h → 0`. No strong continuity of the source time path is assumed. These
results do not yet assert pointwise space-time continuity or weighted strong
convergence of the smoothed fields.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped Topology

variable {d : ℕ}

private theorem inner_continuous_of_weak_and_strong
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace X] {u b : X → H} {C : ℝ}
    (hu : Continuous (fun x => toWeakSpace ℝ H (u x)))
    (hb : Continuous b) (hbound : ∀ x, ‖u x‖ ≤ C) :
    Continuous (fun x => inner ℝ (u x) (b x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun r => inner ℝ (u r) (b r)) (𝓝 x) (𝓝 (inner ℝ (u x) (b x)))
  have hfixed : Tendsto (fun r => inner ℝ (u r) (b x)) (𝓝 x)
      (𝓝 (inner ℝ (u x) (b x))) := by
    have heval : Continuous (fun z : WeakSpace ℝ H =>
        (innerSL ℝ (b x)) ((toWeakSpace ℝ H).symm z)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (b x))
    have hc := heval.comp hu
    have ht := hc.tendsto x
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply,
      innerSL_apply_apply, real_inner_comm] using ht
  have hsmall : Tendsto (fun r => inner ℝ (u r) (b r - b x)) (𝓝 x) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun r => C * ‖b r - b x‖)
    · exact Eventually.of_forall fun r =>
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hbound r) (norm_nonneg _))
    · simpa only [sub_self, norm_zero, mul_zero] using
        (((hb.tendsto x).sub_const (b x)).norm.const_mul C)
  have heq : (fun r => inner ℝ (u r) (b x) + inner ℝ (u r) (b r - b x)) =
      (fun r => inner ℝ (u r) (b r)) := by
    funext r
    rw [inner_sub_right]
    ring
  have hsum := hfixed.add hsmall
  simpa only [heq, add_zero] using hsum

private theorem weak_continuous_clamp
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace X] (v : ℝ → H) {s : X → ℝ}
    (hv : ContinuousOn (fun r => toWeakSpace ℝ H (v r)) (Ici (0 : ℝ)))
    (hs : Continuous s) :
    Continuous (fun x => toWeakSpace ℝ H (v (max 0 (s x)))) := by
  have hc : Continuous (fun x => (⟨max 0 (s x), le_max_left _ _⟩ : Ici (0 : ℝ))) :=
    (continuous_const.max hs).subtype_mk (fun x => le_max_left (0 : ℝ) (s x))
  exact (continuousOn_iff_continuous_restrict.mp hv).comp hc

private theorem sourceVelocity_norm_le
    (v : ℝ → SolenoidalL2 d) {E s : ℝ}
    (hE : ∀ r : ℝ, 0 ≤ r → kineticEnergy (v r : VelocityL2 d) ≤ E)
    (hs : 0 ≤ s) : ‖(v s : VelocityL2 d)‖ ≤ Real.sqrt (2 * E) := by
  apply Real.le_sqrt_of_sq_le
  have hb := hE s hs
  change (1 / 2 : ℝ) * ‖(v s : VelocityL2 d)‖ ^ 2 ≤ E at hb
  linarith

private theorem variableScaleVelocitySample_inner_continuous_param
    {X : Type*} [TopologicalSpace X] (v : ℝ → SolenoidalL2 d)
    {a h t : X → ℝ} (ha : Continuous a) (hh : Continuous h) (ht : Continuous t)
    {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (p : ℝ × SpatialVector d) (g : VelocityL2 d) :
    Continuous (fun x => inner ℝ g
      (variableScaleVelocitySample v (a x) (h x) (t x) p : VelocityL2 d)) := by
  have htime : Continuous (fun x => t x + h x * (t x - a x) * p.1) :=
    ht.add ((hh.mul (ht.sub ha)).mul continuous_const)
  have hsource : Continuous (fun x => toWeakSpace ℝ (VelocityL2 d)
      (v (max 0 (t x + h x * (t x - a x) * p.1)) : VelocityL2 d)) :=
    weak_continuous_clamp (fun s => (v s : VelocityL2 d))
      (solenoidal_weak_continuousOn_inclusion hv) htime
  have hshift : Continuous (fun x =>
      -(torusProjection d ((h x * (t x - a x)) • p.2))) :=
    ((torusProjection_isOpenQuotientMap d).continuous.comp
      ((hh.mul (ht.sub ha)).smul continuous_const)).neg
  have htest : Continuous (fun x =>
      torusVelocityTranslation (-(torusProjection d ((h x * (t x - a x)) • p.2))) g) :=
    torusVelocityTranslation_joint_continuous.comp (hshift.prodMk continuous_const)
  have hpair := inner_continuous_of_weak_and_strong hsource htest
    (fun x => sourceVelocity_norm_le v hE
      (le_max_left (0 : ℝ) (t x + h x * (t x - a x) * p.1)))
  have heq : (fun x => inner ℝ g
      (variableScaleVelocitySample v (a x) (h x) (t x) p : VelocityL2 d)) =
      (fun x => inner ℝ
        (v (max 0 (t x + h x * (t x - a x) * p.1)) : VelocityL2 d)
        (torusVelocityTranslation (-(torusProjection d ((h x * (t x - a x)) • p.2))) g)) := by
    funext x
    simp only [variableScaleVelocitySample, coe_torusSolenoidalTranslation]
    rw [← real_inner_comm g, torusVelocityTranslation_inner]
  rw [heq]
  exact hpair

/-- Every fixed ambient Hilbert pairing of the actual average is continuous
under continuous real parameter families. The domination is supplied by the
original energy ceiling and the same normalized nonnegative kernel. -/
theorem variableScaleVelocity_inner_continuous_param
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (v : ℝ → SolenoidalL2 d) {a h t : X → ℝ}
    (ha : Continuous a) (hh : Continuous h) (ht : Continuous t) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (g : VelocityL2 d) :
    Continuous (fun x => inner ℝ g
      (variableScaleVelocity v (a x) (h x) (t x) : VelocityL2 d)) := by
  let μ : Measure (ℝ × SpatialVector d) :=
    (volume : Measure ℝ).prod (volume : Measure (SpatialVector d))
  let F : X → (ℝ × SpatialVector d) → ℝ := fun x p =>
    smoothingKernel d p * inner ℝ g
      (variableScaleVelocitySample v (a x) (h x) (t x) p : VelocityL2 d)
  have hmeas (x : X) : AEStronglyMeasurable (F x) μ := by
    let L : SolenoidalL2 d →L[ℝ] ℝ :=
      (innerSL ℝ g).comp (solenoidalSubspace d).subtypeL
    have hm := (L.integrable_comp
      (variableScaleVelocityIntegrand_integrable v (a x) (h x) (t x) hv hE)).aestronglyMeasurable
    have heq : (fun p => L (variableScaleVelocityIntegrand v (a x) (h x) (t x) p)) =
        F x := by
      funext p
      change L (smoothingKernel d p • variableScaleVelocitySample v (a x) (h x) (t x) p) = _
      rw [map_smul]
      rfl
    rw [heq] at hm
    exact hm
  have hbound (x : X) : ∀ᵐ p ∂μ,
      ‖F x p‖ ≤ smoothingKernel d p * (‖g‖ * Real.sqrt (2 * E)) := by
    apply Eventually.of_forall
    intro p
    have hn : ‖(variableScaleVelocitySample v (a x) (h x) (t x) p : VelocityL2 d)‖ ≤
        Real.sqrt (2 * E) := by
      simp only [variableScaleVelocitySample, coe_torusSolenoidalTranslation,
        torusVelocityTranslation_norm]
      exact sourceVelocity_norm_le v hE (le_max_left _ _)
    change ‖smoothingKernel d p * inner ℝ g
      (variableScaleVelocitySample v (a x) (h x) (t x) p : VelocityL2 d)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (smoothingKernel_nonneg d p)]
    exact mul_le_mul_of_nonneg_left
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg g)))
      (smoothingKernel_nonneg d p)
  have hcont : ∀ᵐ p ∂μ, Continuous (fun x => F x p) := by
    apply Eventually.of_forall
    intro p
    exact continuous_const.mul
      (variableScaleVelocitySample_inner_continuous_param v ha hh ht hv hE p g)
  have hi : Continuous (fun x => ∫ p, F x p ∂μ) :=
    continuous_of_dominated hmeas hbound
      ((smoothingKernel_integrable d).mul_const (‖g‖ * Real.sqrt (2 * E))) hcont
  have heq : (fun x => inner ℝ g
      (variableScaleVelocity v (a x) (h x) (t x) : VelocityL2 d)) =
      (fun x => ∫ p, F x p ∂μ) := by
    funext x
    simpa only [F, μ, variableScaleVelocitySample, coe_torusSolenoidalTranslation] using
      variableScaleVelocity_inner v (a x) (h x) (t x) hv hE g
  rw [heq]
  exact hi

/-- The actual solenoidal average is jointly weakly continuous under
continuous real parameters. First countability concerns only the parameter
domain used by dominated convergence, not the weak Hilbert topology. -/
theorem variableScaleVelocity_weak_continuous_param
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (v : ℝ → SolenoidalL2 d) {a h t : X → ℝ}
    (ha : Continuous a) (hh : Continuous h) (ht : Continuous t) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Continuous (fun x => toWeakSpace ℝ (SolenoidalL2 d)
      (variableScaleVelocity v (a x) (h x) (t x))) := by
  apply WeakPath.weak_continuous_of_pairings
  intro g
  change Continuous (fun x => inner ℝ
    (variableScaleVelocity v (a x) (h x) (t x) : VelocityL2 d) (g : VelocityL2 d))
  simpa only [real_inner_comm] using
    variableScaleVelocity_inner_continuous_param v ha hh ht hv hE (g : VelocityL2 d)

/-- For fixed activation and scale, the clamped average is weakly continuous
in time, including the activation point. -/
theorem variableScaleVelocity_weak_continuous
    (v : ℝ → SolenoidalL2 d) (a h : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (variableScaleVelocity v a h t)) :=
  variableScaleVelocity_weak_continuous_param v continuous_const continuous_const
    continuous_id hv hE

/-- The weak activation trace is the same original Hilbert-space value,
with no exceptional time or additional strong trace hypothesis. -/
theorem variableScaleVelocity_tendsto_activation
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) (h : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Tendsto (fun t => toWeakSpace ℝ (SolenoidalL2 d) (variableScaleVelocity v a h t))
      (𝓝 a) (𝓝 (toWeakSpace ℝ (SolenoidalL2 d) (v a))) := by
  have ht := (variableScaleVelocity_weak_continuous v a h hv hE).tendsto a
  simpa only [variableScaleVelocity_at_activation v ha h] using ht

/-- At zero scale the normalized average is exactly the original velocity
at every nonnegative time. -/
theorem variableScaleVelocity_zero_scale
    (v : ℝ → SolenoidalL2 d) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    variableScaleVelocity v a 0 t = v t := by
  have hs (p : ℝ × SpatialVector d) : variableScaleVelocitySample v a 0 t p = v t := by
    apply Subtype.ext
    simp only [variableScaleVelocitySample, coe_torusSolenoidalTranslation,
      zero_mul, zero_smul, map_zero, add_zero, max_eq_right ht, torusVelocityTranslation_zero]
  unfold variableScaleVelocity
  simp_rw [variableScaleVelocityIntegrand, hs]
  rw [integral_smul_const, smoothingKernel_integral, one_smul]

/-- Shrinking the scale gives weak convergence to the same original path
at each nonnegative time. In the source region `t ≥ a ≥ 0`, the nonnegative
scales are exactly the unclamped manuscript averages. -/
theorem variableScaleVelocity_tendsto_zero_scale
    (v : ℝ → SolenoidalL2 d) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Tendsto (fun h => toWeakSpace ℝ (SolenoidalL2 d) (variableScaleVelocity v a h t))
      (𝓝 0) (𝓝 (toWeakSpace ℝ (SolenoidalL2 d) (v t))) := by
  have hc : Continuous (fun h => toWeakSpace ℝ (SolenoidalL2 d)
      (variableScaleVelocity v a h t)) :=
    variableScaleVelocity_weak_continuous_param v continuous_const continuous_id
      continuous_const hv hE
  have hl := hc.tendsto (0 : ℝ)
  simpa only [variableScaleVelocity_zero_scale v a ht] using hl

/-- Keeping the original path through the activation time and using the
actual average afterwards gives a weakly continuous path on the entire
source half-line, with the original value at the joining instant. -/
theorem variableScaleVelocity_splice_weak_continuousOn
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) (h : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    ContinuousOn (fun t => toWeakSpace ℝ (SolenoidalL2 d)
      (if t ≤ a then v t else variableScaleVelocity v a h t)) (Ici (0 : ℝ)) := by
  have hclamp : Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v (max 0 t))) :=
    weak_continuous_clamp v hv continuous_id
  have hif : Continuous (fun t => if t ≤ a then
      toWeakSpace ℝ (SolenoidalL2 d) (v (max 0 t)) else
      toWeakSpace ℝ (SolenoidalL2 d) (variableScaleVelocity v a h t)) := by
    apply hclamp.if_le (variableScaleVelocity_weak_continuous v a h hv hE)
      continuous_id continuous_const
    intro t ht
    change t = a at ht
    subst t
    rw [max_eq_right ha, variableScaleVelocity_at_activation v ha h]
  apply hif.continuousOn.congr
  intro t ht
  by_cases hta : t ≤ a <;> simp only [hta, ite_true, ite_false, max_eq_right ht]

end AdmissibleEuler

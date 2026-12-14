module

public import AdmissibleEuler.VariableScaleVelocityContinuity
public import AdmissibleEuler.WeightedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Weighted cross-pairing convergence of the actual smoothing splice

The original path is retained through the activation time. The actual
Bochner average is used afterwards, with its proved weak activation trace.
The resulting path has the same energy bound and belongs to the actual
weighted L² space. Its weighted pairing with the original path is continuous
in the scale and tends to the original squared weighted norm at zero.

Only weak source continuity and the every-time energy ceiling are used.
The exponential majorant is integrable on the whole half-line, so this
argument uses neither pointwise spatial representatives nor a finite-time
truncation. Strong weighted convergence still requires the separate upper
bound for the smoothed squared norm.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped Topology

variable {d : ℕ}

/-- The actual smoothing path with the original prefix, including the
activation time itself. -/
def variableScaleVelocitySplice (v : ℝ → SolenoidalL2 d) (a h t : ℝ) :
    SolenoidalL2 d :=
  if t ≤ a then v t else variableScaleVelocity v a h t

/-- Zero scale gives the original path at every nonnegative time. -/
theorem variableScaleVelocitySplice_zero_scale
    (v : ℝ → SolenoidalL2 d) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    variableScaleVelocitySplice v a 0 t = v t := by
  unfold variableScaleVelocitySplice
  split_ifs
  · rfl
  · exact variableScaleVelocity_zero_scale v a ht

/-- The previously proved activation trace gives weak continuity of the
same named splice, with no strong-continuity hypothesis. -/
theorem variableScaleVelocitySplice_weak_continuousOn
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) (h : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    ContinuousOn (fun t => toWeakSpace ℝ (SolenoidalL2 d)
      (variableScaleVelocitySplice v a h t)) (Ici (0 : ℝ)) :=
  variableScaleVelocity_splice_weak_continuousOn v ha h hv hE

/-- The original every-time energy ceiling is preserved by the splice. -/
theorem kineticEnergy_variableScaleVelocitySplice_le
    (v : ℝ → SolenoidalL2 d) (a h : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    ∀ t : ℝ, 0 ≤ t → kineticEnergy (variableScaleVelocitySplice v a h t : VelocityL2 d) ≤ E := by
  intro t ht
  unfold variableScaleVelocitySplice
  split_ifs
  · exact hE t ht
  · exact kineticEnergy_variableScaleVelocity_le v a h t hv hE

/-- Both parts of the actual splice belong to the same source weighted
velocity space; the joining time is retained in the path itself. -/
theorem variableScaleVelocitySplice_memLp
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) (h : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    MemLp (fun t => (variableScaleVelocitySplice v a h t : VelocityL2 d))
      2 weightedTimeVolume :=
  memLp_weightedTimeVolume_of_bound _
    (solenoidal_weak_continuousOn_inclusion
      (variableScaleVelocitySplice_weak_continuousOn v ha h hv hE))
    (kineticEnergy_variableScaleVelocitySplice_le v a h hv hE)

private theorem norm_le_energy_sqrt (u : VelocityL2 d) {E : ℝ}
    (hu : kineticEnergy u ≤ E) : ‖u‖ ≤ Real.sqrt (2 * E) := by
  apply Real.le_sqrt_of_sq_le
  change (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ E at hu
  linarith

private theorem weightedCross_bound
    (v : ℝ → SolenoidalL2 d) (a h : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖timeWeight t * inner ℝ (v t : VelocityL2 d)
      (variableScaleVelocitySplice v a h t : VelocityL2 d)‖ ≤ timeWeight t * (2 * E) := by
  have hE0 : 0 ≤ E := (kineticEnergy_nonneg (v 0 : VelocityL2 d)).trans (hE 0 le_rfl)
  have hvn := norm_le_energy_sqrt (v t : VelocityL2 d) (hE t ht)
  have hwn := norm_le_energy_sqrt (variableScaleVelocitySplice v a h t : VelocityL2 d)
    (kineticEnergy_variableScaleVelocitySplice_le v a h hv hE t ht)
  have hw0 : 0 ≤ timeWeight t := (Real.exp_pos (-t)).le
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos (-t)).le
  calc
    _ ≤ ‖(v t : VelocityL2 d)‖ * ‖(variableScaleVelocitySplice v a h t : VelocityL2 d)‖ :=
      norm_inner_le_norm _ _
    _ ≤ Real.sqrt (2 * E) * Real.sqrt (2 * E) :=
      mul_le_mul hvn hwn (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = 2 * E := by rw [← pow_two, Real.sq_sqrt (mul_nonneg (by norm_num) hE0)]

private theorem weightedCross_aestronglyMeasurable
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) (h : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    AEStronglyMeasurable (fun t => timeWeight t * inner ℝ (v t : VelocityL2 d)
      (variableScaleVelocitySplice v a h t : VelocityL2 d)) (volume.restrict (Ici (0 : ℝ))) := by
  have hvm := WeakPath.aestronglyMeasurable_restrict_of_weak_continuousOn
    (μ := volume) measurableSet_Ici (solenoidal_weak_continuousOn_inclusion hv)
  have hwm := WeakPath.aestronglyMeasurable_restrict_of_weak_continuousOn
    (μ := volume) measurableSet_Ici (solenoidal_weak_continuousOn_inclusion
      (variableScaleVelocitySplice_weak_continuousOn v ha h hv hE))
  have hw : Continuous timeWeight := Real.continuous_exp.comp continuous_neg
  exact hw.aestronglyMeasurable.mul (hvm.inner hwm)

/-- The weighted cross integrand is genuinely integrable on the full
source half-line, uniformly bounded by the same exponential majorant. -/
theorem variableScaleVelocitySplice_weightedCross_integrable
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) (h : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    IntegrableOn (fun t => timeWeight t * inner ℝ (v t : VelocityL2 d)
      (variableScaleVelocitySplice v a h t : VelocityL2 d)) (Ici (0 : ℝ)) := by
  refine (timeWeight_integrable.mul_const (2 * E)).mono'
    (weightedCross_aestronglyMeasurable v ha h hv hE) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact weightedCross_bound v a h hv hE ht

/-- Dominated convergence gives continuity of the actual weighted pairing
in the scale, even though the source path is only weakly continuous. -/
theorem variableScaleVelocitySplice_weightedCross_continuous
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Continuous (fun h => ∫ t in Ici (0 : ℝ), timeWeight t * inner ℝ (v t : VelocityL2 d)
      (variableScaleVelocitySplice v a h t : VelocityL2 d)) := by
  apply continuous_of_dominated
    (fun h => weightedCross_aestronglyMeasurable v ha h hv hE)
    (bound := fun t => timeWeight t * (2 * E))
  · intro h
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact weightedCross_bound v a h hv hE ht
  · exact timeWeight_integrable.mul_const (2 * E)
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t _ht
    unfold variableScaleVelocitySplice
    by_cases hta : t ≤ a
    · simp only [hta, ite_true]
      exact continuous_const
    · simp only [hta, ite_false]
      exact continuous_const.mul (variableScaleVelocity_inner_continuous_param v
        continuous_const continuous_id continuous_const hv hE (v t : VelocityL2 d))

/-- At zero scale the weighted pairing converges to the exact squared
weighted norm of the original path. This limit holds from both sides;
the source construction uses its nonnegative-scale specialization. -/
theorem variableScaleVelocitySplice_weightedCross_tendsto
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Tendsto (fun h => ∫ t in Ici (0 : ℝ), timeWeight t * inner ℝ (v t : VelocityL2 d)
      (variableScaleVelocitySplice v a h t : VelocityL2 d)) (𝓝 0)
      (𝓝 (weightedNormSq (fun t => (v t : VelocityL2 d)))) := by
  have hc := (variableScaleVelocitySplice_weightedCross_continuous v ha hv hE).tendsto (0 : ℝ)
  have hzero : (∫ t in Ici (0 : ℝ), timeWeight t * inner ℝ (v t : VelocityL2 d)
      (variableScaleVelocitySplice v a 0 t : VelocityL2 d)) =
      weightedNormSq (fun t => (v t : VelocityL2 d)) := by
    unfold weightedNormSq
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [variableScaleVelocitySplice_zero_scale v a ht, real_inner_self_eq_norm_sq]
  rwa [hzero] at hc

end AdmissibleEuler

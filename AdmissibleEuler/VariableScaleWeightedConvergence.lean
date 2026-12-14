module

public import AdmissibleEuler.VariableScaleWeightedBound
public import AdmissibleEuler.VariableScaleWeightedCross
public import AdmissibleEuler.WeightedPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual strong weighted convergence of variable-scale smoothing

The source bounded-energy affine-time estimate gives an upper bound for
the squared norm of the actual smoothed splice. Its weighted cross pairing
with the original path tends to the original squared norm. The exact
Hilbert distance identity therefore gives strong convergence in the actual
exponentially weighted L² space as positive scales tend to zero.

This replaces the source's intermediate pointwise norm differentiation
argument by a global weighted estimate. It preserves the same path, kernel,
activation time and norm. Weak time continuity and the every-time energy
ceiling suffice; no joint pointwise spatial representative is introduced.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped Topology

variable {d : ℕ}

/-- The actual weighted class of the already constructed smoothing splice. -/
def variableScaleWeightedClass (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a)
    (h : ℝ) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    WeightedVelocityL2 d :=
  weightedPathL2 (fun t => (variableScaleVelocitySplice v a h t : VelocityL2 d))
    (variableScaleVelocitySplice_memLp v ha h hv hE)

/-- The actual source squared weighted distance tends to zero as the
positive smoothing scale shrinks. All analytic inputs are proved for the
same Bochner average and original-prefix splice. -/
theorem variableScaleVelocitySplice_weightedNormSq_sub_tendsto
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Tendsto (fun h => weightedNormSq (fun t =>
      (variableScaleVelocitySplice v a h t : VelocityL2 d) - (v t : VelocityL2 d)))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
  let Q : ℝ := weightedNormSq (fun t => (v t : VelocityL2 d))
  let C (h : ℝ) : ℝ := ∫ t in Ici (0 : ℝ), timeWeight t * inner ℝ (v t : VelocityL2 d)
    (variableScaleVelocitySplice v a h t : VelocityL2 d)
  have hvm : MemLp (fun t => (v t : VelocityL2 d)) 2 weightedTimeVolume :=
    memLp_weightedTimeVolume_of_bound _ (solenoidal_weak_continuousOn_inclusion hv) hE
  have hcross : Tendsto C (𝓝[Ioi (0 : ℝ)] 0) (𝓝 Q) :=
    (variableScaleVelocitySplice_weightedCross_tendsto v ha hv hE).mono_left
      nhdsWithin_le_nhds
  have hlin : Tendsto (fun h : ℝ => (2 * E) * h * Real.exp (-a))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    have hid : Tendsto (fun h : ℝ => h) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, zero_mul] using (hid.const_mul (2 * E)).mul_const (Real.exp (-a))
  have hupperLimit : Tendsto (fun h => 2 * Q + (2 * E) * h * Real.exp (-a) - 2 * C h)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    have hlim : Tendsto (fun h => 2 * Q + (2 * E) * h * Real.exp (-a) - 2 * C h)
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ((2 * Q + 0) - 2 * Q)) :=
      (tendsto_const_nhds.add hlin).sub (hcross.const_mul 2)
    simpa only [add_zero, sub_self] using hlim
  apply squeeze_zero' _ _ hupperLimit
  · apply Eventually.of_forall
    intro h
    unfold weightedNormSq
    apply integral_nonneg
    intro t
    change 0 ≤ timeWeight t *
      ‖(variableScaleVelocitySplice v a h t : VelocityL2 d) - (v t : VelocityL2 d)‖ ^ 2
    exact mul_nonneg (Real.exp_pos (-t)).le (sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hbound := variableScaleVelocity_splice_weightedNormSq_le v ha hh.le hv hE
    have hex := weightedNormSq_sub_eq
      (fun t => (variableScaleVelocitySplice v a h t : VelocityL2 d))
      (fun t => (v t : VelocityL2 d))
      (variableScaleVelocitySplice_memLp v ha h hv hE) hvm
    have hcrossEq :
        (∫ t in Ici (0 : ℝ), timeWeight t * inner ℝ
          (variableScaleVelocitySplice v a h t : VelocityL2 d) (v t : VelocityL2 d)) = C h := by
      apply integral_congr_ae
      filter_upwards with t
      rw [real_inner_comm (v t : VelocityL2 d)]
    rw [hcrossEq] at hex
    change weightedNormSq (fun t => (variableScaleVelocitySplice v a h t : VelocityL2 d)) ≤
      Q + (2 * E) * h * Real.exp (-a) at hbound
    change weightedNormSq (fun t =>
      (variableScaleVelocitySplice v a h t : VelocityL2 d) - (v t : VelocityL2 d)) ≤
      2 * Q + (2 * E) * h * Real.exp (-a) - 2 * C h
    dsimp only [Q] at hbound ⊢
    linarith

/-- The source distance is the genuine norm distance between the canonical
classes in the complete weighted Hilbert space, and it tends to zero. -/
theorem variableScaleVelocitySplice_weightedL2_distance_tendsto_zero
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Tendsto (fun h => ‖variableScaleWeightedClass v ha h hv hE -
      weightedPathL2 (fun t => (v t : VelocityL2 d))
        (memLp_weightedTimeVolume_of_bound _ (solenoidal_weak_continuousOn_inclusion hv) hE)‖)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp
    (variableScaleVelocitySplice_weightedNormSq_sub_tendsto v ha hv hE)
  have heq (h : ℝ) :
      Real.sqrt (weightedNormSq (fun t =>
        (variableScaleVelocitySplice v a h t : VelocityL2 d) - (v t : VelocityL2 d))) =
        ‖variableScaleWeightedClass v ha h hv hE -
          weightedPathL2 (fun t => (v t : VelocityL2 d))
            (memLp_weightedTimeVolume_of_bound _ (solenoidal_weak_continuousOn_inclusion hv) hE)‖ := by
    rw [← weightedPathL2_sub_norm_sq _ _
      (variableScaleVelocitySplice_memLp v ha h hv hE)
      (memLp_weightedTimeVolume_of_bound _ (solenoidal_weak_continuousOn_inclusion hv) hE)]
    exact Real.sqrt_sq (norm_nonneg _)
  simpa only [Function.comp_def, heq, Real.sqrt_zero] using hs

/-- A positive smoothing scale can satisfy any prescribed smallness of
both the scale and the actual source weighted distance simultaneously. -/
theorem exists_variableScaleVelocitySplice_weighted_close
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h < δ ∧
      ‖variableScaleWeightedClass v ha h hv hE -
        weightedPathL2 (fun t => (v t : VelocityL2 d))
          (memLp_weightedTimeVolume_of_bound _ (solenoidal_weak_continuousOn_inclusion hv) hE)‖ < ε := by
  have hclose := (variableScaleVelocitySplice_weightedL2_distance_tendsto_zero v ha hv hE)
    (Iio_mem_nhds hε)
  have hscale : ∀ᶠ h : ℝ in 𝓝[Ioi (0 : ℝ)] 0, h < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ h : ℝ in 𝓝[Ioi (0 : ℝ)] 0, 0 < h := self_mem_nhdsWithin
  exact ((hpos.and hscale).and hclose).exists.imp
    (fun h hh => ⟨hh.1.1, hh.1.2, hh.2⟩)

end AdmissibleEuler

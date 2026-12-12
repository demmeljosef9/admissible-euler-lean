module

public import AdmissibleEuler.WeightedStability
public import AdmissibleEuler.GeometricIteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact arithmetic for the source perturbation step

The genuine weighted deficit identity expands the energy of a sum. The
source smoothing tolerance, perturbation gain and cross-term bound then
give exactly the contraction and increment constants of Lemma 5.

This is the assembly implication for supplied actual weighted velocities.
It does not construct a smoothing or an oscillation. The nonnegative new
deficit is an explicit input, to be supplied by the successor subsolution.
No numerical constants of the source are relaxed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

/-- Exact change of the actual weighted deficit under a velocity increment.
-/
theorem energyDeficit_weighted_add {d : ℕ} (E : ℝ)
    (w z : WeightedVelocityL2 d) :
    energyDeficit E (w + z : WeightedVelocityL2 d) =
      energyDeficit E w - inner ℝ w z - (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
  have hnorm : ‖w + z‖ ^ 2 = ‖w‖ ^ 2 + 2 * inner ℝ w z + ‖z‖ ^ 2 := by
    have hinner : inner ℝ (w + z) (w + z) =
        inner ℝ w w + 2 * inner ℝ w z + inner ℝ z z := by
      simp only [inner_add_left, inner_add_right, real_inner_comm z w]
      ring
    simpa only [real_inner_self_eq_norm_sq] using hinner
  rw [energyDeficit_weighted_eq, energyDeficit_weighted_eq, hnorm]
  ring

/-- The source cross-term estimate yields the exact three-eighths energy
gain in the actual weighted Hilbert space. -/
theorem energyDeficit_weighted_add_le {d : ℕ} (E : ℝ)
    (w z : WeightedVelocityL2 d)
    (hcross : |inner ℝ w z| ≤ ‖z‖ ^ 2 / 8) :
    energyDeficit E (w + z : WeightedVelocityL2 d) ≤
      energyDeficit E w - (3 / 8 : ℝ) * ‖z‖ ^ 2 := by
  rw [energyDeficit_weighted_add]
  have hlo := neg_abs_le (inner ℝ w z)
  linarith

/-- Combining the genuine smoothing and wave estimates gives the exact
two one-step bounds used in the paper. All conclusions concern the same
weighted successor `w + z`. This helper does not assert its subsolution
properties or construct any of the supplied velocities. -/
theorem weighted_perturbation_step_bounds {d : ℕ} (hd : 1 < d) (E : ℝ)
    (v w z : WeightedVelocityL2 d)
    (hD : 0 ≤ energyDeficit E v)
    (hsmooth : ‖w - v‖ ≤ Real.sqrt (energyDeficit E v))
    (hdeficit : |energyDeficit E w - energyDeficit E v| ≤
      energyDeficit E v / (256 * (d : ℝ)))
    (hgain : energyDeficit E v / (32 * (d : ℝ)) ≤ ‖z‖ ^ 2)
    (hcross : |inner ℝ w z| ≤ ‖z‖ ^ 2 / 8)
    (hnext : 0 ≤ energyDeficit E (w + z : WeightedVelocityL2 d)) :
    energyDeficit E (w + z : WeightedVelocityL2 d) ≤
        iterationRate d * energyDeficit E v ∧
      ‖w + z - v‖ ≤ 3 * Real.sqrt (energyDeficit E v) := by
  have hdR : (1 : ℝ) < d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := lt_trans zero_lt_one hdR
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  have hden : (0 : ℝ) < 256 * (d : ℝ) := mul_pos (by norm_num) hdpos
  have hupper : energyDeficit E w ≤
      (1 + 1 / (256 * (d : ℝ))) * energyDeficit E v := by
    have h := (le_abs_self (energyDeficit E w - energyDeficit E v)).trans hdeficit
    have heq : (1 + 1 / (256 * (d : ℝ))) * energyDeficit E v =
        energyDeficit E v + energyDeficit E v / (256 * (d : ℝ)) := by ring
    rw [heq]
    linarith
  have hdrop := energyDeficit_weighted_add_le E w z hcross
  constructor
  · calc
      energyDeficit E (w + z : WeightedVelocityL2 d) ≤
          energyDeficit E w - (3 / 8 : ℝ) * ‖z‖ ^ 2 := hdrop
      _ ≤ (1 + 1 / (256 * (d : ℝ))) * energyDeficit E v -
          (3 / 8 : ℝ) * (energyDeficit E v / (32 * (d : ℝ))) := by
        nlinarith only [hupper, hgain]
      _ = iterationRate d * energyDeficit E v := by
        dsimp only [iterationRate]
        field_simp [hdne] <;> ring
  · have hsmall : (1 : ℝ) / (256 * (d : ℝ)) ≤ 1 / 2 := by
      apply (div_le_iff₀ hden).2
      nlinarith only [hdR]
    have hupper' : energyDeficit E w ≤ (3 / 2 : ℝ) * energyDeficit E v := by
      apply hupper.trans
      exact mul_le_mul_of_nonneg_right (by linarith only [hsmall]) hD
    have hzsq : ‖z‖ ^ 2 ≤ 4 * energyDeficit E v := by
      linarith only [hdrop, hnext, hupper']
    have hz : ‖z‖ ≤ 2 * Real.sqrt (energyDeficit E v) := by
      apply (Real.le_sqrt_of_sq_le hzsq).trans
      apply (Real.sqrt_le_left (mul_nonneg (by norm_num)
        (Real.sqrt_nonneg (energyDeficit E v)))).2
      rw [mul_pow, Real.sq_sqrt hD]
      norm_num
    calc
      ‖w + z - v‖ = ‖(w - v) + z‖ := by congr 1; abel
      _ ≤ ‖w - v‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 3 * Real.sqrt (energyDeficit E v) := by linarith only [hsmooth, hz]

end AdmissibleEuler

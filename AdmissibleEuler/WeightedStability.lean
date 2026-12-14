module

public import AdmissibleEuler.WeightedSpace
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability of the actual weighted energy and deficit

The deficit is an actual integral for every element of the weighted L²
space, including limits which are not yet known to have weakly continuous
representatives. Its formula is `E - ‖u‖² / 2`, so it is continuous in the
weighted norm. The reverse-triangle estimate is the quantitative estimate
used in Lemma 3(f).

These facts do not recover a weakly continuous representative or the Euler
equation from weighted convergence. Those are separate obligations in the
final existence proof. No temporal regularity is added to a weighted limit.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped Topology

/-- Every actual weighted L² class has an integrable weighted squared norm
with respect to ordinary Lebesgue measure on the source half-line. -/
theorem weightedVelocityL2_integrable_weighted_norm_sq {d : ℕ}
    (u : WeightedVelocityL2 d) :
    IntegrableOn (fun t => timeWeight t * ‖u t‖ ^ 2) (Ici (0 : ℝ)) := by
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal (timeWeight t)) :=
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hreal (t : ℝ) : (ENNReal.ofReal (timeWeight t)).toReal = timeWeight t :=
    ENNReal.toReal_ofReal (Real.exp_pos (-t)).le
  have hsq : Integrable (fun t : ℝ => ‖u t‖ ^ 2) weightedTimeVolume := by
    simpa only [real_inner_self_eq_norm_sq] using
      (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u u)
  have h := (integrable_withDensity_iff_integrable_smul' hw
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (μ := volume.restrict (Ici (0 : ℝ))) (g := fun t => ‖u t‖ ^ 2)).mp hsq
  simpa only [IntegrableOn, hreal, smul_eq_mul] using h

/-- Weighted kinetic energy is genuinely integrable for every weighted
velocity class, without an energy ceiling or continuity hypothesis. -/
theorem weightedVelocityL2_integrable_weighted_energy {d : ℕ}
    (u : WeightedVelocityL2 d) :
    IntegrableOn (fun t => timeWeight t * kineticEnergy (u t)) (Ici (0 : ℝ)) := by
  apply ((weightedVelocityL2_integrable_weighted_norm_sq u).const_mul
    (1 / 2 : ℝ)).congr
  filter_upwards with t
  dsimp [kineticEnergy]
  ring

/-- The actual weighted integral equals half the squared Hilbert norm. -/
theorem weightedKineticEnergy_eq_half_norm_sq {d : ℕ}
    (u : WeightedVelocityL2 d) :
    weightedKineticEnergy (u : ℝ → VelocityL2 d) = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  have hnorm := weightedVelocityL2_norm_sq u
  have henergy := weightedNormSq_eq_two_mul_weightedKineticEnergy
    (u : ℝ → VelocityL2 d)
  linarith

/-- The deficit formula extends to actual weighted classes, including
limits before their weak continuity has been established. -/
theorem energyDeficit_weighted_eq {d : ℕ} (E : ℝ)
    (u : WeightedVelocityL2 d) :
    energyDeficit E (u : ℝ → VelocityL2 d) = E - (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  unfold energyDeficit
  simp_rw [mul_sub]
  rw [integral_sub (timeWeight_integrable.mul_const E)
    (weightedVelocityL2_integrable_weighted_energy u), integral_mul_const,
    integral_timeWeight, one_mul]
  change E - weightedKineticEnergy (u : ℝ → VelocityL2 d) = _
  rw [weightedKineticEnergy_eq_half_norm_sq]

/-- Passing to the canonical weighted class preserves the source deficit.
The ordinary nonnegative-time representative equality is already proved. -/
theorem energyDeficit_weightedPathL2 {d : ℕ} (E : ℝ)
    (u : ℝ → VelocityL2 d) (hu : MemLp u 2 weightedTimeVolume) :
    energyDeficit E (weightedPathL2 u hu : ℝ → VelocityL2 d) = energyDeficit E u := by
  unfold energyDeficit
  apply integral_congr_ae
  filter_upwards [weightedPathL2_coeFn_ae_Ici u hu] with t ht
  rw [ht]

/-- The source deficit is continuous in the actual weighted L² norm. -/
theorem energyDeficit_weighted_continuous (d : ℕ) (E : ℝ) :
    Continuous (fun u : WeightedVelocityL2 d => energyDeficit E (u : ℝ → VelocityL2 d)) := by
  simp_rw [energyDeficit_weighted_eq]
  exact continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))

/-- The quantitative reverse-triangle estimate used in Lemma 3(f), stated
for the actual weighted velocity space and the actual source deficit. -/
theorem energyDeficit_weighted_sub_bound {d : ℕ} (E : ℝ)
    (u v : WeightedVelocityL2 d) :
    |energyDeficit E (u : ℝ → VelocityL2 d) -
      energyDeficit E (v : ℝ → VelocityL2 d)| ≤
        (1 / 2 : ℝ) * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hsum : 0 ≤ ‖u‖ + ‖v‖ := add_nonneg (norm_nonneg u) (norm_nonneg v)
  have hfactor : |‖v‖ ^ 2 - ‖u‖ ^ 2| =
      |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := by
    rw [abs_sub_comm]
    rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring,
      abs_mul, abs_of_nonneg hsum]
  rw [energyDeficit_weighted_eq, energyDeficit_weighted_eq]
  calc
    |E - (1 / 2 : ℝ) * ‖u‖ ^ 2 - (E - (1 / 2 : ℝ) * ‖v‖ ^ 2)| =
        (1 / 2 : ℝ) * |‖v‖ ^ 2 - ‖u‖ ^ 2| := by
      rw [show E - (1 / 2 : ℝ) * ‖u‖ ^ 2 - (E - (1 / 2 : ℝ) * ‖v‖ ^ 2) =
        (1 / 2 : ℝ) * (‖v‖ ^ 2 - ‖u‖ ^ 2) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ = (1 / 2 : ℝ) * (|‖u‖ - ‖v‖| * (‖u‖ + ‖v‖)) := by rw [hfactor]
    _ ≤ (1 / 2 : ℝ) * (‖u - v‖ * (‖u‖ + ‖v‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v) hsum) (by norm_num)
    _ = (1 / 2 : ℝ) * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

/-- A convergent weighted sequence whose deficits tend to zero has a
zero-deficit weighted limit. This alone is not yet a weak Euler solution. -/
theorem energyDeficit_weighted_eq_zero_of_tendsto {d : ℕ} (E : ℝ)
    (u : ℕ → WeightedVelocityL2 d) (v : WeightedVelocityL2 d)
    (hu : Tendsto u atTop (𝓝 v))
    (hD : Tendsto (fun q => energyDeficit E (u q : ℝ → VelocityL2 d)) atTop (𝓝 0)) :
    energyDeficit E (v : ℝ → VelocityL2 d) = 0 := by
  exact tendsto_nhds_unique
    (((energyDeficit_weighted_continuous d E).tendsto v).comp hu) hD

/-- A zero-deficit weighted class has total weighted kinetic energy E.
It need not have energy E at every individual time. -/
theorem weighted_norm_sq_eq_of_zero_deficit {d : ℕ} (E : ℝ)
    (u : WeightedVelocityL2 d)
    (hD : energyDeficit E (u : ℝ → VelocityL2 d) = 0) :
    ‖u‖ ^ 2 = 2 * E := by
  rw [energyDeficit_weighted_eq] at hD
  linarith

end AdmissibleEuler

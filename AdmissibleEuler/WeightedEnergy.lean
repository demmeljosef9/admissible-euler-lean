module

public import AdmissibleEuler.Subsolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exponential weight and energy deficit

The paper uses the weight `exp (-t)` on nonnegative time. Its mass is one.
For a weakly continuous actual velocity path bounded in energy, all weighted
energy and deficit integrands are genuinely integrable. The deficit is the
energy ceiling minus the weighted kinetic energy; it is nonnegative, and
vanishes exactly when the kinetic energy equals the ceiling almost everywhere.

The lemmas allow an arbitrary energy ceiling rather than only the initial
energy. Specializing the ceiling to the initial energy gives the paper's
deficit. No positive-time norm continuity or energy monotonicity is required.
The separate completeness/weighted-L²-space bridge is not claimed here.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set

/-- The source exponential time weight. -/
def timeWeight (t : ℝ) : ℝ := Real.exp (-t)

/-- The source exponential weight is integrable over the full half-line. -/
theorem timeWeight_integrable : IntegrableOn timeWeight (Ici (0 : ℝ)) := by
  exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_Ioi 0)

/-- The exponential weight has total mass one, including the initial endpoint.
-/
theorem integral_timeWeight : (∫ t in Ici (0 : ℝ), timeWeight t) = 1 := by
  rw [integral_Ici_eq_integral_Ioi]
  simpa [timeWeight] using (integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0)

/-- Actual exponentially weighted kinetic energy of a velocity path. -/
def weightedKineticEnergy {d : ℕ} (u : ℝ → VelocityL2 d) : ℝ :=
  ∫ t in Ici (0 : ℝ), timeWeight t * kineticEnergy (u t)

/-- The squared integral expression for the source weighted L² norm. -/
def weightedNormSq {d : ℕ} (u : ℝ → VelocityL2 d) : ℝ :=
  ∫ t in Ici (0 : ℝ), timeWeight t * ‖u t‖ ^ 2

/-- The source deficit with an explicit energy ceiling. -/
def energyDeficit {d : ℕ} (E : ℝ) (u : ℝ → VelocityL2 d) : ℝ :=
  ∫ t in Ici (0 : ℝ), timeWeight t * (E - kineticEnergy (u t))

/-- Weak continuity and an every-time energy ceiling supply actual weighted
energy integrability on the nonnegative half-line. -/
theorem weightedKineticEnergy_integrable_of_bound {d : ℕ}
    (u : ℝ → VelocityL2 d) {E : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t)) (Ici (0 : ℝ)))
    (hE : ∀ t : ℝ, 0 ≤ t → kineticEnergy (u t) ≤ E) :
    IntegrableOn (fun t => timeWeight t * kineticEnergy (u t)) (Ici (0 : ℝ)) := by
  have hum := WeakPath.aestronglyMeasurable_restrict_of_weak_continuousOn
    (μ := volume) measurableSet_Ici hu
  have henergy : Continuous (fun v : VelocityL2 d => kineticEnergy v) := by
    exact continuous_const.mul (continuous_norm.pow 2)
  have hw : Continuous timeWeight := Real.continuous_exp.comp continuous_neg
  refine (timeWeight_integrable.mul_const E).mono'
    (hw.aestronglyMeasurable.mul (henergy.comp_aestronglyMeasurable hum)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hw0 : 0 ≤ timeWeight t := (Real.exp_pos (-t)).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 (kineticEnergy_nonneg (u t)))]
  exact mul_le_mul_of_nonneg_left (hE t ht) hw0

/-- Integrability of the source deficit is derived by subtraction of the
weighted kinetic energy from the integrable constant ceiling. -/
theorem energyDeficit_integrable_of_bound {d : ℕ}
    (u : ℝ → VelocityL2 d) {E : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t)) (Ici (0 : ℝ)))
    (hE : ∀ t : ℝ, 0 ≤ t → kineticEnergy (u t) ≤ E) :
    IntegrableOn (fun t => timeWeight t * (E - kineticEnergy (u t))) (Ici (0 : ℝ)) := by
  have heq : (fun t => timeWeight t * (E - kineticEnergy (u t))) =
      (fun t => timeWeight t * E) - (fun t => timeWeight t * kineticEnergy (u t)) := by
    funext t
    simp only [Pi.sub_apply, mul_sub]
  rw [heq]
  exact (timeWeight_integrable.mul_const E).sub
    (weightedKineticEnergy_integrable_of_bound u hu hE)

/-- The source deficit identity uses the exact mass-one exponential weight.
-/
theorem energyDeficit_eq_sub_weightedKineticEnergy {d : ℕ}
    (u : ℝ → VelocityL2 d) {E : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t)) (Ici (0 : ℝ)))
    (hE : ∀ t : ℝ, 0 ≤ t → kineticEnergy (u t) ≤ E) :
    energyDeficit E u = E - weightedKineticEnergy u := by
  unfold energyDeficit weightedKineticEnergy
  simp_rw [mul_sub]
  rw [integral_sub (timeWeight_integrable.mul_const E)
    (weightedKineticEnergy_integrable_of_bound u hu hE), integral_mul_const,
    integral_timeWeight, one_mul]

/-- The deficit is nonnegative because the integrand is nonnegative at
every source time. -/
theorem energyDeficit_nonneg_of_bound {d : ℕ} (u : ℝ → VelocityL2 d) {E : ℝ}
    (hE : ∀ t : ℝ, 0 ≤ t → kineticEnergy (u t) ≤ E) : 0 ≤ energyDeficit E u := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact mul_nonneg (Real.exp_pos (-t)).le (sub_nonneg.mpr (hE t ht))

/-- Zero deficit means equality with the ceiling almost everywhere, since
the exponential weight is strictly positive and the integrand is integrable.
-/
theorem energyDeficit_eq_zero_iff {d : ℕ} (u : ℝ → VelocityL2 d) {E : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t)) (Ici (0 : ℝ)))
    (hE : ∀ t : ℝ, 0 ≤ t → kineticEnergy (u t) ≤ E) :
    energyDeficit E u = 0 ↔
      ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), kineticEnergy (u t) = E := by
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      0 ≤ timeWeight t * (E - kineticEnergy (u t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact mul_nonneg (Real.exp_pos (-t)).le (sub_nonneg.mpr (hE t ht))
  rw [energyDeficit, integral_eq_zero_iff_of_nonneg_ae hnonneg
    (energyDeficit_integrable_of_bound u hu hE)]
  constructor
  · intro h
    filter_upwards [h] with t ht
    have hzero := (mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero (-t))
    exact (sub_eq_zero.mp hzero).symm
  · intro h
    filter_upwards [h] with t ht
    simp only [Pi.zero_apply, ht, sub_self, mul_zero]

/-- The squared weighted norm expression is exactly twice the weighted
kinetic energy, with the same underlying Euclidean L² norm. -/
theorem weightedNormSq_eq_two_mul_weightedKineticEnergy {d : ℕ}
    (u : ℝ → VelocityL2 d) :
    weightedNormSq u = 2 * weightedKineticEnergy u := by
  unfold weightedNormSq weightedKineticEnergy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  dsimp [kineticEnergy]
  ring

end AdmissibleEuler

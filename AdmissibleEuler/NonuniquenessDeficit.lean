module

public import AdmissibleEuler.AdmissibleSubsolution
public import AdmissibleEuler.SubsolutionBlend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonuniqueness produces a positive-deficit subsolution

This proves the forward direction of the equivalence stated in the source
weak–strong uniqueness discussion. Two distinct admissible solutions with
the same datum give a subsolution by averaging velocities and tensor
moments. The exact Hilbert-space midpoint identity makes its deficit
strictly positive. Almost-everywhere equality is upgraded by weak
continuity, so distinctness is at an actual nonnegative time and cannot
come from an irrelevant negative-time extension.

The converse construction of distinct solutions from a positive-deficit
subsolution is not asserted here. No weak–strong uniqueness premise is used.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped Topology

/-- The exact source-energy midpoint identity in the actual Euclidean L2
space. The last term detects the difference of the two L2 classes. -/
theorem kineticEnergy_midpoint {d : ℕ} (u v : VelocityL2 d) :
    kineticEnergy ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) =
      (kineticEnergy u + kineticEnergy v) / 2 - (1 / 8 : ℝ) * ‖u - v‖ ^ 2 := by
  rw [← smul_add, kineticEnergy, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [kineticEnergy, mul_pow, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- If two weakly continuous paths obey the same energy ceiling and their
midpoint has zero weighted deficit, the paths agree at every source time. -/
theorem eq_on_nonnegative_of_midpoint_deficit_eq_zero {d : ℕ}
    {u v : ℝ → VelocityL2 d} {E : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t))
      (Ici (0 : ℝ)))
    (hv : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (v t))
      (Ici (0 : ℝ)))
    (hEu : ∀ t : ℝ, 0 ≤ t → kineticEnergy (u t) ≤ E)
    (hEv : ∀ t : ℝ, 0 ≤ t → kineticEnergy (v t) ≤ E)
    (hzero : energyDeficit E
      (fun t => (1 / 2 : ℝ) • u t + (1 / 2 : ℝ) • v t) = 0) :
    ∀ t : ℝ, 0 ≤ t → u t = v t := by
  let w : ℝ → VelocityL2 d := fun t => (1 / 2 : ℝ) • u t + (1 / 2 : ℝ) • v t
  have hw : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (w t))
      (Ici (0 : ℝ)) := by
    have hc := (hu.const_smul (1 / 2 : ℝ)).add (hv.const_smul (1 / 2 : ℝ))
    change ContinuousOn (fun t =>
      (1 / 2 : ℝ) • toWeakSpace ℝ (VelocityL2 d) (u t) +
        (1 / 2 : ℝ) • toWeakSpace ℝ (VelocityL2 d) (v t)) (Ici (0 : ℝ)) at hc
    simpa only [w, map_add, map_smul] using hc
  have hEw : ∀ t : ℝ, 0 ≤ t → kineticEnergy (w t) ≤ E := by
    intro t ht
    change kineticEnergy ((1 / 2 : ℝ) • u t + (1 / 2 : ℝ) • v t) ≤ E
    rw [kineticEnergy_midpoint]
    nlinarith [hEu t ht, hEv t ht, sq_nonneg ‖u t - v t‖]
  have hae : u =ᵐ[volume.restrict (Ici (0 : ℝ))] v := by
    have hEnergy := (energyDeficit_eq_zero_iff w hw hEw).mp hzero
    filter_upwards [hEnergy, ae_restrict_mem measurableSet_Ici] with t ht ht0
    change kineticEnergy ((1 / 2 : ℝ) • u t + (1 / 2 : ℝ) • v t) = E at ht
    rw [kineticEnergy_midpoint] at ht
    have hnorm : ‖u t - v t‖ ^ 2 = 0 := by
      nlinarith [hEu t ht0, hEv t ht0, sq_nonneg ‖u t - v t‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  exact WeakPath.eq_on_Ici_of_weak_continuousOn_of_ae_eq hu hv hae

/-- The actual midpoint of two distinct admissible Euler solutions is a
subsolution with strictly positive weighted deficit and the original datum.
The same displayed velocity and moment witnesses satisfy both conclusions. -/
theorem IsAdmissibleWeakEulerSolution.midpoint_positive_deficit {d : ℕ}
    {u₀ : SolenoidalL2 d} {u v : ℝ → SolenoidalL2 d}
    (hu : IsAdmissibleWeakEulerSolution u₀ u)
    (hv : IsAdmissibleWeakEulerSolution u₀ v)
    (hne : ∃ t : ℝ, 0 ≤ t ∧ u t ≠ v t) :
    IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d))
      (fun t => (1 / 2 : ℝ) • u t + (1 / 2 : ℝ) • v t)
      (fun t => (1 / 2 : ℝ) • velocityMoment (u t : VelocityL2 d) +
        (1 / 2 : ℝ) • velocityMoment (v t : VelocityL2 d)) ∧
      0 < energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
        (fun t => (1 / 2 : ℝ) • (u t : VelocityL2 d) +
          (1 / 2 : ℝ) • (v t : VelocityL2 d)) := by
  have hsub := hu.isSubsolution.convexBlend hv.isSubsolution
    (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
  have hceiling : (1 / 2 : ℝ) * kineticEnergy (u₀ : VelocityL2 d) +
      (1 / 2 : ℝ) * kineticEnergy (u₀ : VelocityL2 d) =
      kineticEnergy (u₀ : VelocityL2 d) := by ring
  rw [hceiling] at hsub
  refine ⟨hsub, ?_⟩
  have hnonneg := energyDeficit_nonneg_of_bound
    (fun t => (((1 / 2 : ℝ) • u t + (1 / 2 : ℝ) • v t : SolenoidalL2 d) :
      VelocityL2 d)) hsub.kineticEnergy_le
  apply lt_of_le_of_ne hnonneg
  intro hzero
  have heq := eq_on_nonnegative_of_midpoint_deficit_eq_zero
    (solenoidal_weak_continuousOn_inclusion hu.weakly_continuous)
    (solenoidal_weak_continuousOn_inclusion hv.weakly_continuous)
    hu.energy_le hv.energy_le hzero.symm
  obtain ⟨t, ht, hne⟩ := hne
  exact hne (Subtype.ext (heq t ht))

/-- Forward implication in the source nonuniqueness/positive-deficit
equivalence. The initial datum is arbitrary, with no mean or regularity
restriction. Equality and distinctness concern the nonnegative half-line. -/
theorem exists_positive_deficit_subsolution_of_nonunique {d : ℕ}
    (u₀ : SolenoidalL2 d)
    (hne : ∃ u v : ℝ → SolenoidalL2 d,
      IsAdmissibleWeakEulerSolution u₀ u ∧ IsAdmissibleWeakEulerSolution u₀ v ∧
        ∃ t : ℝ, 0 ≤ t ∧ u t ≠ v t) :
    ∃ (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d),
      IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) w W ∧
        0 < energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          (fun t => (w t : VelocityL2 d)) := by
  obtain ⟨u, v, hu, hv, hne⟩ := hne
  exact ⟨_, _, hu.midpoint_positive_deficit hv hne⟩

end AdmissibleEuler

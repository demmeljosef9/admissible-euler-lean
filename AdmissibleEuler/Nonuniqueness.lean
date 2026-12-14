module

public import AdmissibleEuler.NonuniquenessDeficit
public import AdmissibleEuler.WeakPerturbationStep
public import AdmissibleEuler.PairingIteration
public import AdmissibleEuler.SubsolutionSeparation
import Mathlib.Tactic.Linarith

/-!
# Nonuniqueness is equivalent to positive subsolution deficit

A positive-deficit source subsolution produces two subsolutions separated
by one actual smooth compactly supported test. The strengthened successor
can preserve that pairing to any desired accuracy. Two actual iterations
therefore give admissible solutions whose weighted pairings remain distinct.
Their difference occurs at a nonnegative time, independently of any chosen
negative-time extensions. Together with the midpoint construction this
proves both directions of the source introductory equivalence U1.

The final statements retain arbitrary solenoidal data, the exact initial
energy ceiling, and the original actual subsolution and solution predicates.
No successor, convergence, smoothing, or oscillation premise remains.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set
open LocalizedWeightedPerturbation

variable {d : ℕ}

/-- From any actual source subsolution, construct an admissible solution
arbitrarily close in the pairing against a prescribed smooth weighted test.
The strengthened successor is supplied by its actual construction. -/
theorem IsSubsolution.exists_admissible_pairing_close
    (hd : 1 < d) {u₀ : SolenoidalL2 d}
    {v : ℝ → SolenoidalL2 d} {V : ℝ → MatrixSignedMeasure d}
    (hV : IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) v V)
    (g : ℝ → Torus d → SpatialVector d) (hg : IsSmoothSpaceTime g)
    (hi : Integrable
      (fun p : ℝ × Torus d => Real.exp (-p.1) * ‖g p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → SolenoidalL2 d) (hu : IsAdmissibleWeakEulerSolution u₀ u),
      u 0 = u₀ ∧
      |inner ℝ (weightedOscillation g hg hi)
        (hu.isSubsolution.weightedVelocity - hV.weightedVelocity)| ≤ ε := by
  obtain ⟨u, hu, hinit, hclose⟩ :=
    exists_admissible_solution_pairing_close_of_step hd u₀ v V hV
      (weightedOscillation g hg hi) hε (by
        intro w W hW δ hδ
        exact hW.exists_perturbation_step_pairing hd g hg hi hδ)
  exact ⟨u, hu, hinit, hclose⟩

/-- Converse implication in the source nonuniqueness criterion. The two
constructed solutions share the original arbitrary datum and differ at an
actual nonnegative time. The positive-deficit hypothesis concerns the exact
initial-energy ceiling, not a larger generalized energy budget. -/
theorem exists_nonunique_admissible_solutions_of_positive_deficit
    (hd : 1 < d) (u₀ : SolenoidalL2 d)
    (hpos : ∃ (v : ℝ → SolenoidalL2 d) (V : ℝ → MatrixSignedMeasure d),
      IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) v V ∧
        0 < energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          (fun t => (v t : VelocityL2 d))) :
    ∃ u v : ℝ → SolenoidalL2 d,
      IsAdmissibleWeakEulerSolution u₀ u ∧ IsAdmissibleWeakEulerSolution u₀ v ∧
        ∃ t : ℝ, 0 ≤ t ∧ u t ≠ v t := by
  classical
  obtain ⟨v₀, V₀, h₀, hD⟩ := hpos
  obtain ⟨w, W, hW, w', W', hW', g, hg, hi, _hcompact, hsep⟩ :=
    h₀.exists_pairing_separated_subsolutions hd hD
  let G : WeightedVelocityL2 d := weightedOscillation g hg hi
  change inner ℝ G hW.weightedVelocity < inner ℝ G hW'.weightedVelocity at hsep
  let ε : ℝ :=
    (inner ℝ G hW'.weightedVelocity - inner ℝ G hW.weightedVelocity) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hsep) (by norm_num)
  obtain ⟨u, hu, _hinitu, hcloseu⟩ :=
    hW.exists_admissible_pairing_close hd g hg hi hε
  obtain ⟨v, hv, _hinitv, hclosev⟩ :=
    hW'.exists_admissible_pairing_close hd g hg hi hε
  refine ⟨u, v, hu, hv, ?_⟩
  by_contra hnone
  have heq : ∀ t : ℝ, 0 ≤ t → u t = v t := by
    intro t ht
    by_contra hne
    exact hnone ⟨t, ht, hne⟩
  have hweighted : hu.isSubsolution.weightedVelocity =
      hv.isSubsolution.weightedVelocity := by
    apply Lp.ext
    apply weightedTimeVolume_ae_iff.mpr
    filter_upwards [hu.isSubsolution.weightedVelocity_coeFn_ae_Ici,
      hv.isSubsolution.weightedVelocity_coeFn_ae_Ici,
      ae_restrict_mem measurableSet_Ici] with t hut hvt ht
    rw [hut, hvt, heq t ht]
  change |inner ℝ G (hu.isSubsolution.weightedVelocity - hW.weightedVelocity)| ≤
    (inner ℝ G hW'.weightedVelocity - inner ℝ G hW.weightedVelocity) / 4 at hcloseu
  change |inner ℝ G (hv.isSubsolution.weightedVelocity - hW'.weightedVelocity)| ≤
    (inner ℝ G hW'.weightedVelocity - inner ℝ G hW.weightedVelocity) / 4 at hclosev
  rw [hweighted, inner_sub_right] at hcloseu
  rw [inner_sub_right] at hclosev
  linarith [(abs_le.mp hcloseu).2, (abs_le.mp hclosev).1]

/-- The source equivalence U1: for every arbitrary solenoidal L2 datum in
dimension greater than one, admissible nonuniqueness holds precisely when
an actual source subsolution has strictly positive weighted energy deficit.
Both sides use the same datum and nonnegative time domain. -/
theorem nonunique_iff_exists_positive_deficit_subsolution
    (hd : 1 < d) (u₀ : SolenoidalL2 d) :
    (∃ u v : ℝ → SolenoidalL2 d,
      IsAdmissibleWeakEulerSolution u₀ u ∧ IsAdmissibleWeakEulerSolution u₀ v ∧
        ∃ t : ℝ, 0 ≤ t ∧ u t ≠ v t) ↔
    ∃ (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d),
      IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) w W ∧
        0 < energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          (fun t => (w t : VelocityL2 d)) :=
  ⟨exists_positive_deficit_subsolution_of_nonunique u₀,
    exists_nonunique_admissible_solutions_of_positive_deficit hd u₀⟩

end AdmissibleEuler

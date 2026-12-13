module

public import AdmissibleEuler.GeometricIteration
public import AdmissibleEuler.EulerRepresentative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Iteration retaining a prescribed weighted pairing

Starting from an arbitrary actual source subsolution, a quantitative
successor which changes one fixed weighted Hilbert pairing by an arbitrarily
small amount yields an admissible solution with that pairing arbitrarily
close to its initial value. The same recursively chosen states satisfy the
source deficit contraction, weighted norm increment and pairing increment.

The successive pairing allowances are `ε / 2 * (1 / 2)^q`. Their geometric
sum bounds the pairing change of the actual weighted limit, and the proved
admissible representative has exactly that weighted class and initial trace.

This is the iteration implication used in the converse of the introductory
nonuniqueness claim U1. The strengthened one-step construction remains an
explicit premise of this intermediate theorem.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped Topology

variable {d : ℕ}

/-- A source successor retaining one prescribed weighted pairing up to any
positive tolerance constructs an actual admissible solution whose pairing
is within `ε` of that of any supplied starting subsolution. The canonical
weighted membership and the exact initial trace belong to this same
solution; neither a sequence nor a limit is an additional input. -/
theorem exists_admissible_solution_pairing_close_of_step (hd : 1 < d)
    (u₀ : SolenoidalL2 d) (v₀ : ℝ → SolenoidalL2 d)
    (V₀ : ℝ → MatrixSignedMeasure d)
    (h₀ : IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) v₀ V₀)
    (g : WeightedVelocityL2 d) {ε : ℝ} (hε : 0 < ε)
    (hstep : ∀ (v : ℝ → SolenoidalL2 d) (V : ℝ → MatrixSignedMeasure d)
      (hV : IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) v V)
      (δ : ℝ), 0 < δ →
      ∃ (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d)
        (hW : IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) w W),
        energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
            (fun t => (w t : VelocityL2 d)) ≤
          iterationRate d * energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
            (fun t => (v t : VelocityL2 d)) ∧
        ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
          3 * Real.sqrt (energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
            (fun t => (v t : VelocityL2 d))) ∧
        |inner ℝ g (hW.weightedVelocity - hV.weightedVelocity)| ≤ δ) :
    ∃ (u : ℝ → SolenoidalL2 d) (hu : IsAdmissibleWeakEulerSolution u₀ u),
      u 0 = u₀ ∧
      |inner ℝ g (weightedPathL2 (fun t => (u t : VelocityL2 d))
        (memLp_weightedTimeVolume_of_bound (fun t => (u t : VelocityL2 d))
          (solenoidal_weak_continuousOn_inclusion hu.weakly_continuous)
          hu.energy_le) - h₀.weightedVelocity)| ≤ ε := by
  classical
  let State := {p : (ℝ → SolenoidalL2 d) × (ℝ → MatrixSignedMeasure d) //
    IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) p.1 p.2}
  let δ (q : ℕ) : ℝ := (ε / 2) * (1 / 2 : ℝ) ^ q
  have hδ (q : ℕ) : 0 < δ q :=
    mul_pos (div_pos hε (by norm_num)) (pow_pos (by norm_num) q)
  let R (q : ℕ) (x y : State) : Prop :=
    energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
        (fun t => (y.1.1 t : VelocityL2 d)) ≤
      iterationRate d * energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
        (fun t => (x.1.1 t : VelocityL2 d)) ∧
    ‖y.property.weightedVelocity - x.property.weightedVelocity‖ ≤
      3 * Real.sqrt (energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
        (fun t => (x.1.1 t : VelocityL2 d))) ∧
    |inner ℝ g (y.property.weightedVelocity - x.property.weightedVelocity)| ≤ δ q
  have hnext (q : ℕ) (x : State) : ∃ y : State, R q x y := by
    obtain ⟨w, W, hW, hD, hinc, hpair⟩ :=
      hstep x.1.1 x.1.2 x.property (δ q) (hδ q)
    exact ⟨⟨(w, W), hW⟩, hD, hinc, hpair⟩
  let next (q : ℕ) : State → State := fun x => Classical.choose (hnext q x)
  have next_spec (q : ℕ) (x : State) : R q x (next q x) :=
    Classical.choose_spec (hnext q x)
  let x₀ : State := ⟨(v₀, V₀), h₀⟩
  let seq : ℕ → State := Nat.rec x₀ (fun q x => next q x)
  let v (q : ℕ) : ℝ → SolenoidalL2 d := (seq q).1.1
  let V (q : ℕ) : ℝ → MatrixSignedMeasure d := (seq q).1.2
  let hsub (q : ℕ) : IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d))
      (v q) (V q) := (seq q).property
  have hD (q : ℕ) :
      energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          (fun t => (v (q + 1) t : VelocityL2 d)) ≤
        iterationRate d * energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          (fun t => (v q t : VelocityL2 d)) :=
    (next_spec q (seq q)).1
  have hinc (q : ℕ) :
      ‖(hsub (q + 1)).weightedVelocity - (hsub q).weightedVelocity‖ ≤
        3 * Real.sqrt (energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          (fun t => (v q t : VelocityL2 d))) :=
    (next_spec q (seq q)).2.1
  obtain ⟨U, hU, hzero⟩ :=
    subsolution_sequence_weighted_limit hd u₀ v V hsub hD hinc
  let s (q : ℕ) : ℝ := inner ℝ g (hsub q).weightedVelocity
  have hs : Tendsto s atTop (𝓝 (inner ℝ g U)) := by
    have hc : Continuous (fun x : WeightedVelocityL2 d => inner ℝ g x) :=
      continuous_const.inner continuous_id
    exact (hc.tendsto U).comp hU
  have hsstep (q : ℕ) :
      dist (s q) (s (q + 1)) ≤ (ε / 2) * (1 / 2 : ℝ) ^ q := by
    calc
      dist (s q) (s (q + 1)) =
          |inner ℝ g ((hsub (q + 1)).weightedVelocity -
            (hsub q).weightedVelocity)| := by
        dsimp only [s]
        rw [Real.dist_eq, inner_sub_right, abs_sub_comm]
      _ ≤ (ε / 2) * (1 / 2 : ℝ) ^ q := (next_spec q (seq q)).2.2
  have hscalar : dist (s 0) (inner ℝ g U) ≤ ε := by
    calc
      dist (s 0) (inner ℝ g U) ≤
          (ε / 2) * (1 / 2 : ℝ) ^ 0 / (1 - (1 / 2 : ℝ)) :=
        dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) (ε / 2)
          (by norm_num) hsstep hs 0
      _ = ε := by norm_num [div_eq_mul_inv] <;> ring
  have hclose : |inner ℝ g (U - h₀.weightedVelocity)| ≤ ε := by
    calc
      |inner ℝ g (U - h₀.weightedVelocity)| =
          dist (s 0) (inner ℝ g U) := by
        change |inner ℝ g (U - h₀.weightedVelocity)| =
          dist (inner ℝ g h₀.weightedVelocity) (inner ℝ g U)
        rw [inner_sub_right, Real.dist_eq, abs_sub_comm]
      _ ≤ ε := hscalar
  obtain ⟨u, hu, hinit, hrep⟩ :=
    subsolution_weighted_limit_admissible_representative u₀ v V hsub U hU hzero
  refine ⟨u, hu, hinit, ?_⟩
  rw [hu.weightedPathL2_eq_of_ae_eq U hrep]
  exact hclose

end AdmissibleEuler

module

public import AdmissibleEuler.GalerkinSubsolution
public import AdmissibleEuler.GeometricIteration
public import AdmissibleEuler.EulerRepresentative

/-!
# Actual iteration of a subsolution successor

An actual successor theorem for every source subsolution supplies one
sequence by dependent choice followed by ordinary natural-number recursion.
The initial state is the proved Galerkin subsolution, not an input sequence.
All velocities, signed moments and quantitative estimates belong to the same
recursive states. The checked weighted-limit and representative theorems
then apply to this constructed sequence.

This module explicitly takes the one-step theorem as an input. Its source
specialization must supply the actual Lemma 5 construction; it does not
declare the main existence theorem complete by assuming that step.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set

variable {d : ℕ}

/-- Construct one actual source sequence from the Galerkin initial state
and an actual quantitative successor for each subsolution. The hypothesis
is the displayed Lemma 5 statement, not a chosen sequence or limit. -/
theorem exists_subsolution_sequence_of_step (u₀ : SolenoidalL2 d)
    (hstep : ∀ (v : ℝ → SolenoidalL2 d) (V : ℝ → MatrixSignedMeasure d)
      (hV : IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) v V),
      ∃ (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d)
        (hW : IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) w W),
        energyDeficit (kineticEnergy (u₀ : VelocityL2 d)) (fun t => (w t : VelocityL2 d)) ≤
          iterationRate d * energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
            (fun t => (v t : VelocityL2 d)) ∧
        ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
          3 * Real.sqrt (energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
            (fun t => (v t : VelocityL2 d)))) :
    ∃ (v : ℕ → ℝ → SolenoidalL2 d) (V : ℕ → ℝ → MatrixSignedMeasure d)
      (hsub : ∀ q : ℕ, IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) (v q) (V q)),
      (∀ q : ℕ,
        energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
            (fun t => (v (q + 1) t : VelocityL2 d)) ≤
          iterationRate d * energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
            (fun t => (v q t : VelocityL2 d))) ∧
      (∀ q : ℕ, ‖(hsub (q + 1)).weightedVelocity - (hsub q).weightedVelocity‖ ≤
        3 * Real.sqrt (energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          (fun t => (v q t : VelocityL2 d)))) := by
  classical
  let State := {p : (ℝ → SolenoidalL2 d) × (ℝ → MatrixSignedMeasure d) //
    IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) p.1 p.2}
  let R (x y : State) : Prop :=
    energyDeficit (kineticEnergy (u₀ : VelocityL2 d)) (fun t => (y.1.1 t : VelocityL2 d)) ≤
      iterationRate d * energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
        (fun t => (x.1.1 t : VelocityL2 d)) ∧
    ‖y.property.weightedVelocity - x.property.weightedVelocity‖ ≤
      3 * Real.sqrt (energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
        (fun t => (x.1.1 t : VelocityL2 d)))
  have hnext (x : State) : ∃ y : State, R x y := by
    obtain ⟨w, W, hW, hD, hinc⟩ := hstep x.1.1 x.1.2 x.property
    exact ⟨⟨(w, W), hW⟩, hD, hinc⟩
  let next : State → State := fun x => Classical.choose (hnext x)
  have next_spec (x : State) : R x (next x) := Classical.choose_spec (hnext x)
  obtain ⟨v₀, V₀, h₀⟩ := exists_subsolution_initial_energy u₀
  let x₀ : State := ⟨(v₀, V₀), h₀⟩
  let seq : ℕ → State := Nat.rec x₀ (fun _ x => next x)
  refine ⟨(fun q => (seq q).1.1), (fun q => (seq q).1.2),
    (fun q => (seq q).property), ?_, ?_⟩
  · intro q
    exact (next_spec (seq q)).1
  · intro q
    exact (next_spec (seq q)).2

/-- The actual one-step construction suffices for the source existence
conclusion. The initial subsolution, sequence, weighted limit, same-class
representative, initial trace and every-time energy bound are all derived. -/
theorem exists_admissible_solution_of_subsolution_step (hd : 1 < d)
    (u₀ : SolenoidalL2 d)
    (hstep : ∀ (v : ℝ → SolenoidalL2 d) (V : ℝ → MatrixSignedMeasure d)
      (hV : IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) v V),
      ∃ (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d)
        (hW : IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) w W),
        energyDeficit (kineticEnergy (u₀ : VelocityL2 d)) (fun t => (w t : VelocityL2 d)) ≤
          iterationRate d * energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
            (fun t => (v t : VelocityL2 d)) ∧
        ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
          3 * Real.sqrt (energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
            (fun t => (v t : VelocityL2 d)))) :
    ∃ u : ℝ → SolenoidalL2 d, IsAdmissibleWeakEulerSolution u₀ u ∧ u 0 = u₀ := by
  obtain ⟨v, V, hsub, hD, hinc⟩ := exists_subsolution_sequence_of_step u₀ hstep
  obtain ⟨U, hU, hzero⟩ := subsolution_sequence_weighted_limit hd u₀ v V hsub hD hinc
  obtain ⟨u, hu, hinit, _hrep⟩ :=
    subsolution_weighted_limit_admissible_representative u₀ v V hsub U hU hzero
  exact ⟨u, hu, hinit⟩

end AdmissibleEuler

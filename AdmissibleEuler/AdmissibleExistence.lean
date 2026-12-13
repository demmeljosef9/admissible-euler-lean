module

public import AdmissibleEuler.ConvexIntegrationStep
public import AdmissibleEuler.SubsolutionSequence

/-!
# Global existence of admissible weak Euler solutions

The actual quantitative successor supplies the input to the genuine
recursive subsolution construction. Its common weighted limit has the
proved weakly continuous admissible representative and exact original
initial trace. No sequence, limit, smoothing or perturbation hypothesis
is retained in the final existence statement.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

/-- The source main theorem, with the exact initial trace displayed in
addition to the original weak formulation and every-time energy bound.
The initial datum is arbitrary in the actual solenoidal L2 space and may
have any mean. -/
theorem exists_admissible_weak_euler_solution {d : ℕ} (hd : 1 < d)
    (u₀ : SolenoidalL2 d) :
    ∃ u : ℝ → SolenoidalL2 d, IsAdmissibleWeakEulerSolution u₀ u ∧ u 0 = u₀ := by
  apply exists_admissible_solution_of_subsolution_step hd u₀
  intro v V hV
  exact hV.exists_perturbation_step hd

/-- The transparent global target, specialized from the constructed
solution with its prescribed initial trace. -/
theorem globalAdmissibleEulerExistence : GlobalAdmissibleEulerExistence := by
  intro d hd u₀
  obtain ⟨u, hu, _hinit⟩ := exists_admissible_weak_euler_solution hd u₀
  exact ⟨u, hu⟩

end AdmissibleEuler

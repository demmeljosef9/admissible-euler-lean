module

public import AdmissibleEuler.AdmissibleExistence

/-!
# Almost-everywhere energy equality for the constructed solution

The source limitations discussion records that the construction attains
the initial energy at almost every nonnegative time, in addition to the
every-time admissibility inequality. The actual constructed subsolution
sequence has vanishing deficits. Continuity of the actual weighted
deficit passes zero deficit to its same weighted limit, and the proved
representative identity passes it to the same admissible solution with
its exact initial trace.

The result does not assert equality at every positive time or a two-time
monotonicity inequality. The initial value, admissibility and a.e. energy
equality all concern one common solution witness.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped Topology

variable {d : ℕ}

/-- Zero actual deficit upgrades the every-time admissibility ceiling to
equality for almost every nonnegative time. Integrability is derived from
the same solution's weak continuity and energy bound. -/
theorem IsAdmissibleWeakEulerSolution.energy_eq_ae_of_zero_deficit
    {u₀ : SolenoidalL2 d} {u : ℝ → SolenoidalL2 d}
    (hu : IsAdmissibleWeakEulerSolution u₀ u)
    (hD : energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
      (fun t => (u t : VelocityL2 d)) = 0) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      kineticEnergy (u t : VelocityL2 d) = kineticEnergy (u₀ : VelocityL2 d) :=
  (energyDeficit_eq_zero_iff (fun t => (u t : VelocityL2 d))
    (solenoidal_weak_continuousOn_inclusion hu.weakly_continuous) hu.energy_le).mp hD

/-- The source construction yields one actual admissible weak Euler
solution with its prescribed initial trace and equality to the initial
energy for almost every nonnegative time. The subsolution sequence,
weighted limit and zero deficit are all constructed or derived. -/
theorem exists_admissible_weak_euler_solution_energy_eq_ae
    (hd : 1 < d) (u₀ : SolenoidalL2 d) :
    ∃ u : ℝ → SolenoidalL2 d,
      IsAdmissibleWeakEulerSolution u₀ u ∧ u 0 = u₀ ∧
      ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
        kineticEnergy (u t : VelocityL2 d) = kineticEnergy (u₀ : VelocityL2 d) := by
  obtain ⟨v, V, hsub, hstep, hinc⟩ := exists_subsolution_sequence_of_step u₀
    (fun _ _ hV => hV.exists_perturbation_step hd)
  obtain ⟨U, hU, hD⟩ := subsolution_sequence_weighted_limit hd u₀ v V hsub hstep hinc
  have hDweighted : Tendsto
      (fun q : ℕ => energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
        ((hsub q).weightedVelocity : ℝ → VelocityL2 d)) atTop (𝓝 0) := by
    have heq :
        (fun q : ℕ => energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          ((hsub q).weightedVelocity : ℝ → VelocityL2 d)) =
        (fun q : ℕ => energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          (fun t => (v q t : VelocityL2 d))) := by
      funext q
      exact energyDeficit_weightedPathL2 (kineticEnergy (u₀ : VelocityL2 d))
        (fun t => (v q t : VelocityL2 d))
        (memLp_weightedTimeVolume_of_bound (fun t => (v q t : VelocityL2 d))
          (solenoidal_weak_continuousOn_inclusion (hsub q).weakly_continuous)
          (hsub q).kineticEnergy_le)
    rw [heq]
    exact hD
  have hUzero : energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
      (U : ℝ → VelocityL2 d) = 0 :=
    energyDeficit_weighted_eq_zero_of_tendsto (kineticEnergy (u₀ : VelocityL2 d))
      (fun q => (hsub q).weightedVelocity) U hU hDweighted
  obtain ⟨u, hu, hinit, hrep⟩ :=
    subsolution_weighted_limit_admissible_representative u₀ v V hsub U hU hD
  have huzero : energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
      (fun t => (u t : VelocityL2 d)) = 0 := by
    calc
      _ = energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          (U : ℝ → VelocityL2 d) := by
        unfold energyDeficit
        apply integral_congr_ae
        filter_upwards [hrep] with t ht
        change (u t : VelocityL2 d) = U t at ht
        rw [ht]
      _ = 0 := hUzero
  exact ⟨u, hu, hinit, hu.energy_eq_ae_of_zero_deficit huzero⟩

end AdmissibleEuler

module

public import AdmissibleEuler.EulerTimeIntegrals

/-!
# The actual weak Euler equation and admissibility

This is Definition 1 of the recorded manuscript, using the actual solenoidal
Hilbert space, smooth test functions and derived space/time integrability.
Paths are written on real time and restricted to nonnegative times throughout;
their negative-time values are irrelevant. Tests may be nonzero at time zero.

The initial datum occurs in the source initial test term. An extra initial
equality is not inserted into the definition: deriving it from the weak
equation requires the separate density/trace argument. Admissibility is the
bound by the initial kinetic energy at every nonnegative time, with no
two-time monotonicity condition.

The final transparent proposition states the full main existence target for
every dimension greater than one. It is a target, not a proved theorem.
No existence axiom or omitted proof is introduced by this module.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter

/-- The source weak Euler residual, with its single spatial integral and
the initial-data pairing. Both derivatives are actual descended derivatives.
-/
def weakEulerResidual {d : ℕ} (u₀ : SolenoidalL2 d)
    (u : ℝ → SolenoidalL2 d) (φ : ℝ → Torus d → SpatialVector d) : ℝ :=
  (∫ t in Set.Ici (0 : ℝ), ∫ x : Torus d,
    inner ℝ ((u t : VelocityL2 d) x) (timeDerivative φ t x) +
      inner ℝ ((u t : VelocityL2 d) x)
        (spatialDerivative (φ t) x ((u t : VelocityL2 d) x)) ∂torusVolume d) +
    ∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d

/-- A weak Euler solution in the exact solenoidal Hilbert space, with the
initial datum in the source weak equation. -/
structure IsWeakEulerSolution {d : ℕ} (u₀ : SolenoidalL2 d)
    (u : ℝ → SolenoidalL2 d) : Prop where
  weakly_continuous :
    ContinuousOn (fun t => toWeakSpace ℝ (SolenoidalL2 d) (u t)) (Set.Ici (0 : ℝ))
  equation : ∀ φ : ℝ → Torus d → SpatialVector d,
    IsDivergenceFreeTest φ → weakEulerResidual u₀ u φ = 0

/-- Source admissibility: the kinetic-energy bound holds at every
nonnegative time for the same weakly continuous solution path. -/
structure IsAdmissibleWeakEulerSolution {d : ℕ} (u₀ : SolenoidalL2 d)
    (u : ℝ → SolenoidalL2 d) : Prop extends IsWeakEulerSolution u₀ u where
  energy_le : ∀ t : ℝ, 0 ≤ t →
    kineticEnergy (u t : VelocityL2 d) ≤ kineticEnergy (u₀ : VelocityL2 d)

/-- Every path in the actual velocity space has integrable spatial test
terms. This is derived and is not an extra solution hypothesis. -/
theorem weakEuler_spatial_integrable {d : ℕ} (u : ℝ → SolenoidalL2 d)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) (t : ℝ) :
    Integrable (fun x : Torus d =>
      inner ℝ ((u t : VelocityL2 d) x) (timeDerivative φ t x) +
        inner ℝ ((u t : VelocityL2 d) x)
          (spatialDerivative (φ t) x ((u t : VelocityL2 d) x))) (torusVolume d) := by
  have htime : Continuous (timeDerivative φ t) :=
    (timeDerivative_joint_continuous φ hφ.1).comp
      ((continuous_const : Continuous (fun _ : Torus d => t)).prodMk continuous_id)
  exact (velocity_inner_continuous_integrable (u t : VelocityL2 d)
    (timeDerivative φ t) htime).add
    (velocity_inner_operator_integrable (u t : VelocityL2 d)
      (spatialDerivative (φ t))
      (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))

/-- All time integrals used by the source equation are genuinely integrable
under weak continuity in H and the source smooth-test conditions. -/
theorem weakEuler_time_integrable {d : ℕ} (u : ℝ → SolenoidalL2 d)
    (φ : ℝ → Torus d → SpatialVector d)
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (SolenoidalL2 d) (u t))
      (Set.Ici (0 : ℝ))) (hφ : IsSmoothVectorTest φ) :
    IntegrableOn
      (fun t => ∫ x : Torus d,
        inner ℝ ((u t : VelocityL2 d) x) (timeDerivative φ t x) +
          inner ℝ ((u t : VelocityL2 d) x)
            (spatialDerivative (φ t) x ((u t : VelocityL2 d) x)) ∂torusVolume d)
      (Set.Ici (0 : ℝ)) :=
  euler_weakForm_time_integrable (fun t => (u t : VelocityL2 d)) φ
    (solenoidal_weak_continuousOn_inclusion hu) hφ

/-- Altering a path only at negative times leaves its weak Euler residual
unchanged. This makes the real-time extension convention explicit. -/
theorem weakEulerResidual_congr_nonnegative {d : ℕ} (u₀ : SolenoidalL2 d)
    {u v : ℝ → SolenoidalL2 d}
    (huv : ∀ t : ℝ, 0 ≤ t → u t = v t)
    (φ : ℝ → Torus d → SpatialVector d) :
    weakEulerResidual u₀ u φ = weakEulerResidual u₀ v φ := by
  unfold weakEulerResidual
  congr 1
  apply setIntegral_congr_fun measurableSet_Ici
  intro t ht
  dsimp only
  rw [huv t ht]

/-- The real-path representation is invariant under arbitrary choices of
negative-time values, for both weak continuity and the weak equation. -/
theorem isWeakEulerSolution_congr_nonnegative {d : ℕ} (u₀ : SolenoidalL2 d)
    {u v : ℝ → SolenoidalL2 d}
    (huv : ∀ t : ℝ, 0 ≤ t → u t = v t) :
    IsWeakEulerSolution u₀ u ↔ IsWeakEulerSolution u₀ v := by
  constructor
  · intro hu
    refine ⟨hu.weakly_continuous.congr ?_, ?_⟩
    · intro t ht
      dsimp only
      rw [huv t ht]
    · intro φ hφ
      rw [← weakEulerResidual_congr_nonnegative u₀ huv φ]
      exact hu.equation φ hφ
  · intro hv
    refine ⟨hv.weakly_continuous.congr ?_, ?_⟩
    · intro t ht
      dsimp only
      rw [huv t ht]
    · intro φ hφ
      rw [weakEulerResidual_congr_nonnegative u₀ huv φ]
      exact hv.equation φ hφ

/-- The full source existence target, kept as a transparent proposition
until its Galerkin, smoothing, oscillation and convergence proof is complete.
-/
def GlobalAdmissibleEulerExistence : Prop :=
  ∀ d : ℕ, 1 < d → ∀ u₀ : SolenoidalL2 d,
    ∃ u : ℝ → SolenoidalL2 d, IsAdmissibleWeakEulerSolution u₀ u

end AdmissibleEuler

module

public import AdmissibleEuler.WeakEuler
public import AdmissibleEuler.MeasurePairing

/-!
# Measure-valued subsolutions and their every-time energy bound

This module states Definition 2 using the actual solenoidal velocity space,
finite signed matrix measures and continuous-test measure pairings. The
generalized-energy assumption, explicit initial trace, weak continuity,
symmetry, weak measurability, distributional equation, positive defect and
trace bound are all retained. Positivity and the trace bound are a.e. in time;
the initial trace and symmetry have their source pointwise meanings.

The energy theorem specializes the previously checked measure argument to
this real source space. It does not need the weak equation or moment time
measurability. Well-posedness of the time-dependent moment term is a separate
analytical obligation; it is not inserted as an extra subsolution hypothesis.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped BigOperators

/-- The source subsolution residual. The moment contraction uses genuine
signed-measure integrals of the continuous spatial derivative entries. -/
def subsolutionResidual {d : ℕ} (u₀ : SolenoidalL2 d)
    (v : ℝ → SolenoidalL2 d) (V : ℝ → MatrixSignedMeasure d)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) : ℝ :=
  (∫ t in Set.Ici (0 : ℝ),
    (∫ x : Torus d, inner ℝ ((v t : VelocityL2 d) x)
      (timeDerivative φ t x) ∂torusVolume d) +
    matrixMeasurePairing (V t)
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))) +
    ∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d

/-- Definition 2 at the recorded manuscript baseline. No density or
smoothness condition is imposed on the moment measures. -/
structure IsSubsolution {d : ℕ} (u₀ : SolenoidalL2 d) (E : ℝ)
    (v : ℝ → SolenoidalL2 d) (V : ℝ → MatrixSignedMeasure d) : Prop where
  initial_energy_le : kineticEnergy (u₀ : VelocityL2 d) ≤ E
  weakly_continuous :
    ContinuousOn (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)) (Set.Ici (0 : ℝ))
  initial_eq : v 0 = u₀
  symmetric : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin d, V t i j = V t j i
  weakly_measurable : IsWeaklyMeasurableMoment V
  equation : ∀ (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ),
    subsolutionResidual u₀ v V φ hφ.1 = 0
  positive_defect : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
    IsPosSemidefMeasure (V t - velocityMoment (v t : VelocityL2 d))
  trace_bound : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
    (1 / 2 : ℝ) * (∑ i : Fin d, V t i i Set.univ) ≤ E

/-- Lemma 2's every-time kinetic-energy bound, specialized to the actual
subsolution and source solenoidal Hilbert space, including time zero. -/
theorem IsSubsolution.kineticEnergy_le {d : ℕ} {u₀ : SolenoidalL2 d} {E : ℝ}
    {v : ℝ → SolenoidalL2 d} {V : ℝ → MatrixSignedMeasure d}
    (h : IsSubsolution u₀ E v V) :
    ∀ t : ℝ, 0 ≤ t → kineticEnergy (v t : VelocityL2 d) ≤ E := by
  exact kineticEnergy_le_all_times_of_measure_defect
    (solenoidal_weak_continuousOn_inclusion h.weakly_continuous)
    h.positive_defect h.trace_bound

end AdmissibleEuler

module

public import AdmissibleEuler.TorusEnergy
public import AdmissibleEuler.AllTimeBound

/-!
# Every-time energy bound for the actual torus L² space

This applies the abstract time-extension argument to the spatial space and
energy used in the paper. The almost-everywhere bound remains an explicit
hypothesis; deriving it from a positive measure-valued subsolution defect is
not part of this module.
-/

public section

namespace AdmissibleEuler

open MeasureTheory Filter

/-- Weak continuity extends the actual torus kinetic-energy bound to every
nonnegative time, including the initial endpoint. -/
theorem kineticEnergy_le_of_ae_le_of_weak_continuousOn
    {d : ℕ} {u : ℝ → VelocityL2 d} {C : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t)) (Set.Ici 0))
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), kineticEnergy (u t) ≤ C) :
    ∀ t : ℝ, 0 ≤ t → kineticEnergy (u t) ≤ C := by
  exact AllTimeBound.energy_le_of_ae_le_of_weak_continuousOn_Ici hu hae

/-- The same conclusion expressed through the paper's spatial integral. -/
theorem kineticEnergy_integral_le_of_ae_le_of_weak_continuousOn
    {d : ℕ} {u : ℝ → VelocityL2 d} {C : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t)) (Set.Ici 0))
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), kineticEnergy (u t) ≤ C) :
    ∀ t : ℝ, 0 ≤ t →
      (1 / 2 : ℝ) * ∫ x : Torus d, ‖u t x‖ ^ 2 ∂torusVolume d ≤ C := by
  intro t ht
  rw [← kineticEnergy_eq_integral]
  exact kineticEnergy_le_of_ae_le_of_weak_continuousOn hu hae t ht

end AdmissibleEuler

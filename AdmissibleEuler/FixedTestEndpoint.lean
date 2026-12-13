module

public import AdmissibleEuler.AdmissibleSubsolution

/-!
# Actual endpoint identities against fixed smooth spatial tests

For every admissible weak Euler solution, its pairing against a fixed
smooth divergence-free spatial field satisfies the integrated Euler
identity at every nonnegative time, including zero. The quadratic time
integrand is genuinely integrable on each finite source interval.

The weighted embedding is used only to invoke the proved scalar weak
equation and primitive theorem. Weak continuity makes the original
solution's scalar pairing continuous, so equality almost everywhere with
that primitive gives equality at every time. The quadratic time integral
is then transferred from the weighted representative to the actual
solution path.

This is a fixed-test prerequisite for the source weak-strong uniqueness
statement. It introduces no norm continuity, time derivative of weak
kinetic energy, or exceptional set of allowed endpoints.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped ContDiff Interval

variable {d : ℕ}

/-- The actual quadratic pairing of an admissible solution with the
derivative of a fixed smooth spatial test is interval-integrable on every
finite nonnegative time interval. Divergence freedom of the test is not
needed for this integrability assertion. -/
theorem IsAdmissibleWeakEulerSolution.fixed_quadratic_pairing_intervalIntegrable
    {u₀ : SolenoidalL2 d} {u : ℝ → SolenoidalL2 d}
    (hu : IsAdmissibleWeakEulerSolution u₀ u)
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable
      (fun t => ∫ x : Torus d, inner ℝ ((u t : VelocityL2 d) x)
        (spatialDerivative g x ((u t : VelocityL2 d) x)) ∂torusVolume d)
      volume 0 T := by
  let U : WeightedVelocityL2 d := hu.isSubsolution.weightedVelocity
  have hUeq : (U : ℝ → VelocityL2 d) =ᵐ[volume.restrict (Ici (0 : ℝ))]
      (fun t => (u t : VelocityL2 d)) :=
    hu.isSubsolution.weightedVelocity_coeFn_ae_Ici
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
  have hquad := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
    (AdmissibleEuler.fixed_quadratic_pairing_intervalIntegrable U g hg hT)
  apply hquad.congr
  have hUeqT := ae_restrict_of_ae_restrict_of_subset
    (show Icc (0 : ℝ) T ⊆ Ici (0 : ℝ) from fun _ ht => ht.1) hUeq
  filter_upwards [hUeqT] with t ht
  rw [ht]

/-- The integrated weak Euler equation against a fixed smooth
divergence-free spatial test, expressed using the actual ambient Hilbert
pairing and the original solution at every nonnegative endpoint. -/
theorem IsAdmissibleWeakEulerSolution.fixed_test_pairing_endpoint
    {u₀ : SolenoidalL2 d} {u : ℝ → SolenoidalL2 d}
    (hu : IsAdmissibleWeakEulerSolution u₀ u)
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (hdiv : ∀ x : Torus d, spatialDivergence g x = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    inner ℝ (u t : VelocityL2 d)
        (continuousFieldL2 g (continuous_of_contDiff_torusLift g hg)) =
      inner ℝ (u₀ : VelocityL2 d)
          (continuousFieldL2 g (continuous_of_contDiff_torusLift g hg)) +
        ∫ s in (0 : ℝ)..t, ∫ x : Torus d,
          inner ℝ ((u s : VelocityL2 d) x)
            (spatialDerivative g x ((u s : VelocityL2 d) x)) ∂torusVolume d := by
  let U : WeightedVelocityL2 d := hu.isSubsolution.weightedVelocity
  have hUeq : (U : ℝ → VelocityL2 d) =ᵐ[volume.restrict (Ici (0 : ℝ))]
      (fun s => (u s : VelocityL2 d)) :=
    hu.isSubsolution.weightedVelocity_coeFn_ae_Ici
  have hEquation : ∀ φ : ℝ → Torus d → SpatialVector d, IsDivergenceFreeTest φ →
      ambientEulerResidual (u₀ : VelocityL2 d) (U : ℝ → VelocityL2 d) φ = 0 := by
    intro φ hφ
    rw [ambientEulerResidual_congr_ae (u₀ : VelocityL2 d) hUeq φ,
      ← weakEulerResidual_eq_ambient u₀ u φ]
    exact hu.equation φ hφ
  have hweighted := weightedEuler_pairing_eq_primitive_ae
    (u₀ : VelocityL2 d) U hEquation g hg hdiv
  have hpair :
      (fun s => inner ℝ (u s : VelocityL2 d)
        (continuousFieldL2 g (continuous_of_contDiff_torusLift g hg)))
        =ᵐ[volume.restrict (Ici (0 : ℝ))] eulerPairingPrimitive (u₀ : VelocityL2 d) U g := by
    filter_upwards [hweighted, hUeq] with s hpair hs
    rw [hs] at hpair
    rw [inner_continuousFieldL2_eq_integral]
    exact hpair
  have hcontinuous : ContinuousOn
      (fun s => inner ℝ (u s : VelocityL2 d)
        (continuousFieldL2 g (continuous_of_contDiff_torusLift g hg)))
      (Ici (0 : ℝ)) := by
    simpa only [real_inner_comm] using
      (AllTimeBound.pairings_continuousOn_of_weak_continuousOn
        (solenoidal_weak_continuousOn_inclusion hu.weakly_continuous)
        (continuousFieldL2 g (continuous_of_contDiff_torusLift g hg)))
  have hendpoint := WeakPath.eq_on_Ici_of_continuousOn_of_ae_eq hcontinuous
    (eulerPairingPrimitive_continuousOn (u₀ : VelocityL2 d) U g hg) hpair t ht
  have hquadIntegral :
      (∫ s in (0 : ℝ)..t, ∫ x : Torus d,
        inner ℝ (U s x) (spatialDerivative g x (U s x)) ∂torusVolume d) =
      ∫ s in (0 : ℝ)..t, ∫ x : Torus d,
        inner ℝ ((u s : VelocityL2 d) x)
          (spatialDerivative g x ((u s : VelocityL2 d) x)) ∂torusVolume d := by
    simp only [intervalIntegral.integral_of_le ht]
    apply integral_congr_ae
    have hUeqt := ae_restrict_of_ae_restrict_of_subset
      (show Ioc (0 : ℝ) t ⊆ Ici (0 : ℝ) from fun _ hs => hs.1.le) hUeq
    filter_upwards [hUeqt] with s hs
    rw [hs]
  rw [eulerPairingPrimitive, hquadIntegral] at hendpoint
  rw [inner_continuousFieldL2_eq_integral (u₀ : VelocityL2 d) g
    (continuous_of_contDiff_torusLift g hg)]
  exact hendpoint

/-- Literal spatial-integral form of the fixed-test endpoint identity.
The initial term is the prescribed datum, and the same original solution
occurs in both the endpoint pairing and the quadratic time integral. -/
theorem IsAdmissibleWeakEulerSolution.fixed_test_endpoint
    {u₀ : SolenoidalL2 d} {u : ℝ → SolenoidalL2 d}
    (hu : IsAdmissibleWeakEulerSolution u₀ u)
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (hdiv : ∀ x : Torus d, spatialDivergence g x = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x : Torus d, inner ℝ ((u t : VelocityL2 d) x) (g x) ∂torusVolume d) =
      (∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (g x) ∂torusVolume d) +
        ∫ s in (0 : ℝ)..t, ∫ x : Torus d,
          inner ℝ ((u s : VelocityL2 d) x)
            (spatialDerivative g x ((u s : VelocityL2 d) x)) ∂torusVolume d := by
  simpa only [inner_continuousFieldL2_eq_integral] using
    hu.fixed_test_pairing_endpoint g hg hdiv ht

end AdmissibleEuler

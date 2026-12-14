module

public import AdmissibleEuler.GalerkinVelocityLimit
public import AdmissibleEuler.WeightedMomentTightness

/-!
# One subsequence for the actual Galerkin velocity and moments

This combines the two compactness constructions in source Lemma 1 without
changing witnesses. The weighted positive directional moments are extracted
along the already selected velocity subsequence. Composing the two strictly
increasing index maps preserves every velocity convergence statement and
gives all positive moment limits along the same final sequence.

The result retains the actual initial datum and every-time energy bound.
It does not yet disintegrate the space-time measures or prove the matrix
defect positivity and full test equation required for a subsolution. The
individual directional mass bounds are compactness bounds; the exact summed
trace budget must be passed separately before disintegration.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

/-- One actual velocity, one common index subsequence, and all positive
space-time polarization limits are constructed from the same initial datum.
No compactness, measurability, or convergence premise is added to the datum.
-/
theorem exists_common_galerkin_velocity_and_moment_limits
    {d : ℕ} (u₀ : SolenoidalL2 d) :
    ∃ (v : ℝ → SolenoidalL2 d) (φ : ℕ → ℕ)
      (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)),
      StrictMono φ ∧
      Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)) ∧
      v 0 = u₀ ∧
      (∀ t, kineticEnergy (v t : VelocityL2 d) ≤ kineticEnergy (u₀ : VelocityL2 d)) ∧
      (∀ (g : SolenoidalL2 d) (K : Set ℝ), IsCompact K →
        TendstoUniformlyOn (fun n t => ⟪galerkinVelocity d (φ n) u₀ t, g⟫_ℝ)
          (fun t => ⟪v t, g⟫_ℝ) atTop K) ∧
      (∀ t, Tendsto (fun n =>
        toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d (φ n) u₀ t)) atTop
          (𝓝 (toWeakSpace ℝ (SolenoidalL2 d) (v t)))) ∧
      (∀ i, ((ν i).mass : ℝ) ≤
        2 * kineticEnergy (u₀ : VelocityL2 d) * ‖spatialPolarizationDirection i‖ ^ 2) ∧
      ∀ i, Tendsto (fun n => galerkinDirectionalMoment d (φ n) u₀
        (spatialPolarizationDirection i)) atTop (𝓝 (ν i)) := by
  obtain ⟨v, η, hη, hvcont, hvzero, hvenergy, hvscalar, hvweak⟩ :=
    exists_galerkin_velocity_limit u₀
  obtain ⟨ν, hνmass, ψ, hψ, hνlim⟩ := exists_common_subsequence_galerkinMoments d u₀ η
  refine ⟨v, η ∘ ψ, ν, hη.comp hψ, hvcont, hvzero, hvenergy, ?_, ?_, hνmass, ?_⟩
  · intro g K hK
    exact (hvscalar g K hK).seq_tendstoUniformlyOn ψ hψ.tendsto_atTop
  · intro t
    exact (hvweak t).comp hψ.tendsto_atTop
  · exact hνlim

end AdmissibleEuler

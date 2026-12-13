module

public import AdmissibleEuler.GalerkinTrajectories
public import AdmissibleEuler.HilbertPathLimit

/-!
# The actual common Galerkin velocity limit

This supplies the velocity part of source Lemma 1 from the actual Fourier
Galerkin trajectories. All compactness inputs are derived: the same energy
bound, a countable dense family of actual finite Fourier tests, their uniform
time-Lipschitz estimates, and convergence of the projected initial values.

The result includes one common subsequence, weak continuity, the actual
initial value, and the original energy bound at every time. The moment
family, its positive defect, and the full source weak equation are still
separate obligations; this result alone is not source Lemma 1.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open Set Filter
open scoped Topology InnerProductSpace NNReal

/-- The constructed Galerkin sequence has an actual weakly continuous
subsequential velocity limit with the prescribed datum and exact energy
ceiling. The same subsequence converges against every H test, uniformly on
every compact time set. -/
theorem exists_galerkin_velocity_limit {d : ℕ} (u₀ : SolenoidalL2 d) :
    ∃ (v : ℝ → SolenoidalL2 d) (φ : ℕ → ℕ), StrictMono φ ∧
      Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)) ∧
      v 0 = u₀ ∧
      (∀ t, kineticEnergy (v t : VelocityL2 d) ≤ kineticEnergy (u₀ : VelocityL2 d)) ∧
      (∀ (g : SolenoidalL2 d) (K : Set ℝ), IsCompact K →
        TendstoUniformlyOn (fun n t => ⟪galerkinVelocity d (φ n) u₀ t, g⟫_ℝ)
          (fun t => ⟪v t, g⟫_ℝ) atTop K) ∧
      ∀ t, Tendsto (fun n =>
        toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d (φ n) u₀ t)) atTop
          (𝓝 (toWeakSpace ℝ (SolenoidalL2 d) (v t))) := by
  classical
  have hLip (i : ℕ) : ∃ L : ℝ≥0, ∀ N : ℕ,
      LipschitzWith L (fun t => ⟪galerkinVelocity d N u₀ t, galerkinDenseTests d i⟫_ℝ) :=
    galerkinPairing_uniform_lipschitz u₀ (galerkinDenseTests d i)
      (galerkinDenseTests_mem d i)
  choose L hL using hLip
  obtain ⟨v, φ, hφ, hvcont, hvnorm, hvlim, hvweak⟩ :=
    WeakPath.exists_common_subsequence_weakly_continuous_limit
      (fun N => galerkinVelocity d N u₀) (fun N => galerkinVelocity_continuous d N u₀)
      (galerkinDenseTests d) (galerkinDenseTests_denseRange d) ‖u₀‖
      (fun N t => galerkinVelocity_norm_le d N u₀ t) L hL
  have hvzero : v 0 = u₀ := by
    apply WeakPath.initial_value_of_pairing_limits
      (fun n => galerkinVelocity d (φ n) u₀) v 0 u₀
    · simpa only [galerkinVelocity_zero, Function.comp_def] using
        (galerkinProjection_tendsto u₀).comp hφ.tendsto_atTop
    · intro g
      exact (hvlim g {0} isCompact_singleton).tendsto_at (mem_singleton 0)
  have hvenergy (t : ℝ) :
      kineticEnergy (v t : VelocityL2 d) ≤ kineticEnergy (u₀ : VelocityL2 d) := by
    change (1 / 2 : ℝ) * ‖v t‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hvnorm t)) (by norm_num)
  exact ⟨v, φ, hφ, hvcont, hvzero, hvenergy, hvlim, hvweak⟩

end AdmissibleEuler

module

public import AdmissibleEuler.GeometricIteration
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Closed constraints on the same weighted L² limit

Convergence in the actual weighted L² space supplies an almost-everywhere
pointwise convergent subsequence with values in the spatial velocity Hilbert
space. Closed constraints therefore pass to the same ambient weighted limit.
The strictly positive time weight translates the conclusion to ordinary
Lebesgue-a.e. nonnegative time.

For source subsolution paths, the preserved closed set is the intersection
of the genuine solenoidal subspace and the kinetic-energy sublevel. Thus the
weighted limit is solenoidal and satisfies the energy ceiling almost
everywhere. These statements concern its existing L² representative; they
do not select or assume a weakly continuous representative, or prescribe
its initial value.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped MeasureTheory Topology

/-- A fixed norm-closed constraint on the spatial velocity is preserved
almost everywhere by convergence in the actual weighted L² space. -/
theorem weightedL2_limit_mem_closed_ae {d : ℕ} {S : Set (VelocityL2 d)}
    (hS : IsClosed S) {v : ℕ → WeightedVelocityL2 d} {u : WeightedVelocityL2 d}
    (hv : Tendsto v atTop (𝓝 u))
    (hmem : ∀ q : ℕ, ∀ᵐ t ∂weightedTimeVolume, v q t ∈ S) :
    ∀ᵐ t ∂weightedTimeVolume, u t ∈ S := by
  obtain ⟨φ, _hφmono, hφ⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  filter_upwards [countable_iInter_mem.mpr hmem, hφ] with t ht hconv
  exact hS.mem_of_tendsto hconv
    (Filter.Eventually.of_forall fun q => Set.mem_iInter.mp ht (φ q))

/-- The closed-constraint conclusion holds for ordinary Lebesgue-a.e.
nonnegative time, with the hypotheses stated for that same source measure.
-/
theorem weightedL2_limit_mem_closed_ae_Ici {d : ℕ} {S : Set (VelocityL2 d)}
    (hS : IsClosed S) {v : ℕ → WeightedVelocityL2 d} {u : WeightedVelocityL2 d}
    (hv : Tendsto v atTop (𝓝 u))
    (hmem : ∀ q : ℕ, ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), v q t ∈ S) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t ∈ S := by
  apply weightedTimeVolume_ae_iff.mp
  apply weightedL2_limit_mem_closed_ae hS hv
  intro q
  exact weightedTimeVolume_ae_iff.mpr (hmem q)

/-- Solenoidality and a kinetic-energy ceiling form an actual closed set
in the norm topology of the spatial velocity Hilbert space. -/
theorem isClosed_solenoidal_energy_sublevel (d : ℕ) (E : ℝ) :
    IsClosed {w : VelocityL2 d | w ∈ solenoidalSubspace d ∧ kineticEnergy w ≤ E} := by
  have henergy : Continuous (fun w : VelocityL2 d => kineticEnergy w) :=
    continuous_const.mul (continuous_norm.pow 2)
  exact (solenoidalSubspace_isClosed d).inter (isClosed_Iic.preimage henergy)

/-- The canonical weighted class of a source subsolution represents its
actual velocity path for ordinary Lebesgue-a.e. nonnegative time. -/
theorem IsSubsolution.weightedVelocity_coeFn_ae_Ici {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V) :
    (h.weightedVelocity : ℝ → VelocityL2 d) =ᵐ[volume.restrict (Ici (0 : ℝ))]
      (fun t => (v t : VelocityL2 d)) := by
  exact weightedPathL2_coeFn_ae_Ici (fun t => (v t : VelocityL2 d))
    (memLp_weightedTimeVolume_of_bound (fun t => (v t : VelocityL2 d))
      (solenoidal_weak_continuousOn_inclusion h.weakly_continuous)
      h.kineticEnergy_le)

/-- An actual subsolution's weighted representative satisfies both source
constraints simultaneously a.e.; the energy bound itself was derived at
every nonnegative time before passing to the representative. -/
theorem IsSubsolution.weightedVelocity_constraints_ae {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      h.weightedVelocity t ∈ solenoidalSubspace d ∧
        kineticEnergy (h.weightedVelocity t) ≤ E := by
  filter_upwards [h.weightedVelocity_coeFn_ae_Ici, ae_restrict_mem measurableSet_Ici]
    with t ht ht0
  rw [ht]
  exact ⟨(v t).property, h.kineticEnergy_le t ht0⟩

/-- A weighted limit of actual source subsolutions belongs to the genuine
solenoidal spatial subspace and satisfies the energy ceiling for ordinary
Lebesgue-a.e. nonnegative time. Both properties concern the same ambient
limit class; no representative continuity or initial trace is assumed. -/
theorem subsolution_weighted_limit_constraints_ae {d : ℕ}
    (u₀ : SolenoidalL2 d) (E : ℝ) (v : ℕ → ℝ → SolenoidalL2 d)
    (V : ℕ → ℝ → MatrixSignedMeasure d)
    (hsub : ∀ q : ℕ, IsSubsolution u₀ E (v q) (V q))
    (u : WeightedVelocityL2 d)
    (hu : Tendsto (fun q => (hsub q).weightedVelocity) atTop (𝓝 u)) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      u t ∈ solenoidalSubspace d ∧ kineticEnergy (u t) ≤ E := by
  exact weightedL2_limit_mem_closed_ae_Ici (isClosed_solenoidal_energy_sublevel d E)
    hu (fun q => (hsub q).weightedVelocity_constraints_ae)

end AdmissibleEuler

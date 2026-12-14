module

public import AdmissibleEuler.SmoothSolenoidal
public import AdmissibleEuler.WeakRepresentative
public import AdmissibleEuler.FixedTestPairings
public import AdmissibleEuler.WeakLimitEquation
public import AdmissibleEuler.SolenoidalTopology
import Mathlib.Tactic.Linarith

/-!
# The admissible H-valued representative of the actual weighted Euler limit

The weighted limit already satisfies the distributional Euler equation,
belongs to the actual solenoidal subspace almost everywhere, and obeys the
initial-energy ceiling almost everywhere. Orthogonal projection first gives
an everywhere H-valued path in the same almost-everywhere class. For each
element of the genuine dense smooth-solenoidal submodule, the scalar
primitive supplied by the weak equation gives a continuous pairing with
the prescribed initial value.

The proved bounded-functional reconstruction then gives one weakly
continuous H-valued path with that initial value. Its equation and energy
bound are transported through the same almost-everywhere equality, and
weak lower semicontinuity supplies the energy bound at every nonnegative
time. No density, continuity, representative, or initial-trace assertion
is added as a hypothesis. The final specialization derives all three
weighted-limit inputs from the existing subsolution-sequence theorems.

This completes the representative step conditional on the actual sequence
and its convergence. It does not construct the Galerkin subsolution or
the perturbative iteration used to obtain that sequence.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped Topology ContDiff

/-- The actual weighted Euler limit has an admissible representative in H
with the prescribed initial value. Density of the smooth test submodule,
continuous scalar representatives, and weak continuity of the resulting
path are derived, rather than supplied as additional hypotheses. -/
theorem weightedEuler_exists_admissible_representative {d : ℕ}
    (u₀ : SolenoidalL2 d) (U : WeightedVelocityL2 d)
    (hH : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), U t ∈ solenoidalSubspace d)
    (hEnergy : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      kineticEnergy (U t) ≤ kineticEnergy (u₀ : VelocityL2 d))
    (hEquation : ∀ φ : ℝ → Torus d → SpatialVector d, IsDivergenceFreeTest φ →
      ambientEulerResidual (u₀ : VelocityL2 d) (U : ℝ → VelocityL2 d) φ = 0) :
    ∃ v : ℝ → SolenoidalL2 d,
      IsAdmissibleWeakEulerSolution u₀ v ∧ v 0 = u₀ ∧
      (fun t => (v t : VelocityL2 d)) =ᵐ[volume.restrict (Ici (0 : ℝ))]
        (U : ℝ → VelocityL2 d) := by
  classical
  let uH : ℝ → SolenoidalL2 d := fun t => solenoidalProjection d (U t)
  have hProjection : (fun t => (uH t : VelocityL2 d))
      =ᵐ[volume.restrict (Ici (0 : ℝ))] (U : ℝ → VelocityL2 d) := by
    filter_upwards [hH] with t ht
    change (solenoidalProjection d (U t) : VelocityL2 d) = U t
    exact congrArg (fun z : SolenoidalL2 d => (z : VelocityL2 d))
      (solenoidalProjection_coe (⟨U t, ht⟩ : SolenoidalL2 d))
  let M : ℝ := Real.sqrt (2 * kineticEnergy (u₀ : VelocityL2 d))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 = 2 * kineticEnergy (u₀ : VelocityL2 d) :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (kineticEnergy_nonneg (u₀ : VelocityL2 d)))
  have huHBound : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ‖uH t‖ ≤ M := by
    filter_upwards [hProjection, hEnergy] with t ht hEt
    change (uH t : VelocityL2 d) = U t at ht
    change ‖(uH t : VelocityL2 d)‖ ≤ M
    rw [ht]
    apply (sq_le_sq₀ (norm_nonneg (U t)) hM).mp
    rw [hMsq]
    change (1 / 2 : ℝ) * ‖U t‖ ^ 2 ≤ kineticEnergy (u₀ : VelocityL2 d) at hEt
    linarith
  let S : Submodule ℝ (SolenoidalL2 d) := smoothSolenoidalSubmodule d
  have hDense : Dense (S : Set (SolenoidalL2 d)) := smoothSolenoidalSubmodule_dense d
  have hRepresentatives : ∀ z : S,
      ∃ (g : Torus d → SpatialVector d)
        (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x))),
        (∀ y : Torus d, spatialDivergence g y = 0) ∧
          continuousFieldL2 g (continuous_of_contDiff_torusLift g hg) =
            ((z : SolenoidalL2 d) : VelocityL2 d) := by
    intro z
    exact z.property
  choose g hg hdiv hRepresentative using hRepresentatives
  let F : S → ℝ → ℝ := fun z => eulerPairingPrimitive (u₀ : VelocityL2 d) U (g z)
  have hF (z : S) : ContinuousOn (F z) (Ici (0 : ℝ)) :=
    eulerPairingPrimitive_continuousOn (u₀ : VelocityL2 d) U (g z) (hg z)
  have hFAE (z : S) : F z =ᵐ[volume.restrict (Ici (0 : ℝ))]
      (fun t => inner ℝ (uH t) (z : SolenoidalL2 d)) := by
    have hPrimitive : F z =ᵐ[volume.restrict (Ici (0 : ℝ))]
        (fun t => ∫ x : Torus d, inner ℝ (U t x) (g z x) ∂torusVolume d) :=
      (weightedEuler_pairing_eq_primitive_ae (u₀ : VelocityL2 d) U
        hEquation (g z) (hg z) (hdiv z)).symm
    filter_upwards [hPrimitive, hProjection] with t hpt ht
    change (uH t : VelocityL2 d) = U t at ht
    calc
      F z t = ∫ x : Torus d, inner ℝ (U t x) (g z x) ∂torusVolume d := hpt
      _ = inner ℝ (U t)
          (continuousFieldL2 (g z) (continuous_of_contDiff_torusLift (g z) (hg z))) :=
        (inner_continuousFieldL2_eq_integral (U t) (g z)
          (continuous_of_contDiff_torusLift (g z) (hg z))).symm
      _ = inner ℝ (uH t) (z : SolenoidalL2 d) := by
        change inner ℝ (U t)
            (continuousFieldL2 (g z) (continuous_of_contDiff_torusLift (g z) (hg z))) =
          inner ℝ (uH t : VelocityL2 d) ((z : SolenoidalL2 d) : VelocityL2 d)
        rw [hRepresentative z, ht]
  have hFzero (z : S) : F z 0 = inner ℝ u₀ (z : SolenoidalL2 d) := by
    change eulerPairingPrimitive (u₀ : VelocityL2 d) U (g z) 0 = _
    simp only [eulerPairingPrimitive, intervalIntegral.integral_same, add_zero]
    change (∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (g z x)
        ∂torusVolume d) =
      inner ℝ (u₀ : VelocityL2 d) ((z : SolenoidalL2 d) : VelocityL2 d)
    rw [← hRepresentative z]
    exact (inner_continuousFieldL2_eq_integral (u₀ : VelocityL2 d) (g z)
      (continuous_of_contDiff_torusLift (g z) (hg z))).symm
  obtain ⟨v, hvContinuous, _hvNorm, _hvPair, hvAE, hvZero⟩ :=
    WeakPath.exists_weakly_continuous_representative_with_initial
      S hDense uH F hM huHBound hF hFAE u₀ hFzero
  have hvU : (fun t => (v t : VelocityL2 d))
      =ᵐ[volume.restrict (Ici (0 : ℝ))] (U : ℝ → VelocityL2 d) := by
    filter_upwards [hvAE, hProjection] with t ht hproj
    exact (congrArg (fun z : SolenoidalL2 d => (z : VelocityL2 d)) ht).trans hproj
  have hvEnergyAE : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      kineticEnergy (v t : VelocityL2 d) ≤ kineticEnergy (u₀ : VelocityL2 d) := by
    filter_upwards [hvU, hEnergy] with t ht hEt
    change (v t : VelocityL2 d) = U t at ht
    rw [ht]
    exact hEt
  have hvEnergy : ∀ t : ℝ, 0 ≤ t →
      kineticEnergy (v t : VelocityL2 d) ≤ kineticEnergy (u₀ : VelocityL2 d) :=
    kineticEnergy_le_of_ae_le_of_weak_continuousOn
      (solenoidal_weak_continuousOn_inclusion hvContinuous) hvEnergyAE
  have hvWeak : IsWeakEulerSolution u₀ v := by
    refine ⟨hvContinuous, ?_⟩
    intro φ hφ
    rw [weakEulerResidual_eq_ambient u₀ v φ,
      ambientEulerResidual_congr_ae (u₀ : VelocityL2 d) hvU φ]
    exact hEquation φ hφ
  exact ⟨v, { toIsWeakEulerSolution := hvWeak, energy_le := hvEnergy }, hvZero, hvU⟩

/-- The reconstructed admissible path represents exactly the original
weighted L² element. Its weighted integrability is derived from its proved
weak continuity and every-time energy bound. -/
theorem IsAdmissibleWeakEulerSolution.weightedPathL2_eq_of_ae_eq {d : ℕ}
    {u₀ : SolenoidalL2 d} {v : ℝ → SolenoidalL2 d}
    (hv : IsAdmissibleWeakEulerSolution u₀ v) (U : WeightedVelocityL2 d)
    (hvU : (fun t => (v t : VelocityL2 d))
      =ᵐ[volume.restrict (Ici (0 : ℝ))] (U : ℝ → VelocityL2 d)) :
    weightedPathL2 (fun t => (v t : VelocityL2 d))
      (memLp_weightedTimeVolume_of_bound (fun t => (v t : VelocityL2 d))
        (solenoidal_weak_continuousOn_inclusion hv.weakly_continuous) hv.energy_le) = U := by
  apply Lp.ext
  exact (weightedPathL2_coeFn_ae (fun t => (v t : VelocityL2 d)) _).trans
    (weightedTimeVolume_ae_iff.mpr hvU)

/-- A sequence of actual source subsolutions with the initial-energy
ceiling, converging in the actual weighted space and with vanishing
deficits, yields an admissible weak solution representing that same limit.
The equation, a.e. solenoidality, a.e. energy bound, density, weak continuity
and initial trace are all proved from these sequence hypotheses. -/
theorem subsolution_weighted_limit_admissible_representative {d : ℕ}
    (u₀ : SolenoidalL2 d) (v : ℕ → ℝ → SolenoidalL2 d)
    (V : ℕ → ℝ → MatrixSignedMeasure d)
    (hsub : ∀ q : ℕ, IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) (v q) (V q))
    (U : WeightedVelocityL2 d)
    (hU : Tendsto (fun q => (hsub q).weightedVelocity) atTop (𝓝 U))
    (hD : Tendsto (fun q : ℕ => energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
      (fun t => (v q t : VelocityL2 d))) atTop (𝓝 0)) :
    ∃ u : ℝ → SolenoidalL2 d,
      IsAdmissibleWeakEulerSolution u₀ u ∧ u 0 = u₀ ∧
      (fun t => (u t : VelocityL2 d)) =ᵐ[volume.restrict (Ici (0 : ℝ))]
        (U : ℝ → VelocityL2 d) := by
  have hConstraints := subsolution_weighted_limit_constraints_ae u₀
    (kineticEnergy (u₀ : VelocityL2 d)) v V hsub U hU
  apply weightedEuler_exists_admissible_representative u₀ U
  · exact hConstraints.mono fun _ ht => ht.1
  · exact hConstraints.mono fun _ ht => ht.2
  · exact subsolution_weighted_limit_weakEquation u₀
      (kineticEnergy (u₀ : VelocityL2 d)) v V hsub U hU hD

end AdmissibleEuler

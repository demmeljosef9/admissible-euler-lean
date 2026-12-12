module

public import AdmissibleEuler.MomentTimeIntegrals
public import AdmissibleEuler.WeightedEnergy
public import AdmissibleEuler.MeasureDensityPairing
public import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Ring

/-!
# Vanishing of the time-integrated moment defect

The final existence proof bounds the error produced by the positive
measure-valued moment defect by the energy deficit. This module proves
that implication for the actual subsolutions and actual signed measures.
Integrability is established before estimating the time integral.

The supporting estimate uses a coordinate bound: if every continuous
derivative-entry test has uniform norm at most `C` on `[0,T]`, the final
constant is `2 * d² * C * exp T`. The manuscript uses the sharper operator
norm constant `2 * ‖∇φ‖∞ * exp T`. The explicit extra coordinate factor
does not affect the required convergence to zero. The test-dependent
cutoff and bounds are derived from smoothness and compact support in the
source-specialized result; they are not added as subsolution hypotheses.

The proof dominates the whole half-line integrand by the exponentially
weighted energy gap, using the zero test tail. It therefore keeps the
exact exponential deficit and does not assume unweighted integrability
of the energy gap over an infinite time interval.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ContinuousLinearMap Filter
open scoped BigOperators Topology

/-- A positive matrix measure pairs with a uniformly bounded matrix test
with the explicit coordinate constant `d²`. Each entry is controlled by
its genuine total variation and the positive trace measure. -/
theorem matrixMeasurePairing_norm_le_of_posSemidef {d : ℕ}
    (R : MatrixSignedMeasure d) (A : MatrixTestField d)
    (hR : IsPosSemidefMeasure R) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j : Fin d, ‖A i j‖ ≤ C) :
    ‖matrixMeasurePairing R A‖ ≤
      (d : ℝ) ^ 2 * C * (∑ k : Fin d, R k k Set.univ) := by
  have hentry (i j : Fin d) :
      ‖signedMeasurePairing (R i j) (A i j)‖ ≤
        C * (∑ k : Fin d, R k k Set.univ) := by
    calc
      ‖signedMeasurePairing (R i j) (A i j)‖ ≤
          ‖A i j‖ * (R i j).variation.real Set.univ :=
        signedMeasurePairing_norm_le _ _
      _ ≤ C * (∑ k : Fin d, R k k Set.univ) :=
        mul_le_mul (hA i j)
          (posSemidefMeasure_entry_variation_real_le_trace hR i j MeasurableSet.univ)
          measureReal_nonneg hC
  unfold matrixMeasurePairing
  calc
    ‖∑ i : Fin d, ∑ j : Fin d, signedMeasurePairing (R i j) (A i j)‖ ≤
        ∑ i : Fin d, ‖∑ j : Fin d, signedMeasurePairing (R i j) (A i j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖signedMeasurePairing (R i j) (A i j)‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d,
        C * (∑ k : Fin d, R k k Set.univ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (d : ℝ) ^ 2 * C * (∑ k : Fin d, R k k Set.univ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- The source half-trace ceiling bounds the full trace of the velocity
defect by twice the energy gap, with the exact source normalization. -/
theorem trace_velocityDefect_le_two_mul_energy_gap {d : ℕ}
    (u : VelocityL2 d) (V : MatrixSignedMeasure d) {E : ℝ}
    (htrace : (1 / 2 : ℝ) * (∑ i : Fin d, V i i Set.univ) ≤ E) :
    (∑ i : Fin d, (V - velocityMoment u) i i Set.univ) ≤
      2 * (E - kineticEnergy u) := by
  change (∑ i : Fin d, (V i i Set.univ - velocityMoment u i i Set.univ)) ≤ _
  rw [Finset.sum_sub_distrib, velocityMoment_trace_apply u MeasurableSet.univ,
    Measure.restrict_univ]
  have hformula := kineticEnergy_eq_integral u
  linarith

/-- The genuine measure defect pairing is the moment pairing minus the
ordinary Euler quadratic integral. -/
theorem matrixMeasurePairing_velocityDefect {d : ℕ} (u : VelocityL2 d)
    (V : MatrixSignedMeasure d)
    (A : Torus d → SpatialVector d →L[ℝ] SpatialVector d) (hA : Continuous A) :
    matrixMeasurePairing (V - velocityMoment u) (operatorTestField A hA) =
      matrixMeasurePairing V (operatorTestField A hA) -
        ∫ x : Torus d, inner ℝ (u x) (A x (u x)) ∂torusVolume d := by
  have hadd := matrixMeasurePairing_add_measure
    (V - velocityMoment u) (velocityMoment u) (operatorTestField A hA)
  rw [sub_add_cancel, matrixMeasurePairing_velocityMoment] at hadd
  linarith

/-- The actual scalar time-integrated defect error in the final existence
proof, for a fixed source smooth test. -/
def momentDefectTimeError {d : ℕ} (v : ℝ → VelocityL2 d)
    (V : ℝ → MatrixSignedMeasure d) (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsSmoothVectorTest φ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ),
    matrixMeasurePairing (V t - velocityMoment (v t))
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))

/-- The defect integrand is genuinely time-integrable: it is the
difference of the integrable moment and Euler quadratic terms. -/
theorem IsSubsolution.momentDefect_time_integrable {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    IntegrableOn (fun t =>
      matrixMeasurePairing (V t - velocityMoment (v t : VelocityL2 d))
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))))
      (Set.Ici (0 : ℝ)) := by
  have hdiff := (h.moment_time_integrable φ hφ).sub
    (euler_quadratic_time_integrable (fun t => (v t : VelocityL2 d)) φ
      (solenoidal_weak_continuousOn_inclusion h.weakly_continuous) hφ)
  refine hdiff.congr_fun ?_ measurableSet_Ici
  intro t _ht
  exact (matrixMeasurePairing_velocityDefect (v t : VelocityL2 d) (V t)
    (spatialDerivative (φ t))
    (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))).symm

/-- With an explicit derivative-entry bound and cutoff, the absolute
defect error is bounded by the exact deficit times `2 d² C exp T`.
The next theorem derives these test bounds from the source test class. -/
theorem IsSubsolution.momentDefectTimeError_bound {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ)
    (T C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin d,
      ‖operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)) i j‖ ≤ C)
    (hcutoff : ∀ t : ℝ, T ≤ t → ∀ x : Torus d, spatialDerivative (φ t) x = 0) :
    |momentDefectTimeError (fun t => (v t : VelocityL2 d)) V φ hφ| ≤
      (2 * (d : ℝ) ^ 2 * C) * Real.exp T *
        energyDeficit E (fun t => (v t : VelocityL2 d)) := by
  let A : ℝ → MatrixTestField d := fun t =>
    operatorTestField (spatialDerivative (φ t))
      (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))
  let R : ℝ → MatrixSignedMeasure d := fun t => V t - velocityMoment (v t : VelocityL2 d)
  let f : ℝ → ℝ := fun t => matrixMeasurePairing (R t) (A t)
  let K : ℝ := 2 * (d : ℝ) ^ 2 * C
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hC
  have hfi : IntegrableOn f (Set.Ici (0 : ℝ)) :=
    h.momentDefect_time_integrable φ hφ
  have hdomi : IntegrableOn
      (fun t => K * Real.exp T * (timeWeight t * (E - kineticEnergy (v t : VelocityL2 d))))
      (Set.Ici (0 : ℝ)) :=
    (energyDeficit_integrable_of_bound (fun t => (v t : VelocityL2 d))
      (solenoidal_weak_continuousOn_inclusion h.weakly_continuous)
      h.kineticEnergy_le).const_mul (K * Real.exp T)
  have hdom : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      ‖f t‖ ≤ K * Real.exp T *
        (timeWeight t * (E - kineticEnergy (v t : VelocityL2 d))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, h.positive_defect, h.trace_bound]
      with t ht hp htr
    have hgap : 0 ≤ E - kineticEnergy (v t : VelocityL2 d) :=
      sub_nonneg.mpr (h.kineticEnergy_le t ht)
    by_cases htT : t ≤ T
    · have hscale : 1 ≤ Real.exp T * timeWeight t := by
        rw [timeWeight, ← Real.exp_add]
        simpa only [Real.exp_zero] using
          (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ T + -t by linarith))
      have hgapweight : E - kineticEnergy (v t : VelocityL2 d) ≤
          Real.exp T * (timeWeight t * (E - kineticEnergy (v t : VelocityL2 d))) := by
        calc
          E - kineticEnergy (v t : VelocityL2 d) =
              1 * (E - kineticEnergy (v t : VelocityL2 d)) := by ring
          _ ≤ (Real.exp T * timeWeight t) * (E - kineticEnergy (v t : VelocityL2 d)) :=
            mul_le_mul_of_nonneg_right hscale hgap
          _ = Real.exp T * (timeWeight t * (E - kineticEnergy (v t : VelocityL2 d))) :=
            mul_assoc _ _ _
      calc
        ‖f t‖ ≤ (d : ℝ) ^ 2 * C * (∑ k : Fin d, R t k k Set.univ) :=
          matrixMeasurePairing_norm_le_of_posSemidef (R t) (A t) hp hC
            (hbound t ⟨ht, htT⟩)
        _ ≤ (d : ℝ) ^ 2 * C * (2 * (E - kineticEnergy (v t : VelocityL2 d))) :=
          mul_le_mul_of_nonneg_left
            (trace_velocityDefect_le_two_mul_energy_gap (v t : VelocityL2 d) (V t) htr)
            (mul_nonneg (sq_nonneg _) hC)
        _ = K * (E - kineticEnergy (v t : VelocityL2 d)) := by dsimp [K]; ring
        _ ≤ K * (Real.exp T * (timeWeight t * (E - kineticEnergy (v t : VelocityL2 d)))) :=
          mul_le_mul_of_nonneg_left hgapweight hK
        _ = K * Real.exp T * (timeWeight t * (E - kineticEnergy (v t : VelocityL2 d))) :=
          (mul_assoc _ _ _).symm
    · have hAt : A t = 0 := by
        dsimp only [A]
        funext i j
        apply ContinuousMap.ext
        intro x
        rw [operatorTestField_apply, hcutoff t (le_of_lt (lt_of_not_ge htT)) x]
        simp
      have hft : f t = 0 := by simp [f, matrixMeasurePairing, hAt]
      rw [hft, norm_zero]
      exact mul_nonneg (mul_nonneg hK (Real.exp_pos T).le)
        (mul_nonneg (Real.exp_pos (-t)).le hgap)
  change |∫ t in Set.Ici (0 : ℝ), f t| ≤
    K * Real.exp T * energyDeficit E (fun t => (v t : VelocityL2 d))
  calc
    |∫ t in Set.Ici (0 : ℝ), f t| = ‖∫ t in Set.Ici (0 : ℝ), f t‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Set.Ici (0 : ℝ), ‖f t‖ := norm_integral_le_integral_norm f
    _ ≤ ∫ t in Set.Ici (0 : ℝ),
        K * Real.exp T * (timeWeight t * (E - kineticEnergy (v t : VelocityL2 d))) :=
      integral_mono_ae hfi.norm hdomi hdom
    _ = K * Real.exp T * energyDeficit E (fun t => (v t : VelocityL2 d)) := by
      rw [integral_const_mul]
      rfl

/-- Every source smooth compact-time test supplies finite constants,
uniform over all subsolutions, for the defect error estimate. The
coordinate bound is derived from compactness of the continuous matrix
test path and is not an additional input. -/
theorem exists_momentDefectTimeError_bound {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    ∃ T C : ℝ, 0 < T ∧ 0 ≤ C ∧
      ∀ (u₀ : SolenoidalL2 d) (E : ℝ) (v : ℝ → SolenoidalL2 d)
        (V : ℝ → MatrixSignedMeasure d), IsSubsolution u₀ E v V →
        |momentDefectTimeError (fun t => (v t : VelocityL2 d)) V φ hφ| ≤
          (2 * (d : ℝ) ^ 2 * C) * Real.exp T *
            energyDeficit E (fun t => (v t : VelocityL2 d)) := by
  obtain ⟨T, hT, hzero⟩ := hφ.2.spatialDerivative
  let A : ℝ → MatrixTestField d := fun t =>
    operatorTestField (spatialDerivative (φ t))
      (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))
  have hA : Continuous A :=
    continuous_pi fun i => continuous_pi fun j =>
      spatialDerivative_testField_time_continuous φ hφ.1 i j
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).exists_bound_of_continuousOn
      hA.continuousOn
  refine ⟨T, max B 0, hT, le_max_right B 0, ?_⟩
  intro u₀ E v V hsub
  apply hsub.momentDefectTimeError_bound φ hφ T (max B 0) (le_max_right B 0) ?_ hzero
  intro t ht i j
  exact (norm_le_pi_norm (A t i) j).trans
    ((norm_le_pi_norm (A t) i).trans ((hB t ht).trans (le_max_left B 0)))

/-- For any actual sequence of subsolutions whose energy deficits tend
to zero, the true time-integrated moment defect tends to zero against
each source smooth test. No test bound or measure-density assumption is
supplied by the caller. -/
theorem subsolution_momentDefectTimeError_tendsto_zero {d : ℕ}
    (u₀ : SolenoidalL2 d) (E : ℝ) (v : ℕ → ℝ → SolenoidalL2 d)
    (V : ℕ → ℝ → MatrixSignedMeasure d)
    (hsub : ∀ q : ℕ, IsSubsolution u₀ E (v q) (V q))
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ)
    (hD : Tendsto (fun q : ℕ => energyDeficit E (fun t => (v q t : VelocityL2 d)))
      atTop (𝓝 0)) :
    Tendsto (fun q : ℕ =>
      momentDefectTimeError (fun t => (v q t : VelocityL2 d)) (V q) φ hφ)
      atTop (𝓝 0) := by
  obtain ⟨T, C, _hT, _hC, hbound⟩ := exists_momentDefectTimeError_bound φ hφ
  apply squeeze_zero_norm
    (a := fun q : ℕ => (2 * (d : ℝ) ^ 2 * C) * Real.exp T *
      energyDeficit E (fun t => (v q t : VelocityL2 d)))
  · intro q
    simpa only [Real.norm_eq_abs] using hbound u₀ E (v q) (V q) (hsub q)
  · simpa only [mul_zero] using hD.const_mul ((2 * (d : ℝ) ^ 2 * C) * Real.exp T)

end AdmissibleEuler

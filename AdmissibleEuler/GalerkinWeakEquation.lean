module

public import AdmissibleEuler.GalerkinTestFunctions
public import AdmissibleEuler.LocalWeakStability
public import AdmissibleEuler.WeakEuler
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# The actual finite-mode Galerkin weak equation

The chosen Galerkin trajectory satisfies the weak Euler identity against
every genuine smooth divergence-free test whose nonnegative-time slices
lie in its finite space. The proof differentiates its actual Hilbert
pairing with the projected smooth test, then applies the fundamental theorem
of calculus using the already proved space/time integrability.

Finite-space membership identifies the spatial test representative in
the nonlinear term. The time-derivative term needs only the orthogonal
projection pairing identity. No additional differentiability or
integrability premise is imposed on the source test.

For each fixed peak-regularization index, the previously proved frequency
support supplies one Galerkin cutoff before the initial datum, test and
time are chosen. The resulting residual retains the projected initial
datum exactly. Passage to arbitrary smooth tests and removal of that
initial projection require the separate limiting argument.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set FourierTestApproximation
open scoped InnerProductSpace Topology

private theorem hasDerivAt_inner_real
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α β : ℝ → H} {α' β' : H} {t : ℝ}
    (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) :
    HasDerivAt (fun s : ℝ => inner ℝ (α s) (β s))
      (inner ℝ (α t) β' + inner ℝ α' (β t)) t := by
  exact hα.inner ℝ hβ

private theorem inner_projectedSmoothTest_eq_integral
    {d N : ℕ} (u : GalerkinSpace d N)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) (t : ℝ) :
    inner ℝ u (projectedSmoothTest N φ hφ t) =
      ∫ x : Torus d,
        inner ℝ (((u : SolenoidalL2 d) : VelocityL2 d) x) (φ t x) ∂torusVolume d := by
  rw [projectedSmoothTest, inner_galerkinAmbientProjection]
  exact inner_continuousFieldL2_eq_integral
    ((u : SolenoidalL2 d) : VelocityL2 d)
    (timeVectorField φ hφ.continuous t) (timeVectorField φ hφ.continuous t).continuous

/-- The derivative of the actual Galerkin/test pairing is the source
spatial weak-form integral. The finite-mode hypothesis is used only to
identify the spatial test in the nonlinear term. -/
theorem galerkin_testPairing_hasDerivAt {d N : ℕ}
    (u₀ : SolenoidalL2 d) (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsDivergenceFreeTest φ) (t : ℝ) (ht : 0 ≤ t)
    (hmem : smoothTestSolenoidal φ hφ t ht ∈ galerkinSubspace d N) :
    HasDerivAt
      (fun s : ℝ => inner ℝ (galerkinTrajectory d N u₀ s)
        (projectedSmoothTest N φ hφ.1.1 s))
      (∫ x : Torus d,
        inner ℝ ((galerkinVelocity d N u₀ t : VelocityL2 d) x)
            (timeDerivative φ t x) +
          inner ℝ ((galerkinVelocity d N u₀ t : VelocityL2 d) x)
            (spatialDerivative (φ t) x
              ((galerkinVelocity d N u₀ t : VelocityL2 d) x)) ∂torusVolume d) t := by
  have hpair := (hasDerivAt_inner_real (H := GalerkinSpace d N)
    (galerkinTrajectory_hasDerivAt d N u₀ t)
    (projectedSmoothTest_hasDerivAt N φ hφ.1.1 t) :)
  have hlinear :
      inner ℝ (galerkinTrajectory d N u₀ t)
          (galerkinAmbientProjection d N (smoothTestDerivativeL2 φ hφ.1.1 t)) =
        ∫ x : Torus d,
          inner ℝ ((galerkinVelocity d N u₀ t : VelocityL2 d) x)
            (timeDerivative φ t x) ∂torusVolume d := by
    rw [inner_galerkinAmbientProjection]
    exact inner_continuousFieldL2_eq_integral
      (galerkinVelocity d N u₀ t : VelocityL2 d)
      (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous φ hφ.1.1) t)
      (timeVectorField (timeDerivative φ)
        (timeDerivative_joint_continuous φ hφ.1.1) t).continuous
  have hquadratic :
      inner ℝ (galerkinVectorField d N (galerkinTrajectory d N u₀ t))
          (projectedSmoothTest N φ hφ.1.1 t) =
        ∫ x : Torus d,
          inner ℝ ((galerkinVelocity d N u₀ t : VelocityL2 d) x)
            (spatialDerivative (φ t) x
              ((galerkinVelocity d N u₀ t : VelocityL2 d) x)) ∂torusVolume d := by
    rw [← real_inner_comm (galerkinVectorField d N (galerkinTrajectory d N u₀ t))
      (projectedSmoothTest N φ hφ.1.1 t), inner_galerkinVectorField_eq_integral,
      projectedSmoothTest_representative_of_mem φ hφ t ht hmem]
    change (∫ x : Torus d,
        inner ℝ (galerkinRepresentative d N (galerkinTrajectory d N u₀ t) x)
          (spatialDerivative (φ t) x
            (galerkinRepresentative d N (galerkinTrajectory d N u₀ t) x))
          ∂torusVolume d) = _
    apply integral_congr_ae
    filter_upwards [galerkinRepresentative_coeFn_ae (galerkinTrajectory d N u₀ t)] with x hx
    change ((galerkinVelocity d N u₀ t : VelocityL2 d) x) =
      galerkinRepresentative d N (galerkinTrajectory d N u₀ t) x at hx
    rw [hx]
  have htime : Continuous (timeDerivative φ t) :=
    (timeDerivative_joint_continuous φ hφ.1.1).comp
      ((continuous_const : Continuous (fun _ : Torus d => t)).prodMk continuous_id)
  have hlinearInt := velocity_inner_continuous_integrable
    (galerkinVelocity d N u₀ t : VelocityL2 d) (timeDerivative φ t) htime
  have hquadraticInt := velocity_inner_operator_integrable
    (galerkinVelocity d N u₀ t : VelocityL2 d) (spatialDerivative (φ t))
    (spatialDerivative_continuous (φ t) (hφ.1.1.contDiff_space t))
  rw [hlinear, hquadratic, ← integral_add hlinearInt hquadraticInt] at hpair
  exact hpair

/-- The genuine finite-mode time-dependent weak equation, including the
source initial test term with exactly the projected initial datum. Tests
may be nonzero at time zero and need not be solenoidal at negative times.
-/
theorem galerkin_weakEulerResidual_eq_zero_of_mem {d N : ℕ}
    (u₀ : SolenoidalL2 d) (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsDivergenceFreeTest φ)
    (hmem : ∀ (t : ℝ) (ht : 0 ≤ t),
      smoothTestSolenoidal φ hφ t ht ∈ galerkinSubspace d N) :
    weakEulerResidual (galerkinProjection d N u₀) (galerkinVelocity d N u₀) φ = 0 := by
  let P : ℝ → ℝ := fun t => inner ℝ (galerkinTrajectory d N u₀ t)
    (projectedSmoothTest N φ hφ.1.1 t)
  let Q : ℝ → ℝ := fun t => ∫ x : Torus d,
    inner ℝ ((galerkinVelocity d N u₀ t : VelocityL2 d) x) (timeDerivative φ t x) +
      inner ℝ ((galerkinVelocity d N u₀ t : VelocityL2 d) x)
        (spatialDerivative (φ t) x ((galerkinVelocity d N u₀ t : VelocityL2 d) x))
      ∂torusVolume d
  have hP (t : ℝ) : P t = ∫ x : Torus d,
      inner ℝ ((galerkinVelocity d N u₀ t : VelocityL2 d) x) (φ t x) ∂torusVolume d := by
    exact (inner_projectedSmoothTest_eq_integral
      (galerkinTrajectory d N u₀ t) φ hφ.1.1 t :)
  have hweak : ContinuousOn
      (fun t => toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d N u₀ t))
      (Set.Ici (0 : ℝ)) := by
    have h := ((toWeakSpaceCLM ℝ (SolenoidalL2 d)).continuous.comp
      (galerkinVelocity_continuous d N u₀) :)
    have hcont : Continuous
        (fun t => toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d N u₀ t)) := by
      simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using h
    exact hcont.continuousOn
  have hQ : IntegrableOn Q (Set.Ici (0 : ℝ)) :=
    weakEuler_time_integrable (galerkinVelocity d N u₀) φ hweak hφ.1
  obtain ⟨T₀, hT₀, hzero⟩ := hφ.1.2
  obtain ⟨T₁, _hT₁, hzeroTime⟩ := hφ.1.2.timeDerivative
  let B : ℝ := max T₀ T₁
  have hB : 0 ≤ B := le_trans hT₀.le (le_max_left T₀ T₁)
  have hQzero (t : ℝ) (ht : B ≤ t) : Q t = 0 := by
    have hφzero : φ t = fun _ : Torus d => (0 : SpatialVector d) :=
      funext (hzero t ((le_max_left T₀ T₁).trans ht))
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rw [hzeroTime t ((le_max_right T₀ T₁).trans ht) x,
      hφzero, spatialDerivative_const]
    simp
  have hPB : P B = 0 := by
    rw [hP B]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rw [hzero B (le_max_left T₀ T₁) x, inner_zero_right]
    rfl
  have hPzero : P 0 = ∫ x : Torus d,
      inner ℝ ((galerkinProjection d N u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d := by
    rw [hP 0, galerkinVelocity_zero]
  have hQcc : IntegrableOn Q (Set.Icc (0 : ℝ) B) :=
    hQ.mono_set (fun _ ht => ht.1)
  have hQinterval : IntervalIntegrable Q volume (0 : ℝ) B :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hB).mpr hQcc
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) B, HasDerivAt P (Q t) t := by
    intro t ht
    have ht₀ : 0 ≤ t := (show t ∈ Set.Icc (0 : ℝ) B by
      simpa only [uIcc_of_le hB] using ht).1
    exact (galerkin_testPairing_hasDerivAt u₀ φ hφ t ht₀ (hmem t ht₀) :)
  have hFTC : (∫ t in (0 : ℝ)..B, Q t) = P B - P 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hQinterval
  change (∫ t in Set.Ici (0 : ℝ), Q t) +
    (∫ x : Torus d,
      inner ℝ ((galerkinProjection d N u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d) = 0
  rw [integral_Ici_eq_Icc_of_upper_cutoff Q hB hQzero,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB,
    hFTC, hPB, ← hPzero]
  ring

/-- For each approximation index one common spectral cutoff works for
all genuine source tests, all initial data and all larger Galerkin spaces.
The residual uses the same regularized test and the exact projected
initial datum. No finite-membership hypothesis remains in this statement.
-/
theorem exists_galerkin_cutoff_regularized_weakEquation (d n : ℕ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ u₀ : SolenoidalL2 d,
      ∀ φ : ℝ → Torus d → SpatialVector d, IsDivergenceFreeTest φ →
        weakEulerResidual (galerkinProjection d N u₀) (galerkinVelocity d N u₀)
          (regularizedTest n φ) = 0 := by
  obtain ⟨M, hM⟩ := exists_galerkin_index_regularizedTest d n
  refine ⟨M, ?_⟩
  intro N hMN u₀ φ hφ
  exact galerkin_weakEulerResidual_eq_zero_of_mem u₀ (regularizedTest n φ)
    (regularizedTest_isDivergenceFreeTest n hφ) (hM φ hφ N hMN)

end AdmissibleEuler

module

public import AdmissibleEuler.DefectEstimate
public import AdmissibleEuler.WeightedConstraints
public import AdmissibleEuler.LocalWeakStability
import Mathlib.Tactic.Ring

/-!
# The distributional Euler equation for the same weighted limit

An actual source subsolution has residual equal to the ambient nonlinear
Euler residual plus its genuine measure-defect error. Every integral in
this decomposition is integrable. The canonical weighted velocity class
agrees with the source path for ordinary a.e. nonnegative time, by the
explicit representative bridge in `WeightedConstraints`.

Strong weighted L² convergence makes the ambient residual converge, while
the proved energy-deficit estimate makes the measure error tend to zero.
Consequently the same ambient weighted limit satisfies the distributional
Euler equation, including the original initial-data term. Its full time
integrals are genuinely integrable by local L² control and the test cutoff.

The theorem takes the actual subsolution sequence, its weighted convergence
and deficit convergence as hypotheses. It does not construct that sequence
or select a weakly continuous representative of the limit. The separate
closed-constraint theorem applies to this same limit class; reconstruction
of continuity and the initial trace remains separate work.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped Topology

/-- Every actual weighted L² class has a genuinely integrable weak Euler
time integrand for each source smooth compact-time test. No pointwise
energy ceiling or time continuity of its representative is required. -/
theorem ambientEuler_time_integrable_weighted {d : ℕ} (u : WeightedVelocityL2 d)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    IntegrableOn (fun t => ∫ x : Torus d,
      inner ℝ (u t x) (timeDerivative φ t x) +
        inner ℝ (u t x) (spatialDerivative (φ t) x (u t x)) ∂torusVolume d)
      (Set.Ici (0 : ℝ)) := by
  obtain ⟨Tt, _hTt, hzeroT⟩ := hφ.2.timeDerivative
  obtain ⟨Tx, _hTx, hzeroX⟩ := hφ.2.spatialDerivative
  let T : ℝ := max Tt Tx
  let f : ℝ → ℝ := fun t => ∫ x : Torus d,
    inner ℝ (u t x) (timeDerivative φ t x) +
      inner ℝ (u t x) (spatialDerivative (φ t) x (u t x)) ∂torusVolume d
  have htcont := timeDerivative_joint_continuous φ hφ.1
  have hxcont := spatialDerivative_joint_continuous φ hφ.1
  have hfinite : IntegrableOn f (Set.Icc (0 : ℝ) T) := by
    refine ((weighted_linear_test_integrableOn_Icc (timeDerivative φ) htcont T u).add
      (weighted_quadratic_test_integrableOn_Icc
        (fun t => spatialDerivative (φ t)) hxcont T u)).congr_fun ?_ measurableSet_Icc
    intro t _ht
    have hb : Continuous (timeDerivative φ t) := htcont.comp
      ((continuous_const : Continuous (fun _ : Torus d => t)).prodMk continuous_id)
    exact (integral_add
      (velocity_inner_continuous_integrable (u t) (timeDerivative φ t) hb)
      (velocity_inner_operator_integrable (u t) (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))).symm
  have htail : IntegrableOn f (Set.Ioi T) := by
    refine IntegrableOn.congr_fun (f := fun _ : ℝ => (0 : ℝ))
      integrableOn_zero ?_ measurableSet_Ioi
    intro t ht
    simp [f, hzeroT t ((le_max_left Tt Tx).trans (le_of_lt ht)),
      hzeroX t ((le_max_right Tt Tx).trans (le_of_lt ht))]
  apply (hfinite.union htail).mono_set
  intro t ht
  by_cases htT : t ≤ T
  · exact Or.inl ⟨ht, htT⟩
  · exact Or.inr (lt_of_not_ge htT)

/-- The source subsolution residual is the ambient Euler residual plus
the actual time-integrated moment defect. Both the spatial split and the
time split use proved integrability, with the initial term unchanged. -/
theorem IsSubsolution.residual_eq_ambient_add_defect {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    subsolutionResidual u₀ v V φ hφ =
      ambientEulerResidual (u₀ : VelocityL2 d) (fun t => (v t : VelocityL2 d)) φ +
        momentDefectTimeError (fun t => (v t : VelocityL2 d)) V φ hφ := by
  let f : ℝ → ℝ := fun t => ∫ x : Torus d,
    inner ℝ ((v t : VelocityL2 d) x) (timeDerivative φ t x) +
      inner ℝ ((v t : VelocityL2 d) x)
        (spatialDerivative (φ t) x ((v t : VelocityL2 d) x)) ∂torusVolume d
  let g : ℝ → ℝ := fun t =>
    matrixMeasurePairing (V t - velocityMoment (v t : VelocityL2 d))
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))
  let initial : ℝ :=
    ∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d
  have hf : IntegrableOn f (Set.Ici (0 : ℝ)) :=
    weakEuler_time_integrable v φ h.weakly_continuous hφ
  have hg : IntegrableOn g (Set.Ici (0 : ℝ)) :=
    h.momentDefect_time_integrable φ hφ
  calc
    subsolutionResidual u₀ v V φ hφ =
        (∫ t in Set.Ici (0 : ℝ), f t + g t) + initial := by
      unfold subsolutionResidual
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      have hb : Continuous (timeDerivative φ t) :=
        (timeDerivative_joint_continuous φ hφ.1).comp
          ((continuous_const : Continuous (fun _ : Torus d => t)).prodMk continuous_id)
      dsimp only [f, g]
      rw [integral_add
        (velocity_inner_continuous_integrable (v t : VelocityL2 d)
          (timeDerivative φ t) hb)
        (velocity_inner_operator_integrable (v t : VelocityL2 d)
          (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))),
        matrixMeasurePairing_velocityDefect]
      ring
    _ = ((∫ t in Set.Ici (0 : ℝ), f t) + initial) +
        ∫ t in Set.Ici (0 : ℝ), g t := by
      rw [integral_add hf hg]
      ring
    _ = ambientEulerResidual (u₀ : VelocityL2 d) (fun t => (v t : VelocityL2 d)) φ +
        momentDefectTimeError (fun t => (v t : VelocityL2 d)) V φ hφ := rfl

/-- Passing to the genuine weighted class of a source subsolution keeps
the exact residual equation. The a.e. representative equality is the
proved `weightedVelocity_coeFn_ae_Ici`, not a new hypothesis. -/
theorem IsSubsolution.weightedResidual_add_defect_eq_zero {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ) :
    ambientEulerResidual (u₀ : VelocityL2 d)
        (h.weightedVelocity : ℝ → VelocityL2 d) φ +
      momentDefectTimeError (fun t => (v t : VelocityL2 d)) V φ hφ.1 = 0 := by
  rw [ambientEulerResidual_congr_ae (u₀ : VelocityL2 d)
    h.weightedVelocity_coeFn_ae_Ici φ]
  rw [← h.residual_eq_ambient_add_defect φ hφ.1]
  exact h.equation φ hφ

/-- Strong weighted convergence and vanishing deficits give the actual
distributional Euler equation for the same weighted limit and initial
datum. This conclusion does not assert weak continuity of its canonical
representative, or alter that representative at exceptional times. -/
theorem subsolution_weighted_limit_weakEquation {d : ℕ}
    (u₀ : SolenoidalL2 d) (E : ℝ) (v : ℕ → ℝ → SolenoidalL2 d)
    (V : ℕ → ℝ → MatrixSignedMeasure d)
    (hsub : ∀ q : ℕ, IsSubsolution u₀ E (v q) (V q))
    (u : WeightedVelocityL2 d)
    (hu : Tendsto (fun q => (hsub q).weightedVelocity) atTop (𝓝 u))
    (hD : Tendsto (fun q : ℕ => energyDeficit E (fun t => (v q t : VelocityL2 d)))
      atTop (𝓝 0)) :
    ∀ φ : ℝ → Torus d → SpatialVector d, IsDivergenceFreeTest φ →
      ambientEulerResidual (u₀ : VelocityL2 d) (u : ℝ → VelocityL2 d) φ = 0 := by
  intro φ hφ
  have hres := ((ambientEulerResidual_weighted_continuous
    (u₀ : VelocityL2 d) φ hφ.1).tendsto u).comp hu
  have herr := subsolution_momentDefectTimeError_tendsto_zero u₀ E v V hsub φ hφ.1 hD
  have hsum : Tendsto
      (fun q : ℕ => ambientEulerResidual (u₀ : VelocityL2 d)
          ((hsub q).weightedVelocity : ℝ → VelocityL2 d) φ +
        momentDefectTimeError (fun t => (v q t : VelocityL2 d)) (V q) φ hφ.1)
      atTop (𝓝 (ambientEulerResidual (u₀ : VelocityL2 d) (u : ℝ → VelocityL2 d) φ)) := by
    simpa only [Function.comp_def, add_zero] using hres.add herr
  have hzero : (fun q : ℕ => ambientEulerResidual (u₀ : VelocityL2 d)
        ((hsub q).weightedVelocity : ℝ → VelocityL2 d) φ +
      momentDefectTimeError (fun t => (v q t : VelocityL2 d)) (V q) φ hφ.1) =
      (fun _ : ℕ => (0 : ℝ)) := by
    funext q
    exact (hsub q).weightedResidual_add_defect_eq_zero φ hφ
  have hsumzero : Tendsto
      (fun q : ℕ => ambientEulerResidual (u₀ : VelocityL2 d)
          ((hsub q).weightedVelocity : ℝ → VelocityL2 d) φ +
        momentDefectTimeError (fun t => (v q t : VelocityL2 d)) (V q) φ hφ.1)
      atTop (𝓝 0) := by
    rw [hzero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hsum hsumzero

end AdmissibleEuler

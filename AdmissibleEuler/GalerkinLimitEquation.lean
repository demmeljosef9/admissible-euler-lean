module

public import AdmissibleEuler.GalerkinFullTestEquation
public import AdmissibleEuler.GalerkinLinearLimit
public import AdmissibleEuler.GalerkinNonlinearLimit
public import AdmissibleEuler.Subsolution

/-!
# The subsolution equation for the same common Galerkin limits

This completes the weak-equation passage in the final paragraph of source
Lemma 1 (`existence-sub`). The actual Galerkin residual is split into its
linear, quadratic and projected initial-data terms only after proving the
required spatial and temporal integrability. Their limits are the original
linear test pairing, the signed pairing with the same reconstructed matrix
moment, and the original initial-data pairing.

The full-test Galerkin residual already tends to zero. Uniqueness of its
real limit therefore gives the actual subsolution equation, including time
zero, for every original divergence-free source test. The supplied velocity,
index map and polarization family are unchanged. No energy or positive-defect
premise is needed for this equation field.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped NNReal Topology InnerProductSpace

private theorem weakEulerResidual_eq_split {d : ℕ}
    (u₀ : SolenoidalL2 d) (u : ℝ → SolenoidalL2 d)
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (SolenoidalL2 d) (u t))
      (Ici (0 : ℝ)))
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    weakEulerResidual u₀ u φ =
      ((∫ t in Ici (0 : ℝ), ∫ x : Torus d,
        inner ℝ ((u t : VelocityL2 d) x) (timeDerivative φ t x) ∂torusVolume d) +
        (∫ t in Ici (0 : ℝ), ∫ x : Torus d,
          inner ℝ ((u t : VelocityL2 d) x)
            (spatialDerivative (φ t) x ((u t : VelocityL2 d) x)) ∂torusVolume d)) +
        ∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d := by
  have hlinear := euler_linear_time_integrable (fun t => (u t : VelocityL2 d)) φ
    (solenoidal_weak_continuousOn_inclusion hu) hφ
  have hquadratic := euler_quadratic_time_integrable (fun t => (u t : VelocityL2 d)) φ
    (solenoidal_weak_continuousOn_inclusion hu) hφ
  have hspatial (t : ℝ) :
      (∫ x : Torus d,
        inner ℝ ((u t : VelocityL2 d) x) (timeDerivative φ t x) +
          inner ℝ ((u t : VelocityL2 d) x)
            (spatialDerivative (φ t) x ((u t : VelocityL2 d) x)) ∂torusVolume d) =
        (∫ x : Torus d, inner ℝ ((u t : VelocityL2 d) x)
          (timeDerivative φ t x) ∂torusVolume d) +
        ∫ x : Torus d, inner ℝ ((u t : VelocityL2 d) x)
          (spatialDerivative (φ t) x ((u t : VelocityL2 d) x)) ∂torusVolume d := by
    have htime : Continuous (timeDerivative φ t) :=
      (timeDerivative_joint_continuous φ hφ.1).comp
        ((continuous_const : Continuous (fun _ : Torus d => t)).prodMk continuous_id)
    exact integral_add
      (velocity_inner_continuous_integrable (u t : VelocityL2 d)
        (timeDerivative φ t) htime)
      (velocity_inner_operator_integrable (u t : VelocityL2 d)
        (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))
  unfold weakEulerResidual
  simp_rw [hspatial]
  rw [integral_add hlinear hquadratic]

/-- The actual Galerkin residual converges to the source subsolution
residual for the same velocity and signed moment family. The projection
on the initial datum is removed by its proved strong convergence, and
the source test remains unrestricted at time zero. -/
theorem galerkin_weakEulerResidual_tendsto_subsolutionResidual {d : ℕ}
    (u₀ : SolenoidalL2 d) (v : ℝ → SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hη : StrictMono η)
    (hv : Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)))
    (hweak : ∀ t, Tendsto (fun n =>
      toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d (η n) u₀ t)) atTop
        (𝓝 (toWeakSpace ℝ (SolenoidalL2 d) (v t))))
    (hlim : ∀ k, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection k)) atTop (𝓝 (ν k)))
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    Tendsto (fun n => weakEulerResidual (galerkinProjection d (η n) u₀)
      (galerkinVelocity d (η n) u₀) φ) atTop
        (𝓝 (subsolutionResidual u₀ v (limitMatrixMoment ν E) φ hφ)) := by
  dsimp only
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  have hNweak (n : ℕ) : ContinuousOn
      (fun t => toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d (η n) u₀ t))
      (Ici (0 : ℝ)) := by
    have h := ((toWeakSpaceCLM ℝ (SolenoidalL2 d)).continuous.comp
      (galerkinVelocity_continuous d (η n) u₀) :)
    have hcont : Continuous
        (fun t => toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d (η n) u₀ t)) := by
      simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using h
    exact hcont.continuousOn
  have hNsplit (n : ℕ) := weakEulerResidual_eq_split
    (galerkinProjection d (η n) u₀) (galerkinVelocity d (η n) u₀) (hNweak n) φ hφ
  have hlinear := euler_linear_time_integrable (fun t => (v t : VelocityL2 d)) φ
    (solenoidal_weak_continuousOn_inclusion hv.continuousOn) hφ
  have hmoment := limitMatrixMoment_spatialDerivative_time_integrable u₀ η ν hlim φ hφ
  have hlimitSplit : subsolutionResidual u₀ v (limitMatrixMoment ν E) φ hφ =
      ((∫ t in Ici (0 : ℝ), ∫ x : Torus d,
        inner ℝ ((v t : VelocityL2 d) x) (timeDerivative φ t x) ∂torusVolume d) +
        (∫ t in Ici (0 : ℝ), matrixMeasurePairing (limitMatrixMoment ν E t)
          (operatorTestField (spatialDerivative (φ t))
            (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))))) +
        ∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d := by
    unfold subsolutionResidual
    rw [integral_add hlinear hmoment]
  have htime := galerkin_timeDerivative_pairing_tendsto u₀ v η
    (fun t _ => hweak t) φ hφ
  have hquadratic := galerkin_nonlinear_pairing_tendsto u₀ η ν hlim φ hφ
  have hinitial := galerkin_initial_pairing_tendsto u₀ η hη φ hφ
  change Tendsto _ atTop
    (𝓝 (subsolutionResidual u₀ v (limitMatrixMoment ν E) φ hφ))
  rw [hlimitSplit]
  simpa only [hNsplit] using (htime.add hquadratic).add hinitial

/-- The common Galerkin velocity and its actual reconstructed matrix
moment satisfy the original subsolution equation. Divergence freedom is
required only on nonnegative time, exactly as in the source test class.
Neither the limit energy ceiling nor positive-defect positivity is an
input to this equation. -/
theorem galerkin_limitMatrixMoment_equation {d : ℕ}
    (u₀ : SolenoidalL2 d) (v : ℝ → SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hη : StrictMono η)
    (hv : Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)))
    (hweak : ∀ t, Tendsto (fun n =>
      toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d (η n) u₀ t)) atTop
        (𝓝 (toWeakSpace ℝ (SolenoidalL2 d) (v t))))
    (hlim : ∀ k, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection k)) atTop (𝓝 (ν k)))
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ) :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    subsolutionResidual u₀ v (limitMatrixMoment ν E) φ hφ.1 = 0 := by
  have hres := galerkin_weakEulerResidual_tendsto_subsolutionResidual
    u₀ v η ν hη hv hweak hlim φ hφ.1
  have hzero := (galerkin_weakEulerResidual_tendsto_zero u₀ φ hφ).comp hη.tendsto_atTop
  exact tendsto_nhds_unique hres hzero

end AdmissibleEuler

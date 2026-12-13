module

public import AdmissibleEuler.GalerkinMomentOrder
public import AdmissibleEuler.PolarizationKernelCombination
public import AdmissibleEuler.VelocityQuadraticMeasure
public import AdmissibleEuler.RationalMeasurePositivity

/-!
# Positive defect for the common Galerkin limit

Source Lemma 1 requires positivity of the actual matrix-measure defect
outside one time-null set. The product-measure comparison gives a whole
spatial-measure inequality for each direction after disintegration. Its
finite real set masses identify the signed quadratic measure of the same
limiting moment minus the actual velocity tensor.

Only the countable rational coordinate directions are intersected. The
existing rational-density theorem then gives every real direction and
every measurable spatial set on that one common set of times. The final
change from exponential time measure to Lebesgue measure preserves null
sets on the nonnegative half-line.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory

/-- The same common Galerkin velocity and finite polarization limits
have a positive semidefinite actual matrix-measure defect almost everywhere
on the source time half-line. No additional witnesses are selected. -/
theorem galerkin_limitMatrixMoment_positive_defect
    {d : ℕ} (u₀ : SolenoidalL2 d)
    (v : ℝ → SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hv : Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)))
    (hE : ∀ t, kineticEnergy (v t : VelocityL2 d) ≤
      kineticEnergy (u₀ : VelocityL2 d))
    (hweak : ∀ t, Tendsto (fun n =>
      toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d (η n) u₀ t)) atTop
        (𝓝 (toWeakSpace ℝ (SolenoidalL2 d) (v t))))
    (hlim : ∀ k, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection k)) atTop (𝓝 (ν k))) :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      IsPosSemidefMeasure
        (limitMatrixMoment ν E t - velocityMoment (v t : VelocityL2 d)) := by
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  have hdir (a : SpatialVector d) : ∀ᵐ t ∂weightedTimeVolume,
      0 ≤ matrixQuadraticSignedMeasure
        (limitMatrixMoment ν E t - velocityMoment (v t : VelocityL2 d))
        (fun i => a i) := by
    let κ : Kernel ℝ (Torus d) := velocityDirectionalKernel v hv a
    let κp : Kernel ℝ (Torus d) := limitPolarizationPositiveKernel ν E a
    let κn : Kernel ℝ (Torus d) := limitPolarizationNegativeKernel ν E a
    letI : IsFiniteKernel κ := velocityDirectionalKernel_isFinite v hv a E hE
    have hdis :
        (weightedTimeVolume ⊗ₘ κp =
          (polarizationPositiveCombination a ν : Measure (ℝ × Torus d))) ∧
        (weightedTimeVolume ⊗ₘ κn =
          (polarizationNegativeCombination a ν : Measure (ℝ × Torus d))) :=
      limitPolarizationCombinations_disintegrate u₀ η ν hlim a
    have hprod : weightedTimeVolume ⊗ₘ (κ + κn) ≤ weightedTimeVolume ⊗ₘ κp := by
      rw [Measure.compProd_add_right, hdis.2, hdis.1]
      exact galerkin_velocityDirectional_compProd_add_negative_le_positive
        u₀ v η ν hv hE hweak hlim a
    have hkernel : ∀ᵐ t ∂weightedTimeVolume, (κ + κn) t ≤ κp t :=
      finiteKernel_ae_le_of_compProd_le weightedTimeVolume (κ + κn) κp hprod
    filter_upwards [hkernel] with t ht
    apply VectorMeasure.le_iff.mpr
    intro s hs
    have hmassENN : κ t s + κn t s ≤ κp t s := by
      simpa only [_root_.add_apply, Measure.add_apply] using
        (Measure.le_iff.mp ht) s hs
    have hmass : (κ t).real s + (κn t).real s ≤ (κp t).real s := by
      have h := ENNReal.toReal_mono (measure_ne_top (κp t) s) hmassENN
      rw [ENNReal.toReal_add (measure_ne_top (κ t) s)
        (measure_ne_top (κn t) s)] at h
      exact h
    have hquadratic : (κp t).real s - (κn t).real s =
        matrixQuadraticSignedMeasure (limitMatrixMoment ν E t) (fun i => a i) s := by
      simpa only [κp, κn, _root_.sub_apply,
        Measure.toSignedMeasure_apply_measurable hs] using
        congrArg (fun σ : SignedMeasure (Torus d) => σ s)
          (limitPolarizationKernel_quadratic_difference ν E a t)
    have hvelocity : (κ t).real s =
        matrixQuadraticSignedMeasure (velocityMoment (v t : VelocityL2 d))
          (fun i => a i) s :=
      velocityDirectionalMeasure_real_apply (v t : VelocityL2 d) a hs
    change 0 ≤ matrixQuadraticSignedMeasure
      (limitMatrixMoment ν E t - velocityMoment (v t : VelocityL2 d)) (fun i => a i) s
    rw [matrixQuadraticSignedMeasure_sub, _root_.sub_apply, ← hquadratic, ← hvelocity]
    exact sub_nonneg.mpr (le_sub_iff_add_le.mpr hmass)
  apply weightedTimeVolume_ae_iff.mp
  refine ae_isPosSemidefMeasure_of_rational_quadratic_nonneg weightedTimeVolume
    (fun t => limitMatrixMoment ν E t - velocityMoment (v t : VelocityL2 d)) ?_ ?_
  · exact Eventually.of_forall fun t i j => by
      change limitMatrixMoment ν E t i j - velocityMoment (v t : VelocityL2 d) i j =
        limitMatrixMoment ν E t j i - velocityMoment (v t : VelocityL2 d) j i
      rw [limitMatrixMoment_symmetric ν E t i j,
        velocityMoment_symmetric (v t : VelocityL2 d) i j]
  · intro q
    let a : SpatialVector d :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (q i : ℝ))
    have ha (i : Fin d) : a i = (q i : ℝ) :=
      congrFun ((EuclideanSpace.equiv (Fin d) ℝ).apply_symm_apply
        (fun j : Fin d => (q j : ℝ))) i
    simpa only [ha] using hdir a

end AdmissibleEuler

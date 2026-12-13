module

public import AdmissibleEuler.SubsolutionBlend
public import AdmissibleEuler.MatrixDensityPositivity
import Mathlib.Tactic.Ring

/-!
# Adding an actual smooth linear perturbation to a subsolution

This is the subsolution-closure step in the proof of source Lemma 5.
The perturbation is the actual solenoidal L² path of its smooth velocity
field, and its moment is the actual signed density of its smooth matrix
field. Its pointwise linear equations imply the original weak equation,
including tests which are nonzero at time zero.

On the closed perturbation cylinder, the original subsolution is represented
by explicit continuous fields. Pointwise positivity of the new Reynolds
matrix then implies positivity of the actual signed-measure defect. Off
that cylinder both perturbation fields vanish, so the existing subsolution
supplies positivity there. The zero integrated stress trace preserves the
same energy ceiling. No positive-defect-measure conclusion is assumed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.SmoothSubsolutionPerturbation

open MeasureTheory Filter Set MatrixPerturbation
open SmoothLinearWeakEquation MatrixDensityPositivity
open scoped BigOperators Topology Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem component_integrable
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A) (i j : Fin d) :
    Integrable (fun x => A x i j) (torusVolume d) :=
  continuous_torus_integrable _
    ((continuous_apply j).comp ((continuous_apply i).comp hA))

private theorem matrixDensity_add
    (A B : Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : Continuous A) (hB : Continuous B) :
    matrixDensity (fun x => A x + B x) = matrixDensity A + matrixDensity B := by
  funext i j
  ext s hs
  change matrixDensity (fun x => A x + B x) i j s =
    matrixDensity A i j s + matrixDensity B i j s
  rw [matrixDensity_apply (fun x => A x + B x) (hA.add hB) i j hs,
    matrixDensity_apply A hA i j hs, matrixDensity_apply B hB i j hs]
  exact integral_add ((component_integrable A hA i j).integrableOn)
    ((component_integrable B hB i j).integrableOn)

private theorem matrixDensity_zero_of_notMem_time
    (Z : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ) (hZ : IsSmoothSpaceTime Z)
    (I : Set ℝ)
    (hI : tsupport (fun p : ℝ × Torus d => Z p.1 p.2) ⊆ Prod.fst ⁻¹' I)
    (t : ℝ) (ht : t ∉ I) : matrixDensity (Z t) = 0 := by
  have hzero (y : Torus d) : Z t y = 0 := by
    by_contra hn
    have hm : (t, y) ∈ Function.support (fun p : ℝ × Torus d => Z p.1 p.2) := hn
    exact ht (hI (subset_tsupport _ hm))
  funext i j
  ext s hs
  change matrixDensity (Z t) i j s = 0
  rw [matrixDensity_apply (Z t)
    (hZ.continuous.comp (continuous_const.prodMk continuous_id)) i j hs]
  simp [hzero]

private theorem continuous_slice_of_continuousOn
    {F : Type*} [TopologicalSpace F] (f : ℝ → Torus d → F) (a c : ℝ)
    (hf : ContinuousOn (fun p : ℝ × Torus d => f p.1 p.2)
      (Icc a c ×ˢ (univ : Set (Torus d)))) (t : ℝ) (ht : t ∈ Icc a c) :
    Continuous (f t) := by
  change Continuous ((fun p : ℝ × Torus d => f p.1 p.2) ∘
    (fun y : Torus d => (t, y)))
  apply hf.comp_continuous
  · exact continuous_const.prodMk continuous_id
  · intro y
    exact ⟨ht, mem_univ y⟩

/-- The actual residual splits under addition of a smooth compactly
time-supported perturbation. Both time integrals are genuinely integrable
before they are separated. The added residual has zero initial datum. -/
theorem residual_add
    {u₀ : SolenoidalL2 d} {E : ℝ}
    {v : ℝ → SolenoidalL2 d} {V : ℝ → MatrixSignedMeasure d}
    (hsub : IsSubsolution u₀ E v V)
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (Z : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ) (hZ : IsSmoothSpaceTime Z)
    (a c : ℝ)
    (hzt : tsupport (fun p : ℝ × Torus d => z p.1 p.2) ⊆ Prod.fst ⁻¹' Ioo a c)
    (hZt : tsupport (fun p : ℝ × Torus d => Z p.1 p.2) ⊆ Prod.fst ⁻¹' Ioo a c)
    (hdiv : ∀ t y, spatialDivergence (z t) y = 0)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    subsolutionResidual u₀ (fun t => v t + velocityPath z hz hdiv t)
      (fun t => V t + matrixDensity (Z t)) φ hφ =
      subsolutionResidual u₀ v V φ hφ +
        subsolutionResidual (0 : SolenoidalL2 d) (velocityPath z hz hdiv)
          (fun t => matrixDensity (Z t)) φ hφ := by
  let f : ℝ → ℝ := fun t =>
    (∫ x : Torus d, inner ℝ ((v t : VelocityL2 d) x)
      (timeDerivative φ t x) ∂torusVolume d) +
    matrixMeasurePairing (V t)
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))
  let g : ℝ → ℝ := fun t =>
    (∫ x : Torus d, inner ℝ ((smoothTestL2 z hz t : Torus d → SpatialVector d) x)
      (timeDerivative φ t x) ∂torusVolume d) +
    matrixMeasurePairing (matrixDensity (Z t))
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))
  have hf : IntegrableOn f (Ici (0 : ℝ)) := hsub.weakForm_time_integrable φ hφ
  obtain ⟨hgl, hgm⟩ := weakForm_terms_integrable z hz Z hZ a c hzt hZt φ hφ.1
  have hg : IntegrableOn g (Ici (0 : ℝ)) := hgl.add hgm
  have hpair (t : ℝ) :
      (∫ x : Torus d, inner ℝ (((v t : VelocityL2 d) + smoothTestL2 z hz t) x)
        (timeDerivative φ t x) ∂torusVolume d) =
        (∫ x : Torus d, inner ℝ ((v t : VelocityL2 d) x)
          (timeDerivative φ t x) ∂torusVolume d) +
        ∫ x : Torus d, inner ℝ ((smoothTestL2 z hz t : Torus d → SpatialVector d) x)
          (timeDerivative φ t x) ∂torusVolume d := by
    simpa only [one_smul, one_mul] using
      linearSpatialPairing_smul_add (v t : VelocityL2 d) (smoothTestL2 z hz t)
        1 1 (timeDerivative φ t)
        ((timeDerivative_joint_continuous φ hφ.1).comp
          (continuous_const.prodMk continuous_id))
  have hInitialZero : (∫ x : Torus d,
      inner ℝ ((0 : VelocityL2 d) x) (φ 0 x) ∂torusVolume d) = 0 := by
    rw [← inner_continuousFieldL2_eq_integral (0 : VelocityL2 d) (φ 0)
      (timeVectorField φ hφ.1.continuous 0).continuous, inner_zero_left]
  calc
    subsolutionResidual u₀ (fun t => v t + velocityPath z hz hdiv t)
        (fun t => V t + matrixDensity (Z t)) φ hφ =
        (∫ t in Ici (0 : ℝ), f t + g t) +
          ∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d := by
      unfold subsolutionResidual
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      change (∫ x : Torus d,
          inner ℝ (((v t : VelocityL2 d) + smoothTestL2 z hz t) x)
            (timeDerivative φ t x) ∂torusVolume d) +
          matrixMeasurePairing (V t + matrixDensity (Z t))
            (operatorTestField (spatialDerivative (φ t))
              (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))) = _
      rw [hpair t, matrixMeasurePairing_add_measure]
      dsimp [f, g]
      ring
    _ = (∫ t in Ici (0 : ℝ), f t) + (∫ t in Ici (0 : ℝ), g t) +
        ∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d := by
      rw [integral_add hf hg]
    _ = subsolutionResidual u₀ v V φ hφ +
        subsolutionResidual (0 : SolenoidalL2 d) (velocityPath z hz hdiv)
          (fun t => matrixDensity (Z t)) φ hφ := by
      change (∫ t in Ici (0 : ℝ), f t) + (∫ t in Ici (0 : ℝ), g t) +
          (∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d) =
        ((∫ t in Ici (0 : ℝ), f t) +
          ∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d) +
        ((∫ t in Ici (0 : ℝ), g t) +
          ∫ x : Torus d, inner ℝ ((0 : VelocityL2 d) x) (φ 0 x) ∂torusVolume d)
      rw [hInitialZero]
      ring

/-- Adding the actual smooth linear perturbation gives a genuine
subsolution with the same initial datum and generalized energy.

The source background is only assumed continuous on the closed cylinder.
Its L² representative and signed-density identities are explicit there.
The pointwise positivity premise concerns the displayed new Reynolds
matrix; measure positivity is a conclusion derived from that premise. -/
theorem isSubsolution_add
    {u₀ : SolenoidalL2 d} {E : ℝ}
    {v : ℝ → SolenoidalL2 d} {V : ℝ → MatrixSignedMeasure d}
    (hsub : IsSubsolution u₀ E v V)
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (Z : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ) (hZ : IsSmoothSpaceTime Z)
    (a c : ℝ) (ha : 0 < a) (hac : a < c)
    (hzt : tsupport (fun p : ℝ × Torus d => z p.1 p.2) ⊆ Prod.fst ⁻¹' Ioo a c)
    (hZt : tsupport (fun p : ℝ × Torus d => Z p.1 p.2) ⊆ Prod.fst ⁻¹' Ioo a c)
    (hdiv : ∀ t y, spatialDivergence (z t) y = 0)
    (heq : ∀ t y, timeDerivative z t y + PeriodizedWave.matrixDivergence (Z t) y = 0)
    (hsym : ∀ t y, (Z t y).transpose = Z t y)
    (htrace : ∀ t, (∫ y : Torus d, Matrix.trace (Z t y) ∂torusVolume d) = 0)
    (f : ℝ → Torus d → SpatialVector d)
    (hf : ContinuousOn (fun p : ℝ × Torus d => f p.1 p.2)
      (Icc a c ×ˢ (univ : Set (Torus d))))
    (A : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : ContinuousOn (fun p : ℝ × Torus d => A p.1 p.2)
      (Icc a c ×ˢ (univ : Set (Torus d))))
    (hvf : ∀ t ∈ Icc a c,
      ((v t : VelocityL2 d) : Torus d → SpatialVector d) =ᵐ[torusVolume d] f t)
    (hVA : ∀ t ∈ Icc a c, V t = matrixDensity (A t))
    (hpos : ∀ t ∈ Icc a c, ∀ y : Torus d,
      (reynoldsStress (fun i => (f t y + z t y) i) (A t y + Z t y)).PosSemidef) :
    IsSubsolution u₀ E (fun t => v t + velocityPath z hz hdiv t)
      (fun t => V t + matrixDensity (Z t)) := by
  refine
    { initial_energy_le := hsub.initial_energy_le
      weakly_continuous := ?_
      initial_eq := ?_
      symmetric := ?_
      weakly_measurable := ?_
      equation := ?_
      positive_defect := ?_
      trace_bound := ?_ }
  · have hw : Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d)
        (velocityPath z hz hdiv t)) := by
      simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using
        ((toWeakSpaceCLM ℝ (SolenoidalL2 d)).continuous.comp
          (velocityPath_continuous z hz hdiv))
    have hcont : ContinuousOn
        ((fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)) +
          (fun t => toWeakSpace ℝ (SolenoidalL2 d) (velocityPath z hz hdiv t)))
        (Ici (0 : ℝ)) := hsub.weakly_continuous.add hw.continuousOn
    have hadd :
        ((fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)) +
          (fun t => toWeakSpace ℝ (SolenoidalL2 d) (velocityPath z hz hdiv t))) =
        (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t + velocityPath z hz hdiv t)) := by
      funext t
      simp only [Pi.add_apply, map_add]
    rwa [hadd] at hcont
  · have hout : (0 : ℝ) ∉ Ioo a c := fun ht => (not_lt_of_ge ha.le) ht.1
    rw [velocityPath_zero_of_notMem_time z hz hdiv (Ioo a c) hzt 0 hout,
      hsub.initial_eq, add_zero]
  · intro t ht i j
    change V t i j + matrixDensity (Z t) i j = V t j i + matrixDensity (Z t) j i
    rw [hsub.symmetric t ht i j, matrixDensity_symmetric (Z t)
      (hZ.continuous.comp (continuous_const.prodMk continuous_id)) (hsym t) i j]
  · have hmeas := matrixDensity_weaklyMeasurable Z hZ.continuous
    intro i j g
    have hadd : (fun t => signedMeasurePairing ((V t + matrixDensity (Z t)) i j) g) =
        (fun t => signedMeasurePairing (V t i j) g +
          signedMeasurePairing (matrixDensity (Z t) i j) g) := by
      funext t
      change signedMeasurePairing (V t i j + matrixDensity (Z t) i j) g = _
      exact signedMeasurePairing_add_measure _ _ g
    rw [hadd]
    exact (hsub.weakly_measurable i j g).add (hmeas i j g)
  · intro φ hφ
    rw [residual_add hsub z hz Z hZ a c hzt hZt hdiv φ hφ.1,
      hsub.equation φ hφ,
      subsolutionResidual_zero_initial_eq_zero z hz Z hZ a c ha hac hzt hZt
        hdiv heq φ hφ.1, add_zero]
  · filter_upwards [hsub.positive_defect] with t hbase
    by_cases ht : t ∈ Icc a c
    · have hfc : Continuous (f t) := continuous_slice_of_continuousOn f a c hf t ht
      have hAc : Continuous (A t) := continuous_slice_of_continuousOn A a c hA t ht
      have hzc : Continuous (z t) :=
        hz.continuous.comp (continuous_const.prodMk continuous_id)
      have hZc : Continuous (Z t) :=
        hZ.continuous.comp (continuous_const.prodMk continuous_id)
      have hzrep : (smoothTestL2 z hz t : Torus d → SpatialVector d) =ᵐ[torusVolume d] z t :=
        continuousFieldL2_coeFn_ae (z t) (timeVectorField z hz.continuous t).continuous
      have hrep :
          (((v t + velocityPath z hz hdiv t : SolenoidalL2 d) : VelocityL2 d) :
            Torus d → SpatialVector d) =ᵐ[torusVolume d] (fun y => f t y + z t y) := by
        filter_upwards [Lp.coeFn_add (v t : VelocityL2 d) (smoothTestL2 z hz t),
          hvf t ht, hzrep] with y hadd hvy hzy
        simp only [Pi.add_apply] at hadd
        change (((v t : VelocityL2 d) + smoothTestL2 z hz t) : VelocityL2 d) y = _
        rw [hadd, hvy, hzy]
      have hmoment : V t + matrixDensity (Z t) =
          matrixDensity (fun y => A t y + Z t y) := by
        rw [hVA t ht]
        exact (matrixDensity_add (A t) (Z t) hAc hZc).symm
      rw [hmoment]
      exact reynolds_defect_isPosSemidefMeasure
        ((v t + velocityPath z hz hdiv t : SolenoidalL2 d) : VelocityL2 d)
        (fun y => f t y + z t y) (hfc.add hzc) hrep
        (fun y => A t y + Z t y) (hAc.add hZc) (hpos t ht)
    · have hout : t ∉ Ioo a c := fun hmem => ht ⟨hmem.1.le, hmem.2.le⟩
      rw [velocityPath_zero_of_notMem_time z hz hdiv (Ioo a c) hzt t hout,
        matrixDensity_zero_of_notMem_time Z hZ (Ioo a c) hZt t hout, add_zero, add_zero]
      exact hbase
  · filter_upwards [hsub.trace_bound] with t hbase
    have hadd : (∑ i : Fin d, (V t + matrixDensity (Z t)) i i univ) =
        (∑ i : Fin d, V t i i univ) + (∑ i : Fin d, matrixDensity (Z t) i i univ) := by
      change (∑ i : Fin d, (V t i i univ + matrixDensity (Z t) i i univ)) = _
      exact Finset.sum_add_distrib
    have hmass : (∑ i : Fin d, matrixDensity (Z t) i i univ) = 0 := by
      rw [matrixDensity_trace_apply (Z t)
        (hZ.continuous.comp (continuous_const.prodMk continuous_id)) MeasurableSet.univ,
        setIntegral_univ, htrace t]
    rw [hadd, hmass, add_zero]
    exact hbase

end AdmissibleEuler.SmoothSubsolutionPerturbation

module

public import AdmissibleEuler.SpatialMomentRegularization
public import AdmissibleEuler.SmoothLinearWeakEquation
public import AdmissibleEuler.MovingSubsolutionEquation
public import AdmissibleEuler.ScaledSpatialKernel
import Mathlib.Tactic.Abel

/-!
# Actual spatial moment pairing under translation averaging

The density of the same regularized signed matrix moment pairs with a
continuous matrix test by averaging its inverse-translated tests against
the original signed matrix measure. Singular source moments are retained.

The underlying identity is proved in the Banach space of continuous scalar
torus tests. Full-lattice periodization and the exact Euclidean Haar scaling
identify the kernel integral with the spatial translation average. Reflection
of the same even bump supplies the inverse translation. All continuous-test
integrals are genuinely integrable before the signed-measure pairing
functional and finite matrix sums are interchanged with integration.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.SpatialMomentTranslationPairing

open MeasureTheory Filter Set TorusPeriodization SpatialMomentRegularization
open SmoothLinearWeakEquation MovingSubsolutionEquation
open scoped BigOperators ContDiff

variable {d : ℕ}

/-- The literal inverse translation of a continuous scalar torus test. -/
def inverseTranslatedScalarTest (q : Torus d) (f : C(Torus d, ℝ)) : C(Torus d, ℝ) :=
  f.comp ⟨fun y : Torus d => y - q, continuous_id.sub continuous_const⟩

private theorem inverseTranslatedScalarTest_continuous (f : C(Torus d, ℝ)) :
    Continuous (fun q : Torus d => inverseTranslatedScalarTest q f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Torus d × Torus d => f (p.2 - p.1))
  exact f.continuous.comp (continuous_snd.sub continuous_fst)

/-- The same normalized spatial bump multiplying the inverse-translated
continuous test, before any signed measure is paired with it. -/
def scalarTranslationIntegrand (r : ℝ) (f : C(Torus d, ℝ))
    (z : SpatialVector d) : C(Torus d, ℝ) :=
  (smoothingSpatialBump d).normed volume z •
    inverseTranslatedScalarTest (torusProjection d (r • z)) f

private theorem spatialBump_hasCompactSupport :
    HasCompactSupport ((smoothingSpatialBump d).normed
      (volume : Measure (SpatialVector d))) := by
  change IsCompact (tsupport ((smoothingSpatialBump d).normed
    (volume : Measure (SpatialVector d))))
  rw [(smoothingSpatialBump d).tsupport_normed_eq]
  exact isCompact_closedBall _ _

private theorem scalarTranslationIntegrand_continuous (r : ℝ) (f : C(Torus d, ℝ)) :
    Continuous (scalarTranslationIntegrand r f) := by
  have hb : ContDiff ℝ ∞ ((smoothingSpatialBump d).normed
      (volume : Measure (SpatialVector d))) := (smoothingSpatialBump d).contDiff_normed
  have hq : Continuous (fun z : SpatialVector d => torusProjection d (r • z)) :=
    (torusProjection_isOpenQuotientMap d).continuous.comp (continuous_id.const_smul r)
  exact hb.continuous.smul ((inverseTranslatedScalarTest_continuous f).comp hq)

/-- The actual continuous-test-valued spatial average is genuinely
Bochner integrable for every fixed real radius. -/
theorem scalarTranslationIntegrand_integrable (r : ℝ) (f : C(Torus d, ℝ)) :
    Integrable (scalarTranslationIntegrand r f) (volume : Measure (SpatialVector d)) :=
  (scalarTranslationIntegrand_continuous r f).integrable_of_hasCompactSupport
    spatialBump_hasCompactSupport.smul_right

private def plusTranslatedScalarTest (q : Torus d) (f : C(Torus d, ℝ)) : C(Torus d, ℝ) :=
  f.comp ⟨fun y : Torus d => q + y, continuous_const.add continuous_id⟩

private theorem plusTranslatedScalarTest_continuous (f : C(Torus d, ℝ)) :
    Continuous (fun q : Torus d => plusTranslatedScalarTest q f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Torus d × Torus d => f (p.1 + p.2))
  exact f.continuous.comp (continuous_fst.add continuous_snd)

private def scalarPlusIntegrand (r : ℝ) (f : C(Torus d, ℝ))
    (z : SpatialVector d) : C(Torus d, ℝ) :=
  (smoothingSpatialBump d).normed volume z •
    plusTranslatedScalarTest (torusProjection d (r • z)) f

private def torusPlusIntegrand (r : Ioi (0 : ℝ)) (f : C(Torus d, ℝ))
    (q : Torus d) : C(Torus d, ℝ) :=
  periodizedSpatialKernel d (r : ℝ) q • plusTranslatedScalarTest q f

private theorem torusPlusIntegrand_integrable (r : Ioi (0 : ℝ)) (f : C(Torus d, ℝ)) :
    Integrable (torusPlusIntegrand r f) (torusVolume d) := by
  have hc : Continuous (torusPlusIntegrand r f) :=
    (periodizedSpatialKernel_continuous d r.property).smul
      (plusTranslatedScalarTest_continuous f)
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

private def scaledPlusIntegrand (r : Ioi (0 : ℝ)) (f : C(Torus d, ℝ))
    (z : SpatialVector d) : C(Torus d, ℝ) :=
  scaledSpatialKernel d (r : ℝ) z • plusTranslatedScalarTest (torusProjection d z) f

private theorem scaledPlusIntegrand_continuous (r : Ioi (0 : ℝ)) (f : C(Torus d, ℝ)) :
    Continuous (scaledPlusIntegrand r f) :=
  (scaledSpatialKernel_contDiff d (r : ℝ)).continuous.smul
    ((plusTranslatedScalarTest_continuous f).comp (torusProjection_isOpenQuotientMap d).continuous)

private theorem scaledPlusIntegrand_hasCompactSupport
    (r : Ioi (0 : ℝ)) (f : C(Torus d, ℝ)) :
    HasCompactSupport (scaledPlusIntegrand r f) :=
  (scaledSpatialKernel_hasCompactSupport d r.property).smul_right

private theorem periodize_scaledPlusIntegrand
    (r : Ioi (0 : ℝ)) (f : C(Torus d, ℝ)) (q : Torus d) :
    periodize (scaledPlusIntegrand r f) q = torusPlusIntegrand r f q := by
  change (∑ᶠ n : Fin d → ℤ,
      scaledSpatialKernel d (r : ℝ) (torusRepresentative q + integerShift d n) •
        plusTranslatedScalarTest
          (torusProjection d (torusRepresentative q + integerShift d n)) f) =
    (∑ᶠ n : Fin d → ℤ,
      scaledSpatialKernel d (r : ℝ) (torusRepresentative q + integerShift d n)) •
        plusTranslatedScalarTest q f
  simp only [map_add, torusProjection_representative, torusProjection_integerShift, add_zero]
  exact (finsum_smul'
    (periodicSum_hasFiniteSupport (scaledSpatialKernel_hasCompactSupport d r.property)
      (torusRepresentative q)) (plusTranslatedScalarTest q f)).symm

private theorem integral_scaledPlusIntegrand
    (r : Ioi (0 : ℝ)) (f : C(Torus d, ℝ)) :
    (∫ z : SpatialVector d, scaledPlusIntegrand r f z) =
      ∫ z : SpatialVector d, scalarPlusIntegrand (r : ℝ) f z := by
  have hd : Module.finrank ℝ (SpatialVector d) = d := finrank_euclideanSpace_fin
  calc
    _ = ((r : ℝ) ^ d)⁻¹ •
        ∫ z : SpatialVector d, scalarPlusIntegrand (r : ℝ) f ((r : ℝ)⁻¹ • z) := by
      rw [← integral_smul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      simp only [scaledPlusIntegrand, scaledSpatialKernel, scalarPlusIntegrand,
        smul_smul, mul_inv_cancel₀ r.property.ne', one_smul]
    _ = ((r : ℝ) ^ d)⁻¹ •
        (((r : ℝ) ^ d) • ∫ z : SpatialVector d, scalarPlusIntegrand (r : ℝ) f z) := by
      rw [Measure.integral_comp_inv_smul_of_nonneg
        (volume : Measure (SpatialVector d)) (scalarPlusIntegrand (r : ℝ) f) r.property.le,
        hd]
    _ = _ := by
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero d r.property.ne'), one_smul]

private theorem torusPlus_integral_eq_plus
    (r : Ioi (0 : ℝ)) (f : C(Torus d, ℝ)) :
    (∫ q : Torus d, torusPlusIntegrand r f q ∂torusVolume d) =
      ∫ z : SpatialVector d, scalarPlusIntegrand (r : ℝ) f z := by
  calc
    _ = ∫ q : Torus d, periodize (scaledPlusIntegrand r f) q ∂torusVolume d := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => (periodize_scaledPlusIntegrand r f q).symm)
    _ = ∫ z : SpatialVector d, scaledPlusIntegrand r f z :=
      PeriodizationIntegral.integral_periodize_eq_of_continuous
        (scaledPlusIntegrand_continuous r f) (scaledPlusIntegrand_hasCompactSupport r f)
    _ = _ := integral_scaledPlusIntegrand r f

private theorem scalarPlus_integral_eq_inverse (r : ℝ) (f : C(Torus d, ℝ)) :
    (∫ z : SpatialVector d, scalarPlusIntegrand r f z) =
      ∫ z : SpatialVector d, scalarTranslationIntegrand r f z := by
  have heq (z : SpatialVector d) : scalarPlusIntegrand r f (-z) =
      scalarTranslationIntegrand r f z := by
    apply ContinuousMap.ext
    intro y
    change (smoothingSpatialBump d).normed volume (-z) *
      f (torusProjection d (r • (-z)) + y) =
        (smoothingSpatialBump d).normed volume z * f (y - torusProjection d (r • z))
    rw [(smoothingSpatialBump d).normed_neg, smul_neg, map_neg]
    have hshift : -(torusProjection d (r • z)) + y = y - torusProjection d (r • z) := by abel
    rw [hshift]
  letI : (volume : Measure (SpatialVector d)).IsNegInvariant := by
    constructor
    change Measure.map (fun z : SpatialVector d => -z) volume = volume
    exact (LinearIsometryEquiv.neg ℝ (E := SpatialVector d)).measurePreserving.map_eq
  calc
    _ = ∫ z : SpatialVector d, scalarPlusIntegrand r f (-z) :=
      (integral_neg_eq_self (scalarPlusIntegrand r f)
        (volume : Measure (SpatialVector d))).symm
    _ = _ := integral_congr_ae (Eventually.of_forall heq)

private def kernelTestIntegrand (r : Ioi (0 : ℝ)) (f : C(Torus d, ℝ))
    (x : Torus d) : C(Torus d, ℝ) :=
  f x • translatedSpatialKernelMap d r x

private theorem kernelTestIntegrand_integrable (r : Ioi (0 : ℝ)) (f : C(Torus d, ℝ)) :
    Integrable (kernelTestIntegrand r f) (torusVolume d) := by
  have hk : Continuous (translatedSpatialKernelMap d r) :=
    (translatedSpatialKernelMap_continuous d).comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (kernelTestIntegrand r f) := f.continuous.smul hk
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

/-- The genuine continuous-test-valued kernel integral equals the actual
inverse-translation average. The full lattice and exact Haar Jacobian are
retained for every positive radius, without a small-chart restriction. -/
theorem kernelTest_integral_eq_spatialTranslation
    (r : Ioi (0 : ℝ)) (f : C(Torus d, ℝ)) :
    (∫ x : Torus d, f x • translatedSpatialKernelMap d r x ∂torusVolume d) =
      ∫ z : SpatialVector d, scalarTranslationIntegrand (r : ℝ) f z := by
  calc
    _ = ∫ q : Torus d, torusPlusIntegrand r f q ∂torusVolume d := by
      apply ContinuousMap.ext
      intro y
      change (∫ x : Torus d, kernelTestIntegrand r f x ∂torusVolume d) y =
        (∫ q : Torus d, torusPlusIntegrand r f q ∂torusVolume d) y
      rw [ContinuousMap.integral_apply (kernelTestIntegrand_integrable r f),
        ContinuousMap.integral_apply (torusPlusIntegrand_integrable r f)]
      change (∫ x : Torus d, f x * translatedSpatialKernel d (r : ℝ) x y ∂torusVolume d) =
        ∫ q : Torus d, periodizedSpatialKernel d (r : ℝ) q * f (q + y) ∂torusVolume d
      calc
        _ = ∫ q : Torus d, f (y + q) *
            translatedSpatialKernel d (r : ℝ) (y + q) y ∂torusVolume d :=
          (torus_integral_translate
            (fun x : Torus d => f x * translatedSpatialKernel d (r : ℝ) x y) y).symm
        _ = _ := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro q
          change f (y + q) * periodizedSpatialKernel d (r : ℝ) (y - (y + q)) =
            periodizedSpatialKernel d (r : ℝ) q * f (q + y)
          have hsub : y - (y + q) = -q := by abel
          rw [hsub, periodizedSpatialKernel_even, add_comm y q, mul_comm]
    _ = ∫ z : SpatialVector d, scalarPlusIntegrand (r : ℝ) f z :=
      torusPlus_integral_eq_plus r f
    _ = _ := scalarPlus_integral_eq_inverse (r : ℝ) f

private theorem scalar_pairing_integrable (ν : SignedMeasure (Torus d))
    (r : ℝ) (f : C(Torus d, ℝ)) :
    Integrable (fun z : SpatialVector d => (smoothingSpatialBump d).normed volume z *
      signedMeasurePairing ν (inverseTranslatedScalarTest (torusProjection d (r • z)) f)) volume := by
  have hi := (signedMeasurePairing ν).integrable_comp (scalarTranslationIntegrand_integrable r f)
  simpa only [scalarTranslationIntegrand, map_smul, smul_eq_mul] using hi

private theorem scalar_pairing_integral (ν : SignedMeasure (Torus d))
    (r : Ioi (0 : ℝ)) (f : C(Torus d, ℝ)) :
    (∫ x : Torus d, f x * signedMeasurePairing ν (translatedSpatialKernelMap d r x)
      ∂torusVolume d) =
      ∫ z : SpatialVector d, (smoothingSpatialBump d).normed volume z *
        signedMeasurePairing ν
          (inverseTranslatedScalarTest (torusProjection d ((r : ℝ) • z)) f) := by
  calc
    _ = ∫ x : Torus d, signedMeasurePairing ν (kernelTestIntegrand r f x) ∂torusVolume d := by
      simp only [kernelTestIntegrand, map_smul, smul_eq_mul]
    _ = signedMeasurePairing ν
        (∫ x : Torus d, f x • translatedSpatialKernelMap d r x ∂torusVolume d) :=
      (signedMeasurePairing ν).integral_comp_comm (kernelTestIntegrand_integrable r f)
    _ = signedMeasurePairing ν
        (∫ z : SpatialVector d, scalarTranslationIntegrand (r : ℝ) f z) := by
      rw [kernelTest_integral_eq_spatialTranslation r f]
    _ = ∫ z : SpatialVector d, signedMeasurePairing ν
        (scalarTranslationIntegrand (r : ℝ) f z) :=
      ((signedMeasurePairing ν).integral_comp_comm
        (scalarTranslationIntegrand_integrable (r : ℝ) f)).symm
    _ = _ := by simp only [scalarTranslationIntegrand, map_smul, smul_eq_mul]

/-- Every fixed signed matrix moment has a genuinely integrable spatial
average against the actual inverse-translated matrix tests. -/
theorem smoothedMatrix_translation_pairing_integrable (V : MatrixSignedMeasure d)
    (r : Ioi (0 : ℝ)) (F : MatrixTestField d) :
    Integrable (fun z : SpatialVector d => (smoothingSpatialBump d).normed volume z *
      matrixMeasurePairing V (translatedMatrixTest (torusProjection d ((r : ℝ) • z)) F)) volume := by
  have hi (i j : Fin d) := scalar_pairing_integrable (V i j) (r : ℝ) (F i j)
  have hsum := integrable_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))
  simpa only [matrixMeasurePairing, Finset.mul_sum, translatedMatrixTest,
    inverseTranslatedScalarTest] using hsum

/-- Pairing the actual density of the regularized matrix moment equals
the source spatial average of inverse-translated tests against the same
signed matrix measure, including all of its singular part. -/
theorem matrixDensity_smoothedMatrix_pairing (V : MatrixSignedMeasure d)
    (r : Ioi (0 : ℝ)) (F : MatrixTestField d) :
    matrixMeasurePairing (matrixDensity (smoothedMatrix V r)) F =
      ∫ z : SpatialVector d, (smoothingSpatialBump d).normed volume z *
        matrixMeasurePairing V (translatedMatrixTest (torusProjection d ((r : ℝ) • z)) F) := by
  have hi (i j : Fin d) := scalar_pairing_integrable (V i j) (r : ℝ) (F i j)
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d, ∫ z : SpatialVector d,
        (smoothingSpatialBump d).normed volume z * signedMeasurePairing (V i j)
          (inverseTranslatedScalarTest (torusProjection d ((r : ℝ) • z)) (F i j)) := by
      unfold matrixMeasurePairing
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∫ x : Torus d, F i j x *
            signedMeasurePairing (V i j) (translatedSpatialKernelMap d r x) ∂torusVolume d :=
          signedMeasurePairing_withDensity (signedKernelPairing_integrable (V i j) r) (F i j)
        _ = _ := scalar_pairing_integral (V i j) r (F i j)
    _ = ∫ z : SpatialVector d, ∑ i : Fin d, ∑ j : Fin d,
        (smoothingSpatialBump d).normed volume z * signedMeasurePairing (V i j)
          (inverseTranslatedScalarTest (torusProjection d ((r : ℝ) • z)) (F i j)) := by
      symm
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hi i j)
    _ = _ := by
      simp only [matrixMeasurePairing, Finset.mul_sum, translatedMatrixTest,
        inverseTranslatedScalarTest]

end AdmissibleEuler.SpatialMomentTranslationPairing

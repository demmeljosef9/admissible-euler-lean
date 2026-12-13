module

public import AdmissibleEuler.SpatialVelocityCorrectionAverage
public import AdmissibleEuler.MovingSubsolutionEquation
public import AdmissibleEuler.ContinuousMatrixPairing
import Mathlib.Tactic.Ring

/-!
# Pairing the actual spatial correction with matrix tests

The continuous correction density acts on every continuous matrix test by
the Euclidean average of the actual translated L² drift density. The
proof uses fixed Hilbert coordinate tests and the already established
L²-valued weighted translation average. Every scalar summand is genuinely
integrable; no joint pointwise representative of a velocity path is used.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set MovingSubsolutionEquation
open scoped BigOperators

variable {d : ℕ}

private def correctionCoordinateTest (f : C(Torus d, ℝ)) (j : Fin d) :
    C(Torus d, SpatialVector d) :=
  ⟨fun x => f x • EuclideanSpace.single j (1 : ℝ),
    f.continuous.smul continuous_const⟩

private def correctionCoordinateL2 (f : C(Torus d, ℝ)) (j : Fin d) : VelocityL2 d :=
  continuousFieldL2 (correctionCoordinateTest f j) (correctionCoordinateTest f j).continuous

private theorem correction_coordinate_integrable (u : VelocityL2 d)
    (f : C(Torus d, ℝ)) (j : Fin d) :
    Integrable (fun x : Torus d => f x * u x j) (torusVolume d) := by
  simpa [correctionCoordinateTest, inner_smul_right,
    EuclideanSpace.inner_single_right] using
    velocity_inner_continuous_integrable u (correctionCoordinateTest f j)
      (correctionCoordinateTest f j).continuous

private theorem correction_coordinate_inner (u : VelocityL2 d)
    (f : C(Torus d, ℝ)) (j : Fin d) :
    inner ℝ u (correctionCoordinateL2 f j) =
      ∫ x : Torus d, f x * u x j ∂torusVolume d := by
  simpa [correctionCoordinateL2, correctionCoordinateTest,
    inner_smul_right, EuclideanSpace.inner_single_right] using
    inner_continuousFieldL2_eq_integral u (correctionCoordinateTest f j)
      (correctionCoordinateTest f j).continuous

private theorem drift_pairing_coordinate (b : SpatialVector d) (u : VelocityL2 d)
    (f : C(Torus d, ℝ)) (i j : Fin d) :
    signedMeasurePairing (symmetricDriftDensity b u i j) f =
      b i * inner ℝ u (correctionCoordinateL2 f j) +
      b j * inner ℝ u (correctionCoordinateL2 f i) := by
  have hu (k : Fin d) : Integrable (fun x : Torus d => u x k) (torusVolume d) := by
    simpa [EuclideanSpace.inner_single_right] using
      velocity_inner_continuous_integrable u
        (fun _ : Torus d => EuclideanSpace.single k (1 : ℝ)) continuous_const
  have hd : Integrable (fun x : Torus d => b i * u x j + u x i * b j)
      (torusVolume d) := ((hu j).const_mul (b i)).add ((hu i).mul_const (b j))
  change signedMeasurePairing ((torusVolume d).withDensityᵥ
    (fun x => b i * u x j + u x i * b j)) f = _
  rw [signedMeasurePairing_withDensity hd]
  calc
    _ = ∫ x : Torus d, b i * (f x * u x j) + b j * (f x * u x i)
        ∂torusVolume d := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring
    _ = _ := by
      rw [integral_add ((correction_coordinate_integrable u f j).const_mul (b i))
        ((correction_coordinate_integrable u f i).const_mul (b j)),
        integral_const_mul, integral_const_mul,
        ← correction_coordinate_inner, ← correction_coordinate_inner]

private theorem drift_pairing_coordinates (b : SpatialVector d) (u : VelocityL2 d)
    (F : MatrixTestField d) :
    matrixMeasurePairing (symmetricDriftDensity b u) F =
      ∑ i : Fin d, ∑ j : Fin d,
        (b i * inner ℝ u (correctionCoordinateL2 (F i j) j) +
         b j * inner ℝ u (correctionCoordinateL2 (F i j) i)) := by
  unfold matrixMeasurePairing
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact drift_pairing_coordinate b u (F i j) i j

/-- Scaling the actual drift direction scales its signed-density pairing
by exactly the same real scalar. -/
theorem symmetricDriftDensity_pairing_smul (c : ℝ) (b : SpatialVector d)
    (u : VelocityL2 d) (F : MatrixTestField d) :
    matrixMeasurePairing (symmetricDriftDensity (c • b) u) F =
      c * matrixMeasurePairing (symmetricDriftDensity b u) F := by
  rw [drift_pairing_coordinates, drift_pairing_coordinates, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (c * b i) * inner ℝ u (correctionCoordinateL2 (F i j) j) +
      (c * b j) * inner ℝ u (correctionCoordinateL2 (F i j) i) =
    c * (b i * inner ℝ u (correctionCoordinateL2 (F i j) j) +
      b j * inner ℝ u (correctionCoordinateL2 (F i j) i))
  ring

private theorem weighted_coordinate_pairing_integrable (r : ℝ) (u : VelocityL2 d)
    (g : VelocityL2 d) (i : Fin d) :
    Integrable (fun z : SpatialVector d =>
      ((smoothingSpatialBump d).normed volume z * z i) *
        inner ℝ (torusVelocityTranslation (torusProjection d (r • z)) u) g) := by
  have hi := (innerSL ℝ g).integrable_comp
    (weightedSpatialTranslationIntegrand_integrable r u i)
  simpa only [weightedSpatialTranslationIntegrand, innerSL_apply_apply,
    inner_smul_right, real_inner_comm] using hi

private theorem weighted_coordinate_pairing_integral (r : ℝ) (u g : VelocityL2 d)
    (i : Fin d) :
    inner ℝ (weightedSpatialTranslationAverage r u i) g =
      ∫ z : SpatialVector d, ((smoothingSpatialBump d).normed volume z * z i) *
        inner ℝ (torusVelocityTranslation (torusProjection d (r • z)) u) g := by
  simpa only [real_inner_comm] using weightedSpatialTranslationAverage_inner r u g i

private theorem correction_pairing_coordinate (u : VelocityL2 d) (r : Ioi (0 : ℝ))
    (f : C(Torus d, ℝ)) (i j : Fin d) :
    signedMeasurePairing
      (SmoothLinearWeakEquation.matrixDensity (spatialVelocityCorrection u r) i j) f =
      inner ℝ (weightedSpatialTranslationAverage (r : ℝ) u i)
        (correctionCoordinateL2 f j) +
      inner ℝ (weightedSpatialTranslationAverage (r : ℝ) u j)
        (correctionCoordinateL2 f i) := by
  rw [SmoothLinearWeakEquation.matrixDensity,
    signedMeasurePairing_withDensity (spatialVelocityCorrection_coordinate_integrable u r i j)]
  calc
    _ = ∫ x : Torus d,
        f x * (weightedSpatialTranslationAverage (r : ℝ) u i) x j +
        f x * (weightedSpatialTranslationAverage (r : ℝ) u j) x i ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards [spatialVelocityCorrection_eq_translationAverage_ae r u i j] with x hx
      rw [hx, mul_add]
    _ = _ := by
      rw [integral_add
        (correction_coordinate_integrable (weightedSpatialTranslationAverage (r : ℝ) u i) f j)
        (correction_coordinate_integrable (weightedSpatialTranslationAverage (r : ℝ) u j) f i),
        ← correction_coordinate_inner, ← correction_coordinate_inner]

/-- The literal spatial translation/drift pairing is integrable for every
ambient L² class, positive radius and continuous matrix test. -/
theorem spatialVelocityCorrection_translation_pairing_integrable
    (u : VelocityL2 d) (r : Ioi (0 : ℝ)) (F : MatrixTestField d) :
    Integrable (fun z : SpatialVector d => (smoothingSpatialBump d).normed volume z *
      matrixMeasurePairing
        (symmetricDriftDensity z (torusVelocityTranslation
          (torusProjection d ((r : ℝ) • z)) u)) F) := by
  have hi : Integrable (fun z : SpatialVector d =>
      ∑ i : Fin d, ∑ j : Fin d,
        (((smoothingSpatialBump d).normed volume z * z i) *
          inner ℝ (torusVelocityTranslation (torusProjection d ((r : ℝ) • z)) u)
            (correctionCoordinateL2 (F i j) j) +
         ((smoothingSpatialBump d).normed volume z * z j) *
          inner ℝ (torusVelocityTranslation (torusProjection d ((r : ℝ) • z)) u)
            (correctionCoordinateL2 (F i j) i))) :=
    integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ =>
      (weighted_coordinate_pairing_integrable (r : ℝ) u (correctionCoordinateL2 (F i j) j) i).add
        (weighted_coordinate_pairing_integrable (r : ℝ) u (correctionCoordinateL2 (F i j) i) j)))
  refine hi.congr (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [drift_pairing_coordinates, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The existing continuous spatial correction is exactly the source
Euclidean drift average when paired with any continuous matrix test. -/
theorem matrixDensity_spatialVelocityCorrection_pairing
    (u : VelocityL2 d) (r : Ioi (0 : ℝ)) (F : MatrixTestField d) :
    matrixMeasurePairing (SmoothLinearWeakEquation.matrixDensity
      (spatialVelocityCorrection u r)) F =
      ∫ z : SpatialVector d, (smoothingSpatialBump d).normed volume z *
        matrixMeasurePairing
          (symmetricDriftDensity z (torusVelocityTranslation
            (torusProjection d ((r : ℝ) • z)) u)) F := by
  have hi (i j : Fin d) : Integrable (fun z : SpatialVector d =>
      ((smoothingSpatialBump d).normed volume z * z i) *
        inner ℝ (torusVelocityTranslation (torusProjection d ((r : ℝ) • z)) u)
          (correctionCoordinateL2 (F i j) j) +
      ((smoothingSpatialBump d).normed volume z * z j) *
        inner ℝ (torusVelocityTranslation (torusProjection d ((r : ℝ) • z)) u)
          (correctionCoordinateL2 (F i j) i)) :=
    (weighted_coordinate_pairing_integrable (r : ℝ) u (correctionCoordinateL2 (F i j) j) i).add
      (weighted_coordinate_pairing_integrable (r : ℝ) u (correctionCoordinateL2 (F i j) i) j)
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d,
        (inner ℝ (weightedSpatialTranslationAverage (r : ℝ) u i)
          (correctionCoordinateL2 (F i j) j) +
         inner ℝ (weightedSpatialTranslationAverage (r : ℝ) u j)
          (correctionCoordinateL2 (F i j) i)) := by
      unfold matrixMeasurePairing
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact correction_pairing_coordinate u r (F i j) i j
    _ = ∑ i : Fin d, ∑ j : Fin d, ∫ z : SpatialVector d,
        (((smoothingSpatialBump d).normed volume z * z i) *
          inner ℝ (torusVelocityTranslation (torusProjection d ((r : ℝ) • z)) u)
            (correctionCoordinateL2 (F i j) j) +
         ((smoothingSpatialBump d).normed volume z * z j) *
          inner ℝ (torusVelocityTranslation (torusProjection d ((r : ℝ) • z)) u)
            (correctionCoordinateL2 (F i j) i)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [weighted_coordinate_pairing_integral, weighted_coordinate_pairing_integral,
        integral_add
          (weighted_coordinate_pairing_integrable (r : ℝ) u (correctionCoordinateL2 (F i j) j) i)
          (weighted_coordinate_pairing_integrable (r : ℝ) u (correctionCoordinateL2 (F i j) i) j)]
    _ = ∫ z : SpatialVector d, ∑ i : Fin d, ∑ j : Fin d,
        (((smoothingSpatialBump d).normed volume z * z i) *
          inner ℝ (torusVelocityTranslation (torusProjection d ((r : ℝ) • z)) u)
            (correctionCoordinateL2 (F i j) j) +
         ((smoothingSpatialBump d).normed volume z * z j) *
          inner ℝ (torusVelocityTranslation (torusProjection d ((r : ℝ) • z)) u)
            (correctionCoordinateL2 (F i j) i)) := by
      symm
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hi i j)
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only
      rw [drift_pairing_coordinates, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

end AdmissibleEuler

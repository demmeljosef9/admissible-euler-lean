module

public import AdmissibleEuler.ScaledSpatialKernelContinuity
public import AdmissibleEuler.MatrixMeasurePolarization
public import AdmissibleEuler.MeasureDensityPairing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Actual spatial regularization of singular matrix moments

At every positive radius, each matrix entry is the original finite signed
measure paired with the actual translated, normalized spatial kernel.
The resulting matrix is continuous in the radius and spatial center.
Actual measure symmetry is preserved, and setwise positive semidefiniteness
gives pointwise positive semidefiniteness of the regularized matrix.

For mass preservation, the continuous-test-valued kernel is genuinely
Bochner integrable on the compact torus and its integral is the constant
test one. Applying the existing signed-measure pairing as a continuous
linear functional gives the exact signed mass, including singular parts.
Finite summation then gives the exact source trace mass. No Bochner
integral with values in signed measures and no density assumption is used.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.SpatialMomentRegularization

open MeasureTheory Filter Set
open scoped BigOperators

variable {d : ℕ}

/-- The actual matrix moment tested against the same translated spatial
kernel in every coordinate. Positive radius is part of the domain. -/
def smoothedMatrix (V : MatrixSignedMeasure d) (r : Ioi (0 : ℝ)) (x : Torus d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => signedMeasurePairing (V i j) (translatedSpatialKernelMap d r x)

private theorem kernelMap_integrable (r : Ioi (0 : ℝ)) :
    Integrable (translatedSpatialKernelMap d r) (torusVolume d) := by
  have hc : Continuous (translatedSpatialKernelMap d r) :=
    (translatedSpatialKernelMap_continuous d).comp (continuous_const.prodMk continuous_id)
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

private theorem kernelMap_integral_eq_one (r : Ioi (0 : ℝ)) :
    (∫ x : Torus d, translatedSpatialKernelMap d r x ∂torusVolume d) =
      ContinuousMap.const (Torus d) (1 : ℝ) := by
  apply ContinuousMap.ext
  intro y
  rw [ContinuousMap.integral_apply (kernelMap_integrable r)]
  change (∫ x : Torus d, translatedSpatialKernel d (r : ℝ) x y ∂torusVolume d) = 1
  calc
    _ = ∫ x : Torus d, translatedSpatialKernel d (r : ℝ) y x ∂torusVolume d := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => translatedSpatialKernel_symmetric d (r : ℝ) x y)
    _ = 1 := translatedSpatialKernel_integral d r.property y

/-- Testing a finite signed measure against the moving kernel gives a
genuinely integrable scalar field on the actual torus. -/
theorem signedKernelPairing_integrable (ν : SignedMeasure (Torus d))
    (r : Ioi (0 : ℝ)) :
    Integrable (fun x => signedMeasurePairing ν (translatedSpatialKernelMap d r x))
      (torusVolume d) :=
  (signedMeasurePairing ν).integrable_comp (kernelMap_integrable r)

/-- Spatial integration preserves the exact total signed mass, including
any singular component of the original finite measure. -/
theorem signedKernelPairing_integral (ν : SignedMeasure (Torus d))
    (r : Ioi (0 : ℝ)) :
    (∫ x : Torus d, signedMeasurePairing ν (translatedSpatialKernelMap d r x)
      ∂torusVolume d) = ν univ := by
  calc
    _ = signedMeasurePairing ν
        (∫ x : Torus d, translatedSpatialKernelMap d r x ∂torusVolume d) :=
      (signedMeasurePairing ν).integral_comp_comm (kernelMap_integrable r)
    _ = ν univ := by rw [kernelMap_integral_eq_one, signedMeasurePairing_const, one_mul]

/-- Every fixed finite matrix moment has joint continuity in positive
radius and spatial center after actual kernel regularization. -/
theorem smoothedMatrix_positiveRadius_continuous (V : MatrixSignedMeasure d) :
    Continuous (fun p : Ioi (0 : ℝ) × Torus d => smoothedMatrix V p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (signedMeasurePairing (V i j)).continuous.comp
    (translatedSpatialKernelMap_continuous d)

/-- At each positive radius, the actual regularized matrix field is
spatially continuous on the torus. -/
theorem smoothedMatrix_continuous (V : MatrixSignedMeasure d) (r : Ioi (0 : ℝ)) :
    Continuous (smoothedMatrix V r) :=
  (smoothedMatrix_positiveRadius_continuous V).comp
    (continuous_const.prodMk continuous_id)

/-- Equality of the actual signed coordinate measures gives pointwise
symmetry of the regularized matrix, without a positivity premise. -/
theorem smoothedMatrix_symmetric (V : MatrixSignedMeasure d)
    (hV : ∀ i j : Fin d, V i j = V j i) (r : Ioi (0 : ℝ)) (x : Torus d) :
    (smoothedMatrix V r x).transpose = smoothedMatrix V r x := by
  ext i j
  change signedMeasurePairing (V j i) (translatedSpatialKernelMap d r x) =
    signedMeasurePairing (V i j) (translatedSpatialKernelMap d r x)
  rw [hV j i]

private def testMeasureLinear (f : C(Torus d, ℝ)) : SignedMeasure (Torus d) →ₗ[ℝ] ℝ where
  toFun ν := signedMeasurePairing ν f
  map_add' ν η := signedMeasurePairing_add_measure ν η f
  map_smul' c ν := by
    change signedMeasurePairing (c • ν) f = c • signedMeasurePairing ν f
    simpa only [signedMeasurePairing_apply, smul_eq_mul] using
      (VectorMeasure.integral_smul_vectorMeasure (μ := ν)
        (B := ContinuousLinearMap.lsmul ℝ ℝ) (f : Torus d → ℝ) c)

private theorem quadratic_pairing (V : MatrixSignedMeasure d) (a : Fin d → ℝ)
    (f : C(Torus d, ℝ)) :
    signedMeasurePairing (matrixQuadraticSignedMeasure V a) f =
      dotProduct a (Matrix.mulVec (fun i j => signedMeasurePairing (V i j) f) a) := by
  change testMeasureLinear f (matrixQuadraticSignedMeasure V a) = _
  simp only [matrixQuadraticSignedMeasure, map_sum, map_smul, smul_eq_mul]
  change (∑ i : Fin d, ∑ j : Fin d, (a i * a j) * signedMeasurePairing (V i j) f) = _
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Actual setwise positivity of a possibly singular matrix measure is
preserved pointwise by the nonnegative continuous spatial kernel. Symmetry
is derived from the same positivity hypothesis. -/
theorem smoothedMatrix_posSemidef (V : MatrixSignedMeasure d)
    (hV : IsPosSemidefMeasure V) (r : Ioi (0 : ℝ)) (x : Torus d) :
    Matrix.PosSemidef (smoothedMatrix V r x) := by
  have hsym (i j : Fin d) : V i j = V j i := by
    ext s hs
    simpa only [star_trivial] using (hV s hs).isHermitian.apply j i
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa only [smoothedMatrix, star_trivial] using
      congrArg (fun ν : SignedMeasure (Torus d) =>
        signedMeasurePairing ν (translatedSpatialKernelMap d r x)) (hsym j i)
  · intro a
    simp only [star_trivial]
    change 0 ≤ dotProduct a (Matrix.mulVec
      (fun i j => signedMeasurePairing (V i j) (translatedSpatialKernelMap d r x)) a)
    rw [← quadratic_pairing V a (translatedSpatialKernelMap d r x),
      ← matrixQuadraticFiniteMeasure_toSignedMeasure V hV a,
      signedMeasurePairing_toSignedMeasure]
    apply integral_nonneg
    intro y
    change 0 ≤ translatedSpatialKernel d (r : ℝ) x y
    exact translatedSpatialKernel_nonneg d r.property x y

/-- The literal matrix trace of the regularized moment is genuinely
integrable, by finite summation of its actual signed entry pairings. -/
theorem smoothedMatrix_trace_integrable (V : MatrixSignedMeasure d) (r : Ioi (0 : ℝ)) :
    Integrable (fun x => Matrix.trace (smoothedMatrix V r x)) (torusVolume d) := by
  change Integrable (fun x => ∑ i : Fin d,
    signedMeasurePairing (V i i) (translatedSpatialKernelMap d r x)) (torusVolume d)
  exact integrable_finsetSum Finset.univ (fun i _ => signedKernelPairing_integrable (V i i) r)

/-- Spatial regularization preserves exactly the source's finite-sum
trace mass. This identity holds for every finite matrix of signed measures. -/
theorem smoothedMatrix_trace_integral (V : MatrixSignedMeasure d) (r : Ioi (0 : ℝ)) :
    (∫ x : Torus d, Matrix.trace (smoothedMatrix V r x) ∂torusVolume d) =
      ∑ i : Fin d, V i i univ := by
  change (∫ x : Torus d, ∑ i : Fin d,
    signedMeasurePairing (V i i) (translatedSpatialKernelMap d r x) ∂torusVolume d) = _
  rw [integral_finsetSum Finset.univ (fun i _ => signedKernelPairing_integrable (V i i) r)]
  exact Finset.sum_congr rfl (fun i _ => signedKernelPairing_integral (V i i) r)

end AdmissibleEuler.SpatialMomentRegularization

module

public import AdmissibleEuler.MatrixMeasurePolarization
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.NhdsWithin

/-!
# One exceptional set for positivity of matrix-valued measures

The positive-defect step in source Lemma 1 must give a single time-null set
outside which the full spatial matrix measure is positive. Positivity of
the signed quadratic measure in every rational coordinate direction suffices:
for each measurable spatial set, its finite quadratic form is continuous in
the real coordinates, and rational coordinate vectors are dense.

The time-dependent result intersects only the countable family of rational
directions. Its input for each direction is already an inequality of whole
signed measures. It takes no intersection over spatial measurable sets or
over all real directions. No norm on coordinate functions is identified with
Euclidean length in this argument.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped Topology

/-- Positivity of the full signed quadratic measures in rational directions
implies the actual setwise matrix positivity, provided the matrix of signed
measures is symmetric. -/
theorem isPosSemidefMeasure_of_rational_quadratic_nonneg
    {d : ℕ} (V : MatrixSignedMeasure d)
    (hsym : ∀ i j : Fin d, V i j = V j i)
    (hq : ∀ q : Fin d → ℚ,
      0 ≤ matrixQuadraticSignedMeasure V (fun i => (q i : ℝ))) :
    IsPosSemidefMeasure V := by
  intro s hs
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa only [star_trivial] using
      congrArg (fun σ : SignedMeasure (Torus d) => σ s) (hsym j i)
  · intro a
    simp only [star_trivial]
    change 0 ≤ dotProduct a (Matrix.mulVec (fun i j => V i j s) a)
    have hQ : Continuous (fun x : Fin d → ℝ =>
        dotProduct x (Matrix.mulVec (fun i j => V i j s) x)) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hdense : DenseRange (fun q : Fin d → ℚ => fun i => (q i : ℝ)) :=
      DenseRange.piMap (fun _ : Fin d =>
        (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q : ℝ))))
    refine hdense.induction_on a (isClosed_le continuous_const hQ) ?_
    intro q
    have h := (VectorMeasure.le_iff.mp (hq q)) s hs
    change 0 ≤ matrixQuadraticSignedMeasure V (fun i => (q i : ℝ)) s at h
    rw [matrixQuadraticSignedMeasure_apply] at h
    exact h

/-- Countably many whole-measure inequalities yield one common time-null
set on which the full matrix measure is positive for every measurable
spatial set and every real direction. -/
theorem ae_isPosSemidefMeasure_of_rational_quadratic_nonneg
    {T : Type*} [MeasurableSpace T] (μ : Measure T)
    {d : ℕ} (V : T → MatrixSignedMeasure d)
    (hsym : ∀ᵐ t ∂μ, ∀ i j : Fin d, V t i j = V t j i)
    (hq : ∀ q : Fin d → ℚ, ∀ᵐ t ∂μ,
      0 ≤ matrixQuadraticSignedMeasure (V t) (fun i => (q i : ℝ))) :
    ∀ᵐ t ∂μ, IsPosSemidefMeasure (V t) := by
  have hall : ∀ᵐ t ∂μ, ∀ q : Fin d → ℚ,
      0 ≤ matrixQuadraticSignedMeasure (V t) (fun i => (q i : ℝ)) :=
    ae_all_iff.mpr hq
  filter_upwards [hsym, hall] with t ht hq'
  exact isPosSemidefMeasure_of_rational_quadratic_nonneg (V t) ht hq'

end AdmissibleEuler

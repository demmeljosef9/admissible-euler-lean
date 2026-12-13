module

public import AdmissibleEuler.VelocityMomentKernel
public import AdmissibleEuler.MatrixMeasurePolarization
public import AdmissibleEuler.MeasurePositivity

/-!
# Identifying the actual velocity part of the quadratic defect

The directional positive measure used in the Galerkin lower bound is the
same quadratic measure as the source tensor `u ⊗ u dx`. Its real mass on
every measurable set is identified with the signed quadratic combination.
The argument uses the existing integrability and set-mass formulas, and
the Euclidean inner-product formula; no representative or norm is changed.

Together with subtraction and symmetry, these identities let whole-measure
kernel comparisons imply positivity of the actual signed Reynolds defect.
This module does not assume or prove the limiting moment comparison itself.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory
open scoped BigOperators ENNReal

/-- The actual velocity tensor is symmetric as a matrix of signed
measures, including on arbitrary measurable spatial sets. -/
theorem velocityMoment_symmetric {d : ℕ} (u : VelocityL2 d) (i j : Fin d) :
    velocityMoment u i j = velocityMoment u j i := by
  ext s hs
  rw [velocityMoment_apply u i j hs, velocityMoment_apply u j i hs]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

/-- Quadratic signed measures commute with subtraction of the actual
matrix-valued measures. Positivity is not required for this identity. -/
theorem matrixQuadraticSignedMeasure_sub
    {X : Type*} [MeasurableSpace X] {d : ℕ}
    (V W : Matrix (Fin d) (Fin d) (SignedMeasure X)) (a : Fin d → ℝ) :
    matrixQuadraticSignedMeasure (V - W) a =
      matrixQuadraticSignedMeasure V a - matrixQuadraticSignedMeasure W a := by
  unfold matrixQuadraticSignedMeasure
  change (∑ i, ∑ j, (a i * a j) • (V i j - W i j)) = _
  simp only [smul_sub, Finset.sum_sub_distrib]

/-- The positive directional velocity measure has exactly the real
set mass of the quadratic signed combination of `velocityMoment u`.
All products and square integrals are genuine integrable L² expressions. -/
theorem velocityDirectionalMeasure_real_apply {d : ℕ} (u : VelocityL2 d)
    (a : SpatialVector d) {s : Set (Torus d)} (hs : MeasurableSet s) :
    (velocityDirectionalMeasure u a).real s =
      matrixQuadraticSignedMeasure (velocityMoment u) (fun i => a i) s := by
  change (velocityDirectionalMeasure u a s).toReal = _
  rw [velocityDirectionalMeasure_apply u a hs,
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg (inner ℝ a (u x))),
    matrixQuadraticSignedMeasure_apply,
    velocityMoment_quadratic_apply u (fun i => a i) hs]
  apply integral_congr_ae
  filter_upwards with x
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

end AdmissibleEuler

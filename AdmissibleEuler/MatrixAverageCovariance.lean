module

public import AdmissibleEuler.MatrixPerturbation
public import AdmissibleEuler.TorusEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covariance of an actual matrix average

This finite-dimensional probability-space bridge averages a Euclidean vector
field and a matrix field on the same measure space. Entrywise integrability
justifies the matrix quadratic integral identity. Integrability of the actual
squared Euclidean norm supplies square integrability in every direction.

Expanding the scalar variance proves the required directional inequality.
Consequently an almost-everywhere positive-semidefinite Reynolds matrix
remains positive semidefinite after taking the literal vector and matrix
averages. No continuous representative, pointwise selection, or Jensen
inequality is assumed. The later application to the source time kernel is
separate from this generic probability-space result.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.MatrixAverageCovariance

open MeasureTheory Filter MatrixPerturbation
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The literal entrywise integral of the same matrix-valued field. -/
def matrixAverage (M : Ω → Matrix (Fin d) (Fin d) ℝ) (μ : Measure Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∫ ω, M ω i j ∂μ

/-- Each coordinate of the genuine Euclidean Bochner mean is the
corresponding scalar integral. -/
theorem integral_coordinate (u : Ω → SpatialVector d) (μ : Measure Ω)
    (hu : Integrable u μ) (i : Fin d) :
    (∫ ω, u ω ∂μ) i = ∫ ω, u ω i ∂μ := by
  exact ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).integral_comp_comm hu).symm

/-- Entrywise integrability gives genuine integrability of every matrix
quadratic form. Coordinate vectors here are used only algebraically. -/
theorem quadratic_integrable (M : Ω → Matrix (Fin d) (Fin d) ℝ) (μ : Measure Ω)
    (hM : ∀ i j, Integrable (fun ω => M ω i j) μ) (a : Fin d → ℝ) :
    Integrable (fun ω => dotProduct a ((M ω).mulVec a)) μ := by
  have hterm (i j : Fin d) : Integrable (fun ω => a i * (M ω i j * a j)) μ :=
    ((hM i j).mul_const (a j)).const_mul (a i)
  have hsum : Integrable (fun ω => ∑ i : Fin d, ∑ j : Fin d,
      a i * (M ω i j * a j)) μ :=
    integrable_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hterm i j))
  simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum] using hsum

/-- Testing the entrywise matrix mean is exactly integrating the same
pointwise quadratic form; every exchanged summand is integrable. -/
theorem quadratic_matrixAverage (M : Ω → Matrix (Fin d) (Fin d) ℝ) (μ : Measure Ω)
    (hM : ∀ i j, Integrable (fun ω => M ω i j) μ) (a : Fin d → ℝ) :
    dotProduct a ((matrixAverage M μ).mulVec a) =
      ∫ ω, dotProduct a ((M ω).mulVec a) ∂μ := by
  have hterm (i j : Fin d) : Integrable (fun ω => a i * (M ω i j * a j)) μ :=
    ((hM i j).mul_const (a j)).const_mul (a i)
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d, ∫ ω, a i * (M ω i j * a j) ∂μ := by
      simp only [matrixAverage, dotProduct, Matrix.mulVec, Finset.mul_sum,
        integral_const_mul, integral_mul_const]
    _ = ∫ ω, ∑ i : Fin d, ∑ j : Fin d, a i * (M ω i j * a j) ∂μ := by
      symm
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hterm i j)
    _ = _ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Almost-everywhere Hermitian symmetry is preserved by the same entrywise
average. In the real matrix space this is ordinary transpose symmetry. -/
theorem matrixAverage_isHermitian (M : Ω → Matrix (Fin d) (Fin d) ℝ)
    (μ : Measure Ω) (hM : ∀ᵐ ω ∂μ, (M ω).IsHermitian) :
    (matrixAverage M μ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial]
  change (∫ ω, M ω j i ∂μ) = ∫ ω, M ω i j ∂μ
  apply integral_congr_ae
  filter_upwards [hM] with ω hω
  simpa only [star_trivial] using hω.apply i j

private theorem scalar_average_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  let m : ℝ := ∫ ω, f ω ∂μ
  have hsub : Integrable (fun ω => (f ω) ^ 2 - (2 * m) * f ω) μ :=
    hf2.sub (hf.const_mul (2 * m))
  have hnonneg : 0 ≤ ∫ ω, (f ω) ^ 2 - (2 * m) * f ω + m ^ 2 ∂μ := by
    apply integral_nonneg
    intro ω
    change 0 ≤ (f ω) ^ 2 - (2 * m) * f ω + m ^ 2
    nlinarith [sq_nonneg (f ω - m)]
  have hexpand : (∫ ω, (f ω) ^ 2 - (2 * m) * f ω + m ^ 2 ∂μ) =
      (∫ ω, (f ω) ^ 2 ∂μ) - (2 * m) * (∫ ω, f ω ∂μ) + m ^ 2 := by
    calc
      _ = (∫ ω, (f ω) ^ 2 - (2 * m) * f ω ∂μ) + (∫ _ : Ω, m ^ 2 ∂μ) :=
        integral_add hsub (integrable_const _)
      _ = _ := by
        rw [integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul]
        simp only [integral_const, measureReal_def, measure_univ,
          ENNReal.toReal_one, one_smul]
  rw [hexpand] at hnonneg
  change 0 ≤ (∫ ω, (f ω) ^ 2 ∂μ) - (2 * m) * m + m ^ 2 at hnonneg
  change m ^ 2 ≤ _
  nlinarith

private theorem inner_eq_dotProduct (a : Fin d → ℝ) (v : SpatialVector d) :
    inner ℝ (WithLp.toLp 2 a) v = dotProduct (fun i => v i) a := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]

private theorem directional_sq_integrable (u : Ω → SpatialVector d) (μ : Measure Ω)
    (hu : Integrable u μ) (hu2 : Integrable (fun ω => ‖u ω‖ ^ 2) μ)
    (a : Fin d → ℝ) :
    Integrable (fun ω => (dotProduct (fun i => u ω i) a) ^ 2) μ := by
  have hLp : MemLp u 2 μ :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr hu2
  have hfLp : MemLp (fun ω => inner ℝ (WithLp.toLp 2 a) (u ω)) 2 μ :=
    MemLp.const_inner (𝕜 := ℝ) (WithLp.toLp 2 a) hLp
  simpa only [Pi.mul_def, inner_eq_dotProduct, pow_two] using hfLp.integrable_mul hfLp

/-- Scalar variance in any actual Euclidean direction bounds the square
of the same Bochner mean. The only square-integrability premise is the
actual Euclidean norm square of the supplied vector field. -/
theorem directional_average_sq_le (u : Ω → SpatialVector d) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hu : Integrable u μ)
    (hu2 : Integrable (fun ω => ‖u ω‖ ^ 2) μ) (a : Fin d → ℝ) :
    (dotProduct (fun i => (∫ ω, u ω ∂μ) i) a) ^ 2 ≤
      ∫ ω, (dotProduct (fun i => u ω i) a) ^ 2 ∂μ := by
  have hf : Integrable (fun ω => dotProduct (fun i => u ω i) a) μ := by
    simpa only [innerSL_apply_apply, inner_eq_dotProduct] using
      (innerSL ℝ (WithLp.toLp 2 a)).integrable_comp hu
  have hmean : (∫ ω, dotProduct (fun i => u ω i) a ∂μ) =
      dotProduct (fun i => (∫ ω, u ω ∂μ) i) a := by
    simpa only [innerSL_apply_apply, inner_eq_dotProduct] using
      (innerSL ℝ (WithLp.toLp 2 a)).integral_comp_comm hu
  have hv := scalar_average_sq_le (fun ω => dotProduct (fun i => u ω i) a) hf
    (directional_sq_integrable u μ hu hu2 a)
  rwa [hmean] at hv

private theorem outer_isHermitian (a : Fin d → ℝ) :
    (Matrix.vecMulVec a a).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial, Matrix.vecMulVec_apply]
  ring

/-- A positive-semidefinite Reynolds matrix remains positive semidefinite
after averaging the actual velocity and moment on the same probability
space. The matrix integrals are literal entrywise integrals, and the vector
integral is the genuine Euclidean Bochner integral. -/
theorem matrixAverage_reynolds_posSemidef
    (u : Ω → SpatialVector d) (M : Ω → Matrix (Fin d) (Fin d) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hu : Integrable u μ) (hu2 : Integrable (fun ω => ‖u ω‖ ^ 2) μ)
    (hM : ∀ i j, Integrable (fun ω => M ω i j) μ)
    (hpos : ∀ᵐ ω ∂μ, (reynoldsStress (fun i => u ω i) (M ω)).PosSemidef) :
    (reynoldsStress (fun i => (∫ ω, u ω ∂μ) i) (matrixAverage M μ)).PosSemidef := by
  have hMsym : ∀ᵐ ω ∂μ, (M ω).IsHermitian := by
    filter_upwards [hpos] with ω hω
    have hsum := hω.isHermitian.add (outer_isHermitian (fun i => u ω i))
    simpa only [reynoldsStress, sub_add_cancel] using hsum
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((matrixAverage_isHermitian M μ hMsym).sub
      (outer_isHermitian (fun i => (∫ ω, u ω ∂μ) i)))
  intro a
  have hpoint : ∀ᵐ ω ∂μ,
      (dotProduct (fun i => u ω i) a) ^ 2 ≤ dotProduct a ((M ω).mulVec a) := by
    filter_upwards [hpos] with ω hω
    have hq := hω.dotProduct_mulVec_nonneg a
    simp only [star_trivial, reynoldsStress, Matrix.sub_mulVec, dotProduct_sub,
      quadratic_outer_self] at hq
    exact sub_nonneg.mp hq
  have havg := integral_mono_ae (directional_sq_integrable u μ hu hu2 a)
    (quadratic_integrable M μ hM a) hpoint
  rw [← quadratic_matrixAverage M μ hM a] at havg
  have hbound := (directional_average_sq_le u μ hu hu2 a).trans havg
  simpa only [star_trivial, reynoldsStress, Matrix.sub_mulVec, dotProduct_sub,
    quadratic_outer_self] using sub_nonneg.mpr hbound

end AdmissibleEuler.MatrixAverageCovariance

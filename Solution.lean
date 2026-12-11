module

public import AdmissibleEuler

public section

/-!
# Proof of the first development milestone

This module is compiled independently of Challenge. Its exported theorems have
the same names and types as the statements in Challenge.
-/

/-- Equation `reynoldscorr`, proved by the pointwise matrix calculation. -/
theorem AdmissibleEuler.stress_cancellation
    {ι : Type*} (w n : ι → ℝ) (W : Matrix ι ι ℝ) (r : ℝ) :
    W + (2 * r) • ((1 / 2 : ℝ) •
        (Matrix.vecMulVec n w + (Matrix.vecMulVec n w).transpose)) -
        Matrix.vecMulVec (w + r • n) (w + r • n) =
      (W - Matrix.vecMulVec w w) - r ^ 2 • Matrix.vecMulVec n n := by
  exact AdmissibleEuler.MatrixPerturbation.reynoldsStress_perturbation w n W r

/-- The rank-one update remains positive definite in the prescribed range. -/
theorem AdmissibleEuler.rank_one_perturbation_posDef
    {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {n : ι → ℝ} {eigenvalue r : ℝ}
    (hn : dotProduct n n = 1)
    (heig : R.mulVec n = eigenvalue • n)
    (hr : r ^ 2 ≤ eigenvalue / 2) :
    (R - r ^ 2 • Matrix.vecMulVec n n).PosDef := by
  exact AdmissibleEuler.MatrixPerturbation.rankOne_sub_posDef hR hn heig hr

/-- Construct the unit eigenpair and derive positivity for all allowed amplitudes. -/
theorem AdmissibleEuler.exists_positive_stress_perturbation
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (W : Matrix ι ι ℝ)
    (hR : (W - Matrix.vecMulVec w w).PosDef) :
    ∃ (n : ι → ℝ) (eigenvalue : ℝ),
      dotProduct n n = 1 ∧
      (W - Matrix.vecMulVec w w).mulVec n = eigenvalue • n ∧
      0 < eigenvalue ∧
      Matrix.trace (W - Matrix.vecMulVec w w) / (Fintype.card ι : ℝ) ≤ eigenvalue ∧
      ∀ r : ℝ, r ^ 2 ≤ eigenvalue / 2 →
        (W + (2 * r) • ((1 / 2 : ℝ) •
          (Matrix.vecMulVec n w + (Matrix.vecMulVec n w).transpose)) -
          Matrix.vecMulVec (w + r • n) (w + r • n)).PosDef := by
  exact AdmissibleEuler.MatrixPerturbation.exists_reynoldsStress_perturbation_posDef w W hR

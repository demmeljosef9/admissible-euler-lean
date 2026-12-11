module

public import Mathlib

public section

/-!
# First development milestone: the matrix perturbation in Lemma 4

This specification covers equation `reynoldscorr` in Step A of the manuscript's
lemma `local-oscillations`, and positivity for a supplied unit eigenvector.
These are only matrix components of that lemma.
It does not assert existence of an Euler solution or of a PDE perturbation.

Every mathematical object below is an ordinary Mathlib matrix, vector, scalar,
transpose, or outer product. No project-specific definition is imported.
The deliberate statement holes are checked against the separate Solution.
-/

/-- Equation `reynoldscorr`, with the symmetric part and stress expanded. -/
theorem AdmissibleEuler.stress_cancellation
    {ι : Type*} (w n : ι → ℝ) (W : Matrix ι ι ℝ) (r : ℝ) :
    W + (2 * r) • ((1 / 2 : ℝ) •
        (Matrix.vecMulVec n w + (Matrix.vecMulVec n w).transpose)) -
        Matrix.vecMulVec (w + r • n) (w + r • n) =
      (W - Matrix.vecMulVec w w) - r ^ 2 • Matrix.vecMulVec n n := by
  sorry

/-- The positive-definiteness assertion in Step A of Lemma 4, once a unit
eigendirection has been supplied. Choosing a maximal eigendirection is a
separate remaining step. -/
theorem AdmissibleEuler.rank_one_perturbation_posDef
    {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {n : ι → ℝ} {eigenvalue r : ℝ}
    (hn : dotProduct n n = 1)
    (heig : R.mulVec n = eigenvalue • n)
    (hr : r ^ 2 ≤ eigenvalue / 2) :
    (R - r ^ 2 • Matrix.vecMulVec n n).PosDef := by
  sorry

module

public import Mathlib

public section

/-!
# First development milestone: the stress cancellation in Lemma 4

This specification covers equation `reynoldscorr` in Step A of the manuscript's
lemma `local-oscillations`. It is only an algebraic component of that lemma.
It does not assert existence of an Euler solution or of a PDE perturbation.

Every mathematical object below is an ordinary Mathlib matrix, vector, scalar,
transpose, or outer product. No project-specific definition is imported.
The deliberate statement hole is checked against the separate Solution.
-/

/-- Equation `reynoldscorr`, with the symmetric part and stress expanded. -/
theorem AdmissibleEuler.stress_cancellation
    {ι : Type*} (w n : ι → ℝ) (W : Matrix ι ι ℝ) (r : ℝ) :
    W + (2 * r) • ((1 / 2 : ℝ) •
        (Matrix.vecMulVec n w + (Matrix.vecMulVec n w).transpose)) -
        Matrix.vecMulVec (w + r • n) (w + r • n) =
      (W - Matrix.vecMulVec w w) - r ^ 2 • Matrix.vecMulVec n n := by
  sorry

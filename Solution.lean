module

public import AdmissibleEuler

public section

/-!
# Proof of the first development milestone

This module is compiled independently of Challenge. Its exported theorem has
the same name and type as the statement in Challenge.
-/

/-- Equation `reynoldscorr`, proved by the pointwise matrix calculation. -/
theorem AdmissibleEuler.stress_cancellation
    {ι : Type*} (w n : ι → ℝ) (W : Matrix ι ι ℝ) (r : ℝ) :
    W + (2 * r) • ((1 / 2 : ℝ) •
        (Matrix.vecMulVec n w + (Matrix.vecMulVec n w).transpose)) -
        Matrix.vecMulVec (w + r • n) (w + r • n) =
      (W - Matrix.vecMulVec w w) - r ^ 2 • Matrix.vecMulVec n n := by
  exact AdmissibleEuler.MatrixPerturbation.reynoldsStress_perturbation w n W r

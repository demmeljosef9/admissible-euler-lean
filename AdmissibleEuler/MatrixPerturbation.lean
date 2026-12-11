module

public import Mathlib

/-!
# Matrix algebra for the local oscillation lemma

This file formalizes the pointwise identities in Step A of the paper's lemma
`local-oscillations`, and the frozen-background identity in Step B.  Matrices
and outer products are the ordinary Mathlib matrices and `Matrix.vecMulVec`.
The vector `ι → ℝ` is used only through its coordinates and `dotProduct`;
its function-space norm is not used as a Euclidean norm.

These identities do not assert the existence of the localized PDE perturbation.
-/

@[expose] public section

namespace AdmissibleEuler.MatrixPerturbation

open scoped BigOperators

variable {ι : Type*}

/-- The symmetric part `A_sym = (A + Aᵀ) / 2` of a real square matrix. -/
def symmPart (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (A + A.transpose)

/-- The Reynolds stress `W - w ⊗ w`. -/
def reynoldsStress (w : ι → ℝ) (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  W - Matrix.vecMulVec w w

/-- The constant velocity perturbation `z = r n` in `eq:barzdef`. -/
def velocityIncrement (n : ι → ℝ) (r : ℝ) : ι → ℝ :=
  r • n

/-- The constant moment perturbation `Z = 2 r (n ⊗ w)_sym` in `eq:barzdef`. -/
def momentIncrement (w n : ι → ℝ) (r : ℝ) : Matrix ι ι ℝ :=
  (2 * r) • symmPart (Matrix.vecMulVec n w)

/-- A real self outer product is symmetric. -/
theorem outer_self_symmetric (n : ι → ℝ) :
    (Matrix.vecMulVec n n).transpose = Matrix.vecMulVec n n := by
  ext i j
  change n j * n i = n i * n j
  ring

/-- Symmetrization produces a symmetric matrix. -/
theorem symmPart_symmetric (A : Matrix ι ι ℝ) :
    (symmPart A).transpose = symmPart A := by
  ext i j
  change (1 / 2 : ℝ) * (A j i + A i j) = (1 / 2 : ℝ) * (A i j + A j i)
  ring

/-- The moment perturbation used in Step A is symmetric. -/
theorem momentIncrement_symmetric (w n : ι → ℝ) (r : ℝ) :
    (momentIncrement w n r).transpose = momentIncrement w n r := by
  ext i j
  change (2 * r) * ((1 / 2 : ℝ) * (n j * w i + n i * w j)) =
    (2 * r) * ((1 / 2 : ℝ) * (n i * w j + n j * w i))
  ring

/-- Exact cancellation of the cross terms, equation `reynoldscorr` in the paper. -/
theorem reynoldsStress_perturbation
    (w n : ι → ℝ) (W : Matrix ι ι ℝ) (r : ℝ) :
    reynoldsStress (w + velocityIncrement n r) (W + momentIncrement w n r) =
      reynoldsStress w W - r ^ 2 • Matrix.vecMulVec n n := by
  ext i j
  change W i j + (2 * r) * ((1 / 2 : ℝ) * (n i * w j + n j * w i)) -
      (w i + r * n i) * (w j + r * n j) =
    W i j - w i * w j - r ^ 2 * (n i * n j)
  ring

/-- The exact frozen-background error formula in `eq:reynoldsboundbelow`.

The manuscript also subtracts and adds the frozen stress; those two terms
cancel. This statement retains the actual background stress and the same
symmetrized error term, without an additional matrix parameter.
-/
theorem reynoldsStress_frozen_perturbation
    (w wBar n : ι → ℝ) (W : Matrix ι ι ℝ) (r : ℝ) :
    reynoldsStress (w + velocityIncrement n r) (W + momentIncrement wBar n r) =
      reynoldsStress w W - r ^ 2 • Matrix.vecMulVec n n +
        (2 * r) • symmPart (Matrix.vecMulVec (wBar - w) n) := by
  ext i j
  change W i j + (2 * r) * ((1 / 2 : ℝ) * (n i * wBar j + n j * wBar i)) -
      (w i + r * n i) * (w j + r * n j) =
    W i j - w i * w j - r ^ 2 * (n i * n j) +
      (2 * r) * ((1 / 2 : ℝ) *
        ((wBar i - w i) * n j + (wBar j - w j) * n i))
  ring

section Finite

variable [Fintype ι]

/-- The trace identity `tr(a ⊗ b) = a · b`, using Mathlib's ordinary trace. -/
theorem trace_outer (a b : ι → ℝ) :
    Matrix.trace (Matrix.vecMulVec a b) = dotProduct a b :=
  Matrix.trace_vecMulVec a b

/-- The trace of `n ⊗ n` is the sum of the squares of its coordinates. -/
theorem trace_outer_self (n : ι → ℝ) :
    Matrix.trace (Matrix.vecMulVec n n) = ∑ i, (n i) ^ 2 := by
  rw [trace_outer]
  simp only [dotProduct, pow_two]

/-- Trace reduction by the rank-one perturbation from Step A. -/
theorem trace_reynoldsStress_perturbation
    (w n : ι → ℝ) (W : Matrix ι ι ℝ) (r : ℝ) :
    Matrix.trace
        (reynoldsStress (w + velocityIncrement n r) (W + momentIncrement w n r)) =
      Matrix.trace (reynoldsStress w W) - r ^ 2 * dotProduct n n := by
  simp only [reynoldsStress_perturbation, Matrix.trace_sub, Matrix.trace_smul,
    trace_outer, smul_eq_mul]

/-- For a unit direction, the trace decreases by exactly `r²`. -/
theorem trace_reynoldsStress_perturbation_unit
    (w n : ι → ℝ) (W : Matrix ι ι ℝ) (r : ℝ)
    (hn : dotProduct n n = 1) :
    Matrix.trace
        (reynoldsStress (w + velocityIncrement n r) (W + momentIncrement w n r)) =
      Matrix.trace (reynoldsStress w W) - r ^ 2 := by
  rw [trace_reynoldsStress_perturbation, hn, mul_one]

end Finite

end AdmissibleEuler.MatrixPerturbation

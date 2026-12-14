module

public import Mathlib

/-!
# Matrix algebra for the local oscillation lemma

This file formalizes the pointwise identities and constant matrix positivity
argument in Step A of the paper's lemma `local-oscillations`, and the
frozen-background identity in Step B. Matrices and outer products are the
ordinary Mathlib matrices and `Matrix.vecMulVec`.
The vector `ι → ℝ` is used only through its coordinates and `dotProduct`;
its function-space norm is not used as a Euclidean norm.

The finite-dimensional spectral helper supplies a unit eigendirection with
eigenvalue at least the trace divided by the dimension. These results do not
assert the existence of the localized PDE perturbation.
-/

@[expose] public section

noncomputable section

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

/-- The action of a self outer product is projection onto its direction,
scaled by that direction's squared length when the direction is not unit. -/
theorem outer_self_mulVec (n x : ι → ℝ) :
    (Matrix.vecMulVec n n).mulVec x = dotProduct n x • n := by
  ext i
  change (∑ j, (n i * n j) * x j) = (∑ j, n j * x j) * n i
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The quadratic form of `n ⊗ n` is `(n · x)²`. -/
theorem quadratic_outer_self (n x : ι → ℝ) :
    dotProduct x ((Matrix.vecMulVec n n).mulVec x) = (dotProduct n x) ^ 2 := by
  simp only [outer_self_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x n, pow_two]

/-- A positive semidefinite matrix controls the squared component in any
unit eigendirection. The proof tests positivity on `x - (n · x) n`. -/
theorem eigenvector_quadratic_le
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef)
    {n : ι → ℝ} {eigenvalue : ℝ}
    (hn : dotProduct n n = 1)
    (heig : R.mulVec n = eigenvalue • n) (x : ι → ℝ) :
    eigenvalue * (dotProduct n x) ^ 2 ≤ dotProduct x (R.mulVec x) := by
  have hsym : dotProduct n (R.mulVec x) = dotProduct x (R.mulVec n) := by
    simpa only [star_trivial] using
      hR.isHermitian.star_dotProduct_mulVec_comm n x
  have hcross : dotProduct n (R.mulVec x) = eigenvalue * dotProduct n x := by
    calc
      dotProduct n (R.mulVec x) = dotProduct x (R.mulVec n) := hsym
      _ = eigenvalue * dotProduct x n := by
        simp only [heig, dotProduct_smul, smul_eq_mul]
      _ = eigenvalue * dotProduct n x := by rw [dotProduct_comm x n]
  have hpos : 0 ≤ dotProduct (x - dotProduct n x • n)
      (R.mulVec (x - dotProduct n x • n)) := by
    simpa only [star_trivial] using
      hR.dotProduct_mulVec_nonneg (x - dotProduct n x • n)
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, heig,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, hcross, hn, dotProduct_comm x n] at hpos
  nlinarith

/-- The factor `1/2` in Step A of `local-oscillations`, stated as a
quadratic-form inequality. A largest eigenvalue is not needed for this part. -/
theorem rankOne_sub_half_quadratic
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef)
    {n : ι → ℝ} {eigenvalue r : ℝ}
    (hn : dotProduct n n = 1)
    (heig : R.mulVec n = eigenvalue • n)
    (hr : r ^ 2 ≤ eigenvalue / 2) (x : ι → ℝ) :
    (1 / 2 : ℝ) * dotProduct x (R.mulVec x) ≤
      dotProduct x ((R - r ^ 2 • Matrix.vecMulVec n n).mulVec x) := by
  have hcomp := eigenvector_quadratic_le hR hn heig x
  have hsize := mul_le_mul_of_nonneg_right hr (sq_nonneg (dotProduct n x))
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, quadratic_outer_self]
  nlinarith

/-- The constant rank-one perturbation preserves positive definiteness when
`r² ≤ eigenvalue/2`, as asserted in Step A of `local-oscillations`.

This theorem assumes a supplied unit eigenvector. The existence theorem below
supplies one with the required trace bound. PDE localization remains separate.
-/
theorem rankOne_sub_posDef
    {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {n : ι → ℝ} {eigenvalue r : ℝ}
    (hn : dotProduct n n = 1)
    (heig : R.mulVec n = eigenvalue • n)
    (hr : r ^ 2 ≤ eigenvalue / 2) :
    (R - r ^ 2 • Matrix.vecMulVec n n).PosDef := by
  have hOuter : (Matrix.vecMulVec n n).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    change star (n j * n i) = n i * n j
    simp only [star_trivial]
    ring
  have hSym := hR.isHermitian.sub (hOuter.smul (IsSelfAdjoint.all (r ^ 2)))
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hSym
  intro x hx
  have hQ : 0 < dotProduct x (R.mulVec x) := by
    simpa only [star_trivial] using hR.dotProduct_mulVec_pos hx
  have hLower := rankOne_sub_half_quadratic hR.posSemidef hn heig hr x
  have hHalf : 0 < (1 / 2 : ℝ) * dotProduct x (R.mulVec x) :=
    mul_pos (by norm_num) hQ
  simpa only [star_trivial] using lt_of_lt_of_le hHalf hLower

/-- Positivity of the actual Reynolds stress after the Step A perturbation,
under the paper's size restriction in a supplied unit eigendirection. -/
theorem reynoldsStress_perturbation_posDef
    (w n : ι → ℝ) (W : Matrix ι ι ℝ) (r eigenvalue : ℝ)
    (hR : (reynoldsStress w W).PosDef)
    (hn : dotProduct n n = 1)
    (heig : (reynoldsStress w W).mulVec n = eigenvalue • n)
    (hr : r ^ 2 ≤ eigenvalue / 2) :
    (reynoldsStress (w + velocityIncrement n r)
      (W + momentIncrement w n r)).PosDef := by
  rw [reynoldsStress_perturbation]
  exact rankOne_sub_posDef hR hn heig hr

/-- A positive definite real matrix has a unit eigendirection whose positive
eigenvalue is at least the average eigenvalue `trace R / card ι`.

The proof chooses a largest member of the finite eigenvalue list. The result
only exposes the numerical bound required by the local oscillation argument.
-/
theorem exists_unit_eigenvector_trace_le [Nonempty ι]
    {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    ∃ (n : ι → ℝ) (eigenvalue : ℝ),
      dotProduct n n = 1 ∧
      R.mulVec n = eigenvalue • n ∧
      0 < eigenvalue ∧
      Matrix.trace R / (Fintype.card ι : ℝ) ≤ eigenvalue := by
  classical
  let hH : R.IsHermitian := hR.isHermitian
  obtain ⟨i, hi⟩ := Finite.exists_max hH.eigenvalues
  have hunit : dotProduct (⇑(hH.eigenvectorBasis i))
      (⇑(hH.eigenvectorBasis i)) = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      hH.eigenvectorBasis.inner_eq_one i
  have htrace : Matrix.trace R ≤
      hH.eigenvalues i * (Fintype.card ι : ℝ) := by
    calc
      Matrix.trace R = ∑ j, hH.eigenvalues j := by
        simpa using hH.trace_eq_sum_eigenvalues
      _ ≤ ∑ _j : ι, hH.eigenvalues i :=
        Finset.sum_le_sum fun j _ ↦ hi j
      _ = hH.eigenvalues i * (Fintype.card ι : ℝ) := by
        simp [mul_comm]
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  refine ⟨⇑(hH.eigenvectorBasis i), hH.eigenvalues i, hunit,
    hH.mulVec_eigenvectorBasis i, ?_, (div_le_iff₀ hcard).mpr htrace⟩
  exact hR.eigenvalues_pos i

/-- A positive definite Reynolds stress supplies a unit eigendirection with
the trace bound, and every amplitude satisfying `r² ≤ eigenvalue/2` gives a
positive definite stress after the Step A perturbation.
-/
theorem exists_reynoldsStress_perturbation_posDef [Nonempty ι]
    (w : ι → ℝ) (W : Matrix ι ι ℝ)
    (hR : (reynoldsStress w W).PosDef) :
    ∃ (n : ι → ℝ) (eigenvalue : ℝ),
      dotProduct n n = 1 ∧
      (reynoldsStress w W).mulVec n = eigenvalue • n ∧
      0 < eigenvalue ∧
      Matrix.trace (reynoldsStress w W) / (Fintype.card ι : ℝ) ≤ eigenvalue ∧
      ∀ r : ℝ, r ^ 2 ≤ eigenvalue / 2 →
        (reynoldsStress (w + velocityIncrement n r)
          (W + momentIncrement w n r)).PosDef := by
  obtain ⟨n, eigenvalue, hn, heig, hpos, htrace⟩ :=
    exists_unit_eigenvector_trace_le hR
  refine ⟨n, eigenvalue, hn, heig, hpos, htrace, ?_⟩
  intro r hr
  exact reynoldsStress_perturbation_posDef w n W r eigenvalue hR hn heig hr

end Finite

end AdmissibleEuler.MatrixPerturbation

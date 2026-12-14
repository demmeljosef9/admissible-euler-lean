module

public import Mathlib

/-!
# Perpendicular direction and antisymmetric matrix for the localized waves

Step C of the paper's lemma `local-oscillations` chooses a unit vector `k`
perpendicular to the unit eigendirection `n`. This file supplies that choice
when `d > 1` and the elementary matrix identities for `[n ⊗ k]_asym`.

The coordinate vectors use `dotProduct` for Euclidean length. The existence
proof passes through `EuclideanSpace`; no function-space norm is used as a
Euclidean norm. The differential potential, localization, and PDE identities
are separate obligations.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.PerpendicularDirection

open scoped BigOperators

/-- In the paper's dimension range, every unit direction has a perpendicular
unit direction. This is the choice of `k_j` in Step C of `local-oscillations`.
-/
theorem exists_unit_perpendicular {d : ℕ} (hd : 1 < d)
    (n : Fin d → ℝ) (hn : dotProduct n n = 1) :
    ∃ k : Fin d → ℝ, dotProduct k k = 1 ∧ dotProduct n k = 0 := by
  classical
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 n
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, hd⟩
  have hself : inner ℝ v v = 1 := by
    simpa only [v, EuclideanSpace.inner_toLp_toLp, star_trivial] using hn
  have hv : Orthonormal ℝ
      (({i0} : Set (Fin d)).domRestrict (fun _ : Fin d ↦ v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := by
      apply Subtype.ext
      exact (Set.mem_singleton_iff.mp i.property).trans
        (Set.mem_singleton_iff.mp j.property).symm
    change inner ℝ v v = if i = j then 1 else 0
    rw [if_pos hij]
    exact hself
  obtain ⟨b, hb⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (ι := Fin d)
      (v := fun _ : Fin d ↦ v) (s := ({i0} : Set (Fin d)))
      finrank_euclideanSpace hv
  have hb0 : b i0 = v := hb i0 (by simp)
  have hi10 : i1 ≠ i0 := by
    intro h
    have hval : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  refine ⟨⇑(b i1), ?_, ?_⟩
  · simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      b.inner_eq_one i1
  · have horth : inner ℝ (b i1) v = 0 := by
      rw [← hb0]
      exact b.inner_eq_zero hi10
    simpa [v, EuclideanSpace.inner_eq_star_dotProduct] using horth

variable {ι : Type*}

/-- The antisymmetric part `[n ⊗ k]_asym = (n ⊗ k - k ⊗ n) / 2` used
in the potential `Q_j` in Step C of `local-oscillations`. -/
def antisymmOuter (n k : ι → ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (Matrix.vecMulVec n k - Matrix.vecMulVec k n)

/-- The matrix in the potential is antisymmetric. -/
theorem antisymmOuter_transpose (n k : ι → ℝ) :
    (antisymmOuter n k).transpose = -antisymmOuter n k := by
  ext i j
  change (1 / 2 : ℝ) * (n j * k i - k j * n i) =
    -((1 / 2 : ℝ) * (n i * k j - k i * n j))
  ring

section Finite

variable [Fintype ι]

/-- The coordinate action of an outer product. -/
theorem outer_mulVec (a b x : ι → ℝ) :
    (Matrix.vecMulVec a b).mulVec x = dotProduct b x • a := by
  ext i
  change (∑ j, (a i * b j) * x j) = (∑ j, b j * x j) * a i
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The action of the antisymmetric matrix, before imposing unit length or
orthogonality. -/
theorem antisymmOuter_mulVec (n k x : ι → ℝ) :
    (antisymmOuter n k).mulVec x =
      (1 / 2 : ℝ) • (dotProduct k x • n - dotProduct n x • k) := by
  simp only [antisymmOuter, Matrix.smul_mulVec, Matrix.sub_mulVec, outer_mulVec]

/-- For a unit `k` perpendicular to `n`, the matrix sends `k` to `n/2`.
This gives the normalization used by the factor `-2` in the potential. -/
theorem antisymmOuter_mulVec_right (n k : ι → ℝ)
    (hk : dotProduct k k = 1) (hnk : dotProduct n k = 0) :
    (antisymmOuter n k).mulVec k = (1 / 2 : ℝ) • n := by
  simp only [antisymmOuter_mulVec, hk, hnk, one_smul, zero_smul, sub_zero]

/-- For a unit `n` perpendicular to `k`, the matrix sends `n` to `-k/2`. -/
theorem antisymmOuter_mulVec_left (n k : ι → ℝ)
    (hn : dotProduct n n = 1) (hnk : dotProduct n k = 0) :
    (antisymmOuter n k).mulVec n = -((1 / 2 : ℝ) • k) := by
  have hkn : dotProduct k n = 0 := (dotProduct_comm k n).trans hnk
  simp only [antisymmOuter_mulVec, hn, hkn, one_smul, zero_smul, zero_sub, smul_neg]

end Finite

end AdmissibleEuler.PerpendicularDirection

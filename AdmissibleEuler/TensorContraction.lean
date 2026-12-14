module

public import AdmissibleEuler.TorusEnergy
import Mathlib.Tactic.Ring

/-!
# Coordinate form of the Euler quadratic pairing

For a spatial derivative `A`, its matrix entry in row `i` and column `j`
is `(A (EuclideanSpace.single j 1)) i`. The identity below identifies the
actual Euclidean pairing `inner ℝ v (A v)` with the coordinate contraction
`(v ⊗ v) : A` in Definition 1. No symmetry of `A` is needed.
-/

public section

namespace AdmissibleEuler

open scoped BigOperators

/-- The nonlinear pairing in the weak equation equals the paper's tensor
contraction, with derivative column `j` obtained by applying `A` to the
standard Euclidean vector in direction `j`. -/
theorem inner_operator_eq_tensor_contraction {d : ℕ}
    (A : SpatialVector d →L[ℝ] SpatialVector d) (v : SpatialVector d) :
    inner ℝ v (A v) =
      ∑ i : Fin d, ∑ j : Fin d,
        v i * v j * (A (EuclideanSpace.single j (1 : ℝ))) i := by
  have hexp : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    simpa only [PiLp.basisFun_repr, PiLp.basisFun_apply] using
      ((PiLp.basisFun 2 ℝ (Fin d)).sum_repr v).symm
  have hAv : A v =
      ∑ j : Fin d, v j • A (EuclideanSpace.single j (1 : ℝ)) := by
    calc
      A v = A (∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ)) :=
        congrArg A hexp
      _ = ∑ j : Fin d, v j • A (EuclideanSpace.single j (1 : ℝ)) := by
        simp only [map_sum, map_smul]
  calc
    inner ℝ v (A v) =
        inner ℝ v (∑ j : Fin d, v j • A (EuclideanSpace.single j (1 : ℝ))) :=
      congrArg (fun w : SpatialVector d ↦ inner ℝ v w) hAv
    _ = ∑ j : Fin d, v j * inner ℝ v (A (EuclideanSpace.single j (1 : ℝ))) := by
      simp only [inner_sum, inner_smul_right]
    _ = ∑ j : Fin d, ∑ i : Fin d,
        v j * ((A (EuclideanSpace.single j (1 : ℝ))) i * v i) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        star_trivial, Finset.mul_sum]
    _ = ∑ i : Fin d, ∑ j : Fin d,
        v i * v j * (A (EuclideanSpace.single j (1 : ℝ))) i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro j _hj
      ring

end AdmissibleEuler

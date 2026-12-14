module

public import AdmissibleEuler.TorusEnergy
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Spatial derivatives on the torus via periodic Euclidean lifts

The paper differentiates smooth tests on `(ℝ / ℤ)^d`. This module supplies
the projection from the actual Euclidean space and defines the spatial
derivative by differentiating the lifted function. Translation invariance
proves that this derivative has the same value at every lift of a torus point.

A canonical representative in the product of `[0, 1)` intervals is used only
to define the descended value. Independence from that representative is
proved explicitly. No continuity of the representative is asserted.

The total `fderiv` is available for any function. The final theorem requires
a smooth Euclidean lift and proves that the descended value is its actual
Fréchet derivative. Continuity and boundedness of the descended derivative,
and the full time-dependent test class, remain separate obligations.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open scoped ContDiff

/-- The coordinatewise quotient projection `ℝ^d → (ℝ / ℤ)^d`, regarded as
an additive homomorphism. Its domain has the Euclidean norm. -/
def torusProjection (d : ℕ) : SpatialVector d →+ Torus d where
  toFun x := fun i ↦ (x i : AddCircle (1 : ℝ))
  map_zero' := by
    funext i
    rfl
  map_add' x y := by
    funext i
    rfl

@[simp]
theorem torusProjection_apply (d : ℕ) (x : SpatialVector d) (i : Fin d) :
    torusProjection d x i = (x i : AddCircle (1 : ℝ)) :=
  rfl

/-- The Euclidean representative with every coordinate in `[0, 1)`. -/
def torusRepresentative {d : ℕ} (y : Torus d) : SpatialVector d :=
  WithLp.toLp 2 (fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (y i)).val)

/-- Projecting the chosen representative returns the original torus point. -/
@[simp]
theorem torusProjection_representative {d : ℕ} (y : Torus d) :
    torusProjection d (torusRepresentative y) = y := by
  funext i
  exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := y i)

theorem torusProjection_surjective (d : ℕ) :
    Function.Surjective (torusProjection d) := by
  intro y
  exact ⟨torusRepresentative y, torusProjection_representative y⟩

section Translation

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Translation invariance of a function implies translation invariance of
its total Fréchet derivative. Differentiability is not needed for this identity.
-/
theorem fderiv_eq_of_translate_eq (f : E → F) (c : E)
    (hperiod : ∀ x, f (x + c) = f x) (x : E) :
    fderiv ℝ f (x + c) = fderiv ℝ f x := by
  calc
    fderiv ℝ f (x + c) = fderiv ℝ (fun y ↦ f (y + c)) x :=
      (fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) c).symm
    _ = fderiv ℝ f x :=
      congrArg (fun g : E → F ↦ fderiv ℝ g x) (funext hperiod)

end Translation

section SpatialDerivative

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of an actual torus lift is constant on every fiber of
the projection. The proof uses the kernel translation `y - x`. -/
theorem liftedFDeriv_eq_of_projection_eq
    {d : ℕ} (φ : Torus d → F) {x y : SpatialVector d}
    (hxy : torusProjection d x = torusProjection d y) :
    fderiv ℝ (fun z : SpatialVector d ↦ φ (torusProjection d z)) x =
      fderiv ℝ (fun z : SpatialVector d ↦ φ (torusProjection d z)) y := by
  have hperiod : ∀ z : SpatialVector d,
      φ (torusProjection d (z + (y - x))) = φ (torusProjection d z) := by
    intro z
    apply congrArg φ
    rw [map_add, map_sub, hxy, sub_self, add_zero]
  have hderiv := fderiv_eq_of_translate_eq
    (fun z : SpatialVector d ↦ φ (torusProjection d z)) (y - x) hperiod x
  have hshift : x + (y - x) = y := by
    calc
      x + (y - x) = (y - x) + x := add_comm _ _
      _ = y := sub_add_cancel y x
  simpa only [hshift] using hderiv.symm

/-- The spatial derivative on the torus, defined through the Euclidean lift.
Its value is independent of the chosen representative by the pullback theorem.
-/
def spatialDerivative {d : ℕ} (φ : Torus d → F) (y : Torus d) :
    SpatialVector d →L[ℝ] F :=
  fderiv ℝ (fun x : SpatialVector d ↦ φ (torusProjection d x))
    (torusRepresentative y)

/-- Pulling the descended derivative back to any Euclidean representative
gives precisely the derivative of the lifted function. -/
@[simp]
theorem spatialDerivative_projection {d : ℕ} (φ : Torus d → F)
    (x : SpatialVector d) :
    spatialDerivative φ (torusProjection d x) =
      fderiv ℝ (fun z : SpatialVector d ↦ φ (torusProjection d z)) x := by
  unfold spatialDerivative
  exact liftedFDeriv_eq_of_projection_eq φ
    (torusProjection_representative (torusProjection d x))

/-- For a smooth Euclidean lift, the descended value is the actual Fréchet
derivative at every representative. Here `∞` denotes smoothness, not analyticity.
-/
theorem spatialDerivative_hasFDerivAt {d : ℕ} (φ : Torus d → F)
    (hφ : ContDiff ℝ ∞ (fun x : SpatialVector d ↦ φ (torusProjection d x)))
    (x : SpatialVector d) :
    HasFDerivAt (fun z : SpatialVector d ↦ φ (torusProjection d z))
      (spatialDerivative φ (torusProjection d x)) x := by
  rw [spatialDerivative_projection]
  exact ((hφ.differentiable (by simp)) x).hasFDerivAt

end SpatialDerivative

end AdmissibleEuler

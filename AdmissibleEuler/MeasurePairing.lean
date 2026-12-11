module

public import AdmissibleEuler.MeasureEnergy
public import AdmissibleEuler.SpatialIntegrals
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Tactic.Ring

/-!
# Actual continuous-test pairings of finite matrix measures

Each scalar entry of a matrix moment is a genuine finite signed measure.
Its action on continuous tests is the vector-measure integral with scalar
multiplication as pairing. Integrability against its total variation is
proved, and the action is bundled as a continuous linear functional.

A matrix test field is a finite matrix of continuous scalar functions.
Summing the component pairings gives the actual contraction in Definition 2.
Continuous operator fields supply these entries by evaluation on the
standard Euclidean basis. This permits singular moments and never replaces
them by densities.

Weak measurability on the nonnegative half-line means a.e. measurability
of every scalar continuous-test pairing of every component. This is the
Lebesgue-measurable version of the source condition; finite matrix sums are
then measurable too. Time-dependent tests and their integrability require
separate arguments using the source trace bound.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ContinuousLinearMap Filter
open scoped BigOperators

/-- The supremum variation of a finite signed measure is finite, by its
equality with the finite Jordan total variation. -/
instance signedMeasure_variation_isFinite {X : Type*} [MeasurableSpace X]
    (ν : SignedMeasure X) : IsFiniteMeasure ν.variation := by
  rw [← ν.totalVariation_eq_variation]
  infer_instance

/-- Every continuous scalar torus test is integrable against the variation
of each finite signed moment entry. -/
theorem continuousTest_signedMeasure_integrable {d : ℕ}
    (ν : SignedMeasure (Torus d)) (f : C(Torus d, ℝ)) : ν.Integrable f := by
  exact memLp_one_iff_integrable.mp
    (ContinuousMap.memLp (μ := ν.variation) (p := 1) ℝ f)

/-- Genuine signed-measure integration, as a bounded linear functional on
the continuous scalar tests with their uniform norm. -/
def signedMeasurePairing {d : ℕ} (ν : SignedMeasure (Torus d)) :
    C(Torus d, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ᵛ x, f x ∂•ν
      map_add' := fun f g => VectorMeasure.integral_fun_add
        (continuousTest_signedMeasure_integrable ν f)
        (continuousTest_signedMeasure_integrable ν g)
      map_smul' := fun c f => VectorMeasure.integral_fun_smul ν (lsmul ℝ ℝ) c f }
    (‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * ν.variation.real Set.univ)
    (fun f => by
      calc
        ‖∫ᵛ x, f x ∂•ν‖ ≤
            ‖f‖ * ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
              ν.variation.real Set.univ :=
          VectorMeasure.norm_integral_le_of_norm_le_const
            (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)
        _ = (‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
            ν.variation.real Set.univ) * ‖f‖ := by ring)

/-- The functional evaluates to the actual signed-measure integral. -/
theorem signedMeasurePairing_apply {d : ℕ} (ν : SignedMeasure (Torus d))
    (f : C(Torus d, ℝ)) :
    signedMeasurePairing ν f = ∫ᵛ x, f x ∂•ν := rfl

/-- Pairing a constant test gives the constant times the total signed mass.
-/
theorem signedMeasurePairing_const {d : ℕ} (ν : SignedMeasure (Torus d))
    (c : ℝ) :
    signedMeasurePairing ν (ContinuousMap.const (Torus d) c) = c * ν Set.univ := by
  simp [signedMeasurePairing_apply, VectorMeasure.integral_const]

/-- The pairing is additive in the signed measure. Integrability for both
measures is supplied by continuity of the test on the compact torus. -/
theorem signedMeasurePairing_add_measure {d : ℕ}
    (ν η : SignedMeasure (Torus d)) (f : C(Torus d, ℝ)) :
    signedMeasurePairing (ν + η) f =
      signedMeasurePairing ν f + signedMeasurePairing η f := by
  exact VectorMeasure.integral_add_vectorMeasure
    (continuousTest_signedMeasure_integrable ν f)
    (continuousTest_signedMeasure_integrable η f)

/-- A matrix of actual continuous scalar tests on the torus. -/
abbrev MatrixTestField (d : ℕ) := Fin d → Fin d → C(Torus d, ℝ)

/-- The actual matrix-measure contraction, summed over its scalar entries.
-/
def matrixMeasurePairing {d : ℕ} (V : MatrixSignedMeasure d)
    (A : MatrixTestField d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, signedMeasurePairing (V i j) (A i j)

/-- Addition of continuous matrix tests is respected by the pairing. -/
theorem matrixMeasurePairing_add {d : ℕ} (V : MatrixSignedMeasure d)
    (A B : MatrixTestField d) :
    matrixMeasurePairing V (A + B) =
      matrixMeasurePairing V A + matrixMeasurePairing V B := by
  simp [matrixMeasurePairing, Finset.sum_add_distrib]

/-- Scalar multiplication of continuous matrix tests is respected. -/
theorem matrixMeasurePairing_smul {d : ℕ} (V : MatrixSignedMeasure d)
    (c : ℝ) (A : MatrixTestField d) :
    matrixMeasurePairing V (c • A) = c * matrixMeasurePairing V A := by
  simp [matrixMeasurePairing, Finset.mul_sum]

/-- Matrix-measure addition is respected without any absolute-continuity
restriction on either moment. -/
theorem matrixMeasurePairing_add_measure {d : ℕ} (V W : MatrixSignedMeasure d)
    (A : MatrixTestField d) :
    matrixMeasurePairing (V + W) A =
      matrixMeasurePairing V A + matrixMeasurePairing W A := by
  simp [matrixMeasurePairing, signedMeasurePairing_add_measure,
    Finset.sum_add_distrib]

/-- The continuous matrix test determined by a continuous spatial operator
field, in the same standard-basis convention as spatial divergence. -/
def operatorTestField {d : ℕ}
    (A : Torus d → SpatialVector d →L[ℝ] SpatialVector d) (hA : Continuous A) :
    MatrixTestField d :=
  fun i j => ⟨fun x => inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (A x (EuclideanSpace.single j (1 : ℝ))),
    continuous_const.inner (hA.clm_apply continuous_const)⟩

/-- The operator-derived matrix entry is the ordinary derivative coordinate.
-/
theorem operatorTestField_apply {d : ℕ}
    (A : Torus d → SpatialVector d →L[ℝ] SpatialVector d) (hA : Continuous A)
    (i j : Fin d) (x : Torus d) :
    operatorTestField A hA i j x = (A x (EuclideanSpace.single j (1 : ℝ))) i := by
  simp [operatorTestField, EuclideanSpace.inner_single_left]

/-- Componentwise weak measurability on the source time half-line, in the
Lebesgue a.e.-measurable sense, tested against every continuous scalar field.
-/
def IsWeaklyMeasurableMoment {d : ℕ} (V : ℝ → MatrixSignedMeasure d) : Prop :=
  ∀ (i j : Fin d) (f : C(Torus d, ℝ)),
    AEMeasurable (fun t => signedMeasurePairing (V t i j) f)
      (volume.restrict (Set.Ici (0 : ℝ)))

/-- Weak measurability supplies the actual pairing with every fixed
continuous matrix field, by finite summation of its component tests. -/
theorem IsWeaklyMeasurableMoment.matrixMeasurePairing {d : ℕ}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsWeaklyMeasurableMoment V)
    (A : MatrixTestField d) :
    AEMeasurable (fun t => AdmissibleEuler.matrixMeasurePairing (V t) A)
      (volume.restrict (Set.Ici (0 : ℝ))) := by
  unfold AdmissibleEuler.matrixMeasurePairing
  exact Finset.aemeasurable_fun_sum _ fun i _ =>
    Finset.aemeasurable_fun_sum _ fun j _ => hV i j (A i j)

end AdmissibleEuler

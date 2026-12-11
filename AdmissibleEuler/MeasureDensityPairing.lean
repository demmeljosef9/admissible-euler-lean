module

public import AdmissibleEuler.MeasurePairing
public import AdmissibleEuler.TensorContraction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Pairing the velocity density measure with continuous tests

The signed-measure pairing agrees with the ordinary integral against an
integrable density. The proof uses the actual decomposition of the density
measure into its positive and negative parts, integration against the two
finite positive measures, and the change-of-density theorem. Continuity on
the compact torus supplies all product integrability needed for the argument.

Finite summation then identifies the contraction of the velocity tensor
measure with a continuous operator field with the Euler integral
`∫ inner ℝ u (A u)`. This is the spatial identity needed to recover the
nonlinear weak equation from a measure-valued moment when its defect is zero.
It imposes no absolute-continuity assumption on general moment measures.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ContinuousLinearMap Filter
open scoped BigOperators MeasureTheory

/-- Multiplication by a continuous scalar torus test preserves integrability
of a scalar density for any underlying measure. -/
theorem continuousTest_mul_density_integrable {d : ℕ}
    {μ : Measure (Torus d)} {g : Torus d → ℝ}
    (hg : Integrable g μ) (f : C(Torus d, ℝ)) :
    Integrable (fun x => f x * g x) μ := by
  exact hg.bdd_mul f.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)

/-- On a finite positive measure, the signed-measure test pairing is the
ordinary Bochner integral. The two real scalar pairings agree by commutativity.
-/
theorem signedMeasurePairing_toSignedMeasure {d : ℕ}
    (μ : Measure (Torus d)) [IsFiniteMeasure μ] (f : C(Torus d, ℝ)) :
    signedMeasurePairing μ.toSignedMeasure f = ∫ x, f x ∂μ := by
  have hflip : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
    refine ContinuousLinearMap.ext (fun a => ?_)
    refine ContinuousLinearMap.ext (fun b => ?_)
    change b * a = a * b
    exact mul_comm b a
  calc
    signedMeasurePairing μ.toSignedMeasure f = ∫ᵛ x, f x ∂<•μ.toSignedMeasure := by
      rw [signedMeasurePairing_apply, hflip]
    _ = ∫ x, f x ∂μ := VectorMeasure.integral_toSignedMeasure

/-- A genuine integrable scalar density acts on every continuous scalar
test by its ordinary product integral. No density-pairing identity is assumed.
-/
theorem signedMeasurePairing_withDensity {d : ℕ}
    {μ : Measure (Torus d)} {g : Torus d → ℝ}
    (hg : Integrable g μ) (f : C(Torus d, ℝ)) :
    signedMeasurePairing (μ.withDensityᵥ g) f = ∫ x, f x * g x ∂μ := by
  let μpos : Measure (Torus d) := μ.withDensity (fun x => ENNReal.ofReal (g x))
  let μneg : Measure (Torus d) := μ.withDensity (fun x => ENNReal.ofReal (-g x))
  letI : IsFiniteMeasure μpos := isFiniteMeasure_withDensity_ofReal hg.2
  letI : IsFiniteMeasure μneg := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hdecomp : μ.withDensityᵥ g = μpos.toSignedMeasure - μneg.toSignedMeasure :=
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hg
  have hpos : Integrable (fun x => f x * max (g x) 0) μ :=
    continuousTest_mul_density_integrable hg.pos_part f
  have hneg : Integrable (fun x => f x * max (-g x) 0) μ :=
    continuousTest_mul_density_integrable hg.neg_part f
  have hipos : (∫ x, f x ∂μpos) = ∫ x, f x * max (g x) 0 ∂μ := by
    simpa only [μpos, ENNReal.toReal_ofReal', smul_eq_mul, mul_comm] using
      integral_withDensity_eq_integral_toReal_smul₀
        hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
        (fun x => f x)
  have hineg : (∫ x, f x ∂μneg) = ∫ x, f x * max (-g x) 0 ∂μ := by
    calc
      (∫ x, f x ∂μneg) = ∫ x, max (-g x) 0 * f x ∂μ := by
        simpa only [μneg, Pi.neg_apply, ENNReal.toReal_ofReal', smul_eq_mul] using
          integral_withDensity_eq_integral_toReal_smul₀
            hg.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
            (fun x => f x)
      _ = ∫ x, f x * max (-g x) 0 ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact mul_comm _ _
  calc
    signedMeasurePairing (μ.withDensityᵥ g) f =
        signedMeasurePairing μpos.toSignedMeasure f -
          signedMeasurePairing μneg.toSignedMeasure f := by
      rw [hdecomp]
      exact VectorMeasure.integral_sub_vectorMeasure
        (continuousTest_signedMeasure_integrable μpos.toSignedMeasure f)
        (continuousTest_signedMeasure_integrable μneg.toSignedMeasure f)
    _ = (∫ x, f x ∂μpos) - ∫ x, f x ∂μneg := by
      rw [signedMeasurePairing_toSignedMeasure, signedMeasurePairing_toSignedMeasure]
    _ = (∫ x, f x * max (g x) 0 ∂μ) - ∫ x, f x * max (-g x) 0 ∂μ := by
      rw [hipos, hineg]
    _ = ∫ x, f x * max (g x) 0 - f x * max (-g x) 0 ∂μ :=
      (integral_sub hpos hneg).symm
    _ = ∫ x, f x * g x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← mul_sub, max_zero_sub_eq_self]

/-- The velocity tensor measure gives exactly the Euler quadratic term
when paired with a continuous operator field. Every scalar summand is
integrable before the finite sums are moved inside the integral. -/
theorem matrixMeasurePairing_velocityMoment {d : ℕ} (u : VelocityL2 d)
    (A : Torus d → SpatialVector d →L[ℝ] SpatialVector d) (hA : Continuous A) :
    matrixMeasurePairing (velocityMoment u) (operatorTestField A hA) =
      ∫ x : Torus d, inner ℝ (u x) (A x (u x)) ∂torusVolume d := by
  have hterm (i j : Fin d) :
      Integrable (fun x : Torus d =>
        operatorTestField A hA i j x * (u x i * u x j)) (torusVolume d) :=
    continuousTest_mul_density_integrable (velocity_component_mul_integrable u i j)
      (operatorTestField A hA i j)
  calc
    matrixMeasurePairing (velocityMoment u) (operatorTestField A hA) =
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ x : Torus d, operatorTestField A hA i j x * (u x i * u x j)
            ∂torusVolume d := by
      unfold matrixMeasurePairing
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact signedMeasurePairing_withDensity (velocity_component_mul_integrable u i j)
        (operatorTestField A hA i j)
    _ = ∫ x : Torus d, ∑ i : Fin d, ∑ j : Fin d,
        operatorTestField A hA i j x * (u x i * u x j) ∂torusVolume d := by
      symm
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hterm i j)
    _ = ∫ x : Torus d, inner ℝ (u x) (A x (u x)) ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with x
      rw [inner_operator_eq_tensor_contraction]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [operatorTestField_apply]
      ring

end AdmissibleEuler

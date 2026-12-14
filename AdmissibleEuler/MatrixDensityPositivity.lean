module

public import AdmissibleEuler.SmoothLinearWeakEquation
public import AdmissibleEuler.MeasurePositivity
public import AdmissibleEuler.VelocityQuadraticMeasure

/-!
# Positivity of the actual signed matrix density

A continuous pointwise positive-semidefinite matrix field defines a
positive-semidefinite matrix of signed measures. This is proved on every
measurable spatial set by integrating its actual quadratic form, after
establishing integrability of each scalar summand.

For a continuous representative of a genuine L² velocity, the existing
velocity moment is exactly its tensor density. Thus the actual signed
Reynolds defect is the density of the pointwise Reynolds matrix. The
representative relation is explicit for a general L² class and is proved
for the continuous-field embedding. Coordinate vectors enter only through
dot products; the trace-energy identity uses the actual Euclidean norm.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.MatrixDensityPositivity

open MeasureTheory Filter Set MatrixPerturbation SmoothLinearWeakEquation
open scoped BigOperators Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem component_integrable
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A) (i j : Fin d) :
    Integrable (fun x => A x i j) (torusVolume d) :=
  continuous_torus_integrable _
    ((continuous_apply j).comp ((continuous_apply i).comp hA))

/-- Quadratic mass of the actual signed density equals the integral of
the pointwise quadratic form on every measurable set. -/
theorem matrixDensity_quadratic_apply
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A)
    (a : Fin d → ℝ) {s : Set (Torus d)} (hs : MeasurableSet s) :
    dotProduct a (Matrix.mulVec (fun i j => matrixDensity A i j s) a) =
      ∫ x in s, dotProduct a ((A x).mulVec a) ∂torusVolume d := by
  have hterm (i j : Fin d) : Integrable
      (fun x : Torus d => a i * (A x i j * a j)) ((torusVolume d).restrict s) :=
    (((component_integrable A hA i j).mul_const (a j)).const_mul (a i)).integrableOn
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d,
        ∫ x in s, a i * (A x i j * a j) ∂torusVolume d := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [matrixDensity_apply A hA i j hs, integral_const_mul, integral_mul_const]
    _ = ∫ x in s, ∑ i : Fin d, ∑ j : Fin d,
        a i * (A x i j * a j) ∂torusVolume d := by
      symm
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hterm i j)
    _ = _ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Pointwise positivity of a continuous matrix field implies positivity
of its genuine signed density on every measurable set. -/
theorem matrixDensity_isPosSemidefMeasure
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A)
    (hpos : ∀ x, (A x).PosSemidef) :
    IsPosSemidefMeasure (matrixDensity A) := by
  intro s hs
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    rw [matrixDensity_apply A hA j i hs, matrixDensity_apply A hA i j hs]
    apply integral_congr_ae
    filter_upwards with x
    simpa only [star_trivial] using (hpos x).isHermitian.apply i j
  · intro a
    simp only [star_trivial]
    change 0 ≤ dotProduct a (Matrix.mulVec (fun i j => matrixDensity A i j s) a)
    rw [matrixDensity_quadratic_apply A hA a hs]
    apply integral_nonneg
    intro x
    change 0 ≤ dotProduct a ((A x).mulVec a)
    simpa only [star_trivial] using (hpos x).dotProduct_mulVec_nonneg a

/-- Pointwise symmetry gives symmetry of the same actual signed measures. -/
theorem matrixDensity_symmetric
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A)
    (hsym : ∀ x, (A x).transpose = A x) (i j : Fin d) :
    matrixDensity A i j = matrixDensity A j i := by
  ext s hs
  rw [matrixDensity_apply A hA i j hs, matrixDensity_apply A hA j i hs]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [Matrix.transpose_apply] using
    congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j i) (hsym x)

/-- The literal signed trace mass is the integral of the actual matrix trace. -/
theorem matrixDensity_trace_apply
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A)
    {s : Set (Torus d)} (hs : MeasurableSet s) :
    (∑ i : Fin d, matrixDensity A i i s) = ∫ x in s, Matrix.trace (A x) ∂torusVolume d := by
  calc
    _ = ∑ i : Fin d, ∫ x in s, A x i i ∂torusVolume d := by
      apply Finset.sum_congr rfl
      intro i _
      exact matrixDensity_apply A hA i i hs
    _ = _ := by
      symm
      exact integral_finsetSum Finset.univ
        (fun i _ => (component_integrable A hA i i).integrableOn)

/-- Subtraction of continuous matrix fields agrees with subtraction of
their actual signed measures; integrability justifies integral subtraction. -/
theorem matrixDensity_sub
    (A B : Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : Continuous A) (hB : Continuous B) :
    matrixDensity (fun x => A x - B x) = matrixDensity A - matrixDensity B := by
  funext i j
  ext s hs
  change matrixDensity (fun x => A x - B x) i j s =
    matrixDensity A i j s - matrixDensity B i j s
  rw [matrixDensity_apply (fun x => A x - B x) (hA.sub hB) i j hs,
    matrixDensity_apply A hA i j hs, matrixDensity_apply B hB i j hs]
  exact integral_sub ((component_integrable A hA i j).integrableOn)
    ((component_integrable B hB i j).integrableOn)

/-- An explicit almost-everywhere representative relation identifies the
existing velocity moment with the same tensor density. -/
theorem velocityMoment_eq_matrixDensity_of_aeEq
    (u : VelocityL2 d) (f : Torus d → SpatialVector d)
    (hrep : (u : Torus d → SpatialVector d) =ᵐ[torusVolume d] f) :
    velocityMoment u = matrixDensity
      (fun x => Matrix.vecMulVec (fun i => f x i) (fun i => f x i)) :=
  velocityMoment_eq_withDensity_of_aeEq u f hrep.symm

private theorem outer_continuous
    (f : Torus d → SpatialVector d) (hf : Continuous f) :
    Continuous (fun x => Matrix.vecMulVec (fun i => f x i) (fun i => f x i)) := by
  have hc : Continuous (fun x => (f x : Fin d → ℝ)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.comp hf
  exact hc.matrix_vecMulVec hc

/-- The actual Reynolds defect measure is exactly the density of the
pointwise Reynolds matrix for the supplied continuous representative. -/
theorem reynolds_defect_eq_matrixDensity
    (u : VelocityL2 d) (f : Torus d → SpatialVector d) (hf : Continuous f)
    (hrep : (u : Torus d → SpatialVector d) =ᵐ[torusVolume d] f)
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A) :
    matrixDensity A - velocityMoment u =
      matrixDensity (fun x => reynoldsStress (fun i => f x i) (A x)) := by
  rw [velocityMoment_eq_matrixDensity_of_aeEq u f hrep]
  exact (matrixDensity_sub A
    (fun x => Matrix.vecMulVec (fun i => f x i) (fun i => f x i)) hA
    (outer_continuous f hf)).symm

/-- Continuous pointwise Reynolds positivity gives positivity of the
existing signed-measure defect, with no change of L² representative. -/
theorem reynolds_defect_isPosSemidefMeasure
    (u : VelocityL2 d) (f : Torus d → SpatialVector d) (hf : Continuous f)
    (hrep : (u : Torus d → SpatialVector d) =ᵐ[torusVolume d] f)
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A)
    (hpos : ∀ x, (reynoldsStress (fun i => f x i) (A x)).PosSemidef) :
    IsPosSemidefMeasure (matrixDensity A - velocityMoment u) := by
  rw [reynolds_defect_eq_matrixDensity u f hf hrep A hA]
  exact matrixDensity_isPosSemidefMeasure _ (hA.sub (outer_continuous f hf)) hpos

/-- For the actual continuous-field embedding, the representative relation
is discharged by the checked embedding theorem itself. -/
theorem continuousField_reynolds_defect_isPosSemidefMeasure
    (f : Torus d → SpatialVector d) (hf : Continuous f)
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A)
    (hpos : ∀ x, (reynoldsStress (fun i => f x i) (A x)).PosSemidef) :
    IsPosSemidefMeasure (matrixDensity A - velocityMoment (continuousFieldL2 f hf)) :=
  reynolds_defect_isPosSemidefMeasure (continuousFieldL2 f hf) f hf
    (continuousFieldL2_coeFn_ae f hf) A hA hpos

/-- The actual Reynolds-defect trace integrates matrix trace minus the
squared Euclidean velocity norm, on every measurable spatial set. -/
theorem reynolds_defect_trace_apply
    (u : VelocityL2 d) (f : Torus d → SpatialVector d) (hf : Continuous f)
    (hrep : (u : Torus d → SpatialVector d) =ᵐ[torusVolume d] f)
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A)
    {s : Set (Torus d)} (hs : MeasurableSet s) :
    (∑ i : Fin d, (matrixDensity A - velocityMoment u) i i s) =
      ∫ x in s, Matrix.trace (A x) - ‖f x‖ ^ 2 ∂torusVolume d := by
  rw [reynolds_defect_eq_matrixDensity u f hf hrep A hA,
    matrixDensity_trace_apply (fun x => reynoldsStress (fun i => f x i) (A x))
      (hA.sub (outer_continuous f hf)) hs]
  apply integral_congr_ae
  filter_upwards with x
  rw [reynoldsStress, Matrix.trace_sub, trace_outer_self, EuclideanSpace.real_norm_sq_eq]

end AdmissibleEuler.MatrixDensityPositivity

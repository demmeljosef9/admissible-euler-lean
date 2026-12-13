module

public import AdmissibleEuler.KernelCovariance
public import AdmissibleEuler.SpatialMomentRegularization
public import AdmissibleEuler.SpatialKernelVelocity
public import AdmissibleEuler.SpatialVelocityCorrection
public import AdmissibleEuler.WeightedSpatialKernelBound
public import AdmissibleEuler.MeasurePositivity
public import AdmissibleEuler.MatrixPerturbation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual spatial covariance for the corrected moment

At a fixed positive radius the same scalar kernel K and vector kernel Γ
satisfy ∫K=1, ∫Γ=0 and ‖Γ‖≤K. The scalar covariance argument therefore
applies to every direction of the actual L² velocity. Its matrix form is
the required positive semidefinite correction with h²I. Testing the original
possibly singular Reynolds defect against K then gives the same conclusion
for the actual regularized signed moment.

Only one fixed-time L² class is used, with its ordinary a.e. representative.
No jointly chosen representative of a time-dependent source is needed.
The subsequent time average and strict trace correction are separate steps.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.SpatialCovariance

open MeasureTheory Filter Set SpatialMomentRegularization
open scoped BigOperators

variable {d : ℕ}

private theorem quadratic_integral (F : Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hF : ∀ i j, Integrable (fun y => F y i j) (torusVolume d)) (ξ : Fin d → ℝ) :
    dotProduct ξ (Matrix.mulVec (fun i j => ∫ y, F y i j ∂torusVolume d) ξ) =
      ∫ y, dotProduct ξ ((F y).mulVec ξ) ∂torusVolume d := by
  have hi (i j : Fin d) : Integrable (fun y => ξ i * (F y i j * ξ j))
      (torusVolume d) := ((hF i j).mul_const (ξ j)).const_mul (ξ i)
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d, ∫ y, ξ i * (F y i j * ξ j) ∂torusVolume d := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum,
        integral_const_mul, integral_mul_const]
    _ = ∫ y, ∑ i : Fin d, ∑ j : Fin d, ξ i * (F y i j * ξ j) ∂torusVolume d := by
      symm
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hi i j)
    _ = _ := by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

private theorem quadratic_outer (a b ξ : Fin d → ℝ) :
    dotProduct ξ ((Matrix.vecMulVec a b).mulVec ξ) = dotProduct a ξ * dotProduct b ξ := by
  have hvec : (Matrix.vecMulVec a b).mulVec ξ = dotProduct b ξ • a := by
    ext i
    change (∑ j, (a i * b j) * ξ j) = (∑ j, b j * ξ j) * a i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hvec, dotProduct_smul, smul_eq_mul, dotProduct_comm ξ a, mul_comm]

/-- The literal scalar mean of the same kernel is the corresponding
component of the actual spatial velocity field. -/
theorem spatialKernelVelocity_inner_integral (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (x : Torus d) (ξ : SpatialVector d) :
    inner ℝ ξ (spatialKernelVelocity u r x) =
      ∫ y : Torus d, translatedSpatialKernel d (r : ℝ) x y * inner ℝ ξ (u y)
        ∂torusVolume d := by
  have hi (i : Fin d) : Integrable (fun y : Torus d =>
      ξ i * (translatedSpatialKernel d (r : ℝ) x y * u y i)) (torusVolume d) :=
    (spatialKernelVelocity_coordinate_integral u r x i).1.const_mul (ξ i)
  calc
    _ = ∑ i : Fin d, ξ i * ∫ y : Torus d,
        translatedSpatialKernel d (r : ℝ) x y * u y i ∂torusVolume d := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      rw [(spatialKernelVelocity_coordinate_integral u r x i).2]
      ring
    _ = ∫ y : Torus d, ∑ i : Fin d,
        ξ i * (translatedSpatialKernel d (r : ℝ) x y * u y i) ∂torusVolume d := by
      simp only [← integral_const_mul]
      exact (integral_finsetSum Finset.univ (fun i _ => hi i)).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The regularized actual velocity tensor has exactly the weighted
directional-square integral as its quadratic form. -/
theorem smoothedVelocityMoment_quadratic (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (x : Torus d) (ξ : SpatialVector d) :
    dotProduct (⇑ξ) ((smoothedMatrix (velocityMoment u) r x).mulVec (⇑ξ)) =
      ∫ y : Torus d, translatedSpatialKernel d (r : ℝ) x y * (inner ℝ ξ (u y)) ^ 2
        ∂torusVolume d := by
  let F : Torus d → Matrix (Fin d) (Fin d) ℝ := fun y =>
    translatedSpatialKernel d (r : ℝ) x y • Matrix.vecMulVec (u y) (u y)
  have hF (i j : Fin d) : Integrable (fun y => F y i j) (torusVolume d) :=
    continuousTest_mul_density_integrable (velocity_component_mul_integrable u i j)
      (translatedSpatialKernelMap d r x)
  have heq : smoothedMatrix (velocityMoment u) r x =
      fun i j => ∫ y, F y i j ∂torusVolume d := by
    ext i j
    exact signedMeasurePairing_withDensity (velocity_component_mul_integrable u i j)
      (translatedSpatialKernelMap d r x)
  rw [heq, quadratic_integral F hF]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [F, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    quadratic_outer, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, pow_two]

/-- The same actual symmetric velocity correction has the exact cross
quadratic form, with genuine coordinate integrability supplied by its definition. -/
theorem spatialVelocityCorrection_quadratic (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (x : Torus d) (ξ : SpatialVector d) :
    dotProduct (⇑ξ) ((spatialVelocityCorrection u r x).mulVec (⇑ξ)) =
      2 * ∫ y : Torus d, inner ℝ ξ (translatedWeightedSpatialKernel d (r : ℝ) x y) *
        inner ℝ ξ (u y) ∂torusVolume d := by
  let F : Torus d → Matrix (Fin d) (Fin d) ℝ := fun y =>
    Matrix.vecMulVec (translatedWeightedSpatialKernel d (r : ℝ) x y) (u y) +
      Matrix.vecMulVec (u y) (translatedWeightedSpatialKernel d (r : ℝ) x y)
  have hF (i j : Fin d) : Integrable (fun y => F y i j) (torusVolume d) := by
    apply (spatialVelocityCorrection_coordinate_integral u r x i j).1.congr
    exact Eventually.of_forall (fun y => by dsimp [F, Matrix.vecMulVec]; ring)
  have heq : spatialVelocityCorrection u r x = fun i j => ∫ y, F y i j ∂torusVolume d := by
    ext i j
    rw [(spatialVelocityCorrection_coordinate_integral u r x i j).2]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by dsimp [F, Matrix.vecMulVec]; ring)
  rw [heq, quadratic_integral F hF, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [F, Matrix.add_mulVec, dotProduct_add, quadratic_outer,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  ring

private theorem velocity_covariance_quadratic_nonneg (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (x : Torus d) (h : ℝ) (ξ : SpatialVector d) :
    0 ≤ dotProduct (⇑ξ) ((smoothedMatrix (velocityMoment u) r x -
        h • spatialVelocityCorrection u r x + h ^ 2 • 1 -
        Matrix.vecMulVec (spatialKernelVelocity u r x) (spatialKernelVelocity u r x)).mulVec (⇑ξ)) := by
  let k := translatedSpatialKernelMap d r x
  let G := translatedWeightedSpatialKernelMap d r x
  let g : C(Torus d, ℝ) := ⟨fun y => inner ℝ ξ (G y), continuous_const.inner G.continuous⟩
  let f : Torus d → ℝ := fun y => inner ℝ ξ (u y)
  have hf : Integrable f (torusVolume d) := by
    simpa only [real_inner_comm] using velocity_inner_continuous_integrable u
      (fun _ => ξ) continuous_const
  have hfLp : MemLp f 2 (torusVolume d) := MemLp.const_inner (𝕜 := ℝ) ξ (Lp.memLp u)
  have hf2 : Integrable (fun y => f y ^ 2) (torusVolume d) := by
    simpa only [Pi.mul_def, pow_two] using hfLp.integrable_mul hfLp
  have hg : Integrable (fun y => g y) (torusVolume d) :=
    continuous_torus_integrable _ g.continuous
  have hz : (∫ y : Torus d, g y ∂torusVolume d) = 0 := by
    change (∫ y : Torus d, (innerSL ℝ ξ) (translatedWeightedSpatialKernel d (r : ℝ) x y)
      ∂torusVolume d) = 0
    rw [(innerSL ℝ ξ).integral_comp_comm
      (translatedWeightedSpatialKernel_integrable d r.property x),
      translatedWeightedSpatialKernel_integral_eq_zero d r.property x, map_zero]
  have hb (y : Torus d) : |g y| ≤ k y * ‖ξ‖ := by
    calc
      _ ≤ ‖ξ‖ * ‖G y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ξ‖ * k y := mul_le_mul_of_nonneg_left
        (translatedWeightedSpatialKernel_norm_le d r.property x y) (norm_nonneg ξ)
      _ = k y * ‖ξ‖ := mul_comm _ _
  have hscalar := KernelCovariance.integrated_covariance_nonneg
    (μ := torusVolume d) (fun y => k y) (fun y => g y) f (norm_nonneg ξ)
    (translatedSpatialKernel_nonneg d r.property x) hb
    (translatedSpatialKernel_integrable d r.property x) hg
    (continuousTest_mul_density_integrable hf k)
    (continuousTest_mul_density_integrable hf2 k)
    (continuousTest_mul_density_integrable hf g)
    (translatedSpatialKernel_integral d r.property x) hz h
  have hself : dotProduct (⇑ξ) (⇑ξ) = ‖ξ‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using real_inner_self_eq_norm_sq ξ
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
    smoothedVelocityMoment_quadratic, spatialVelocityCorrection_quadratic,
    quadratic_outer, hself]
  have hm := spatialKernelVelocity_inner_integral u r x ξ
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hm
  rw [hm]
  change 0 ≤
    (∫ y : Torus d, translatedSpatialKernel d (r : ℝ) x y *
      inner ℝ ξ (u y) ^ 2 ∂torusVolume d) -
      2 * h * (∫ y : Torus d,
        inner ℝ ξ (translatedWeightedSpatialKernel d (r : ℝ) x y) *
          inner ℝ ξ (u y) ∂torusVolume d) + h ^ 2 * ‖ξ‖ ^ 2 -
      (∫ y : Torus d, translatedSpatialKernel d (r : ℝ) x y *
        inner ℝ ξ (u y) ∂torusVolume d) ^ 2 at hscalar
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, pow_two] at hscalar ⊢
  nlinarith

/-- The actual spatially regularized velocity tensor and weighted-vector
correction satisfy the source covariance inequality for every real h. -/
theorem velocity_covariance_posSemidef (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (x : Torus d) (h : ℝ) :
    Matrix.PosSemidef (smoothedMatrix (velocityMoment u) r x -
      h • spatialVelocityCorrection u r x + h ^ 2 • 1 -
      Matrix.vecMulVec (spatialKernelVelocity u r x) (spatialKernelVelocity u r x)) := by
  have hM := (smoothedMatrix_posSemidef (velocityMoment u)
    (velocityMoment_isPosSemidefMeasure u) r x).isHermitian
  have hC : Matrix.IsHermitian (spatialVelocityCorrection u r x) := by
    apply Matrix.IsHermitian.ext
    intro i j
    simpa only [star_trivial, Matrix.transpose_apply] using
      congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j)
        (spatialVelocityCorrection_symmetric u r x)
  have hO : Matrix.IsHermitian
      (Matrix.vecMulVec (spatialKernelVelocity u r x) (spatialKernelVelocity u r x)) := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial, Matrix.vecMulVec_apply]
    ring
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (((hM.sub (hC.smul (IsSelfAdjoint.all h))).add
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (h ^ 2)))).sub hO)
  intro ξ
  simpa only [star_trivial, WithLp.ofLp_toLp] using
    velocity_covariance_quadratic_nonneg u r x h (WithLp.toLp 2 ξ)

/-- Testing the actual possibly singular Reynolds defect against the
same nonnegative kernel supplies the full spatial corrected covariance. -/
theorem moment_covariance_posSemidef (u : VelocityL2 d) (V : MatrixSignedMeasure d)
    (hV : IsPosSemidefMeasure (V - velocityMoment u))
    (r : Ioi (0 : ℝ)) (x : Torus d) (h : ℝ) :
    Matrix.PosSemidef (smoothedMatrix V r x -
      h • spatialVelocityCorrection u r x + h ^ 2 • 1 -
      Matrix.vecMulVec (spatialKernelVelocity u r x) (spatialKernelVelocity u r x)) := by
  have hd := smoothedMatrix_posSemidef (V - velocityMoment u) hV r x
  have heq : smoothedMatrix (V - velocityMoment u) r x =
      smoothedMatrix V r x - smoothedMatrix (velocityMoment u) r x := by
    ext i j
    exact VectorMeasure.integral_sub_vectorMeasure
      (continuousTest_signedMeasure_integrable (V i j) (translatedSpatialKernelMap d r x))
      (continuousTest_signedMeasure_integrable (velocityMoment u i j)
        (translatedSpatialKernelMap d r x))
  rw [heq] at hd
  have hsum := hd.add (velocity_covariance_posSemidef u r x h)
  convert hsum using 1 <;> abel

end AdmissibleEuler.SpatialCovariance

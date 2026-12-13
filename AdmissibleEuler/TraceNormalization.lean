module

public import AdmissibleEuler.MatrixDensityPositivity
public import AdmissibleEuler.MatrixPerturbation
public import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual isotropic trace normalization

For the continuous corrected moment A, the actual discrepancy is
δ = E - (1/2)∫ tr A. Adding (2δ/d)I gives exactly the desired trace.
The spatially constant addition has zero pairing against every divergence-free
test. If the preceding covariance estimate gives A+h²I-w⊗w ≥ 0, the exact
source inequality h² < 2δ/d makes the normalized Reynolds matrix positive
definite. These are construction bridges: the corrected moment equation and
the covariance estimate must still be established for the actual average.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.TraceNormalization

open MeasureTheory Set Filter
open scoped BigOperators

variable {d : ℕ}

/-- The literal source trace discrepancy of a spatial matrix field. -/
def traceDiscrepancy (E : ℝ) (A : Torus d → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  E - (1 / 2 : ℝ) * ∫ x : Torus d, Matrix.trace (A x) ∂torusVolume d

/-- The same matrix field with the source isotropic trace correction. -/
def normalizedMoment (E : ℝ) (A : Torus d → Matrix (Fin d) (Fin d) ℝ)
    (x : Torus d) : Matrix (Fin d) (Fin d) ℝ :=
  A x + (2 * traceDiscrepancy E A / (d : ℝ)) • 1

private theorem trace_continuous {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : Continuous A) :
    Continuous (fun x => Matrix.trace (A x)) := by
  change Continuous (fun x => ∑ i : Fin d, A x i i)
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i).comp ((continuous_apply i).comp hA)

/-- The discrepancy varies continuously for an actually jointly continuous
moment on a parameter space and the compact torus. -/
theorem traceDiscrepancy_continuous {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] (E : ℝ) (A : X → Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : Continuous (Function.uncurry A)) :
    Continuous (fun t => traceDiscrepancy E (A t)) := by
  let F (t : X) : C(Torus d, ℝ) :=
    ⟨fun x => Matrix.trace (A t x),
      trace_continuous (hA.comp (continuous_const.prodMk continuous_id))⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact trace_continuous hA
  have hi0 := (signedMeasurePairing (torusVolume d).toSignedMeasure).continuous.comp hF
  have heq : (fun t : X => signedMeasurePairing (torusVolume d).toSignedMeasure (F t)) =
      (fun t : X => ∫ x : Torus d, Matrix.trace (A t x) ∂torusVolume d) := by
    funext t
    exact signedMeasurePairing_toSignedMeasure (torusVolume d) (F t)
  have hi : Continuous (fun t : X => ∫ x : Torus d,
      Matrix.trace (A t x) ∂torusVolume d) := by
    simpa only [Function.comp_def, heq] using hi0
  exact continuous_const.sub (continuous_const.mul hi)

/-- The actual normalized field retains joint continuity. -/
theorem normalizedMoment_continuous {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] (E : ℝ) (A : X → Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : Continuous (Function.uncurry A)) :
    Continuous (fun p : X × Torus d => normalizedMoment E (A p.1) p.2) := by
  have hδ : Continuous (fun p : X × Torus d => traceDiscrepancy E (A p.1)) :=
    (traceDiscrepancy_continuous E A hA).comp continuous_fst
  exact hA.add (((continuous_const.mul hδ).div_const (d : ℝ)).smul continuous_const)

/-- Symmetry of the actual moment is retained by the isotropic addition. -/
theorem normalizedMoment_symmetric (E : ℝ)
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ x, (A x).transpose = A x) (x : Torus d) :
    (normalizedMoment E A x).transpose = normalizedMoment E A x := by
  simp only [normalizedMoment, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, hA x]

/-- The literal correction has exactly the required trace at every point. -/
theorem trace_normalizedMoment (hd : 0 < d) (E : ℝ)
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (x : Torus d) :
    Matrix.trace (normalizedMoment E A x) =
      Matrix.trace (A x) + 2 * traceDiscrepancy E A := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [normalizedMoment, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hd0]

/-- The same normalized field has exactly source energy E, with genuine
integrability of its uncorrected continuous trace. -/
theorem half_trace_integral_normalizedMoment (hd : 0 < d) (E : ℝ)
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A) :
    (1 / 2 : ℝ) * (∫ x : Torus d, Matrix.trace (normalizedMoment E A x)
      ∂torusVolume d) = E := by
  have hi : Integrable (fun x => Matrix.trace (A x)) (torusVolume d) :=
    continuous_torus_integrable _ (trace_continuous hA)
  have heq : (∫ x : Torus d, Matrix.trace (normalizedMoment E A x) ∂torusVolume d) =
      (∫ x : Torus d, Matrix.trace (A x) ∂torusVolume d) +
        2 * traceDiscrepancy E A := by
    simp_rw [trace_normalizedMoment hd]
    rw [integral_add hi (integrable_const _)]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul]
  rw [heq]
  unfold traceDiscrepancy
  ring

/-- The actual isotropic signed density pairs with any matrix test by
exactly the integral of its diagonal contraction. -/
theorem isotropicDensity_pairing (c : ℝ) (F : MatrixTestField d) :
    matrixMeasurePairing
        (SmoothLinearWeakEquation.matrixDensity (fun _ : Torus d =>
          c • (1 : Matrix (Fin d) (Fin d) ℝ))) F =
      c * ∫ x : Torus d, ∑ i : Fin d, F i i x ∂torusVolume d := by
  rw [SmoothLinearWeakEquation.matrixDensity_pairing _ continuous_const,
    ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp [Matrix.one_apply, mul_comm, Finset.mul_sum]

/-- The actual isotropic correction has zero weak contraction against
every test with vanishing spatial divergence. -/
theorem isotropicDensity_spatialDerivative_pairing_zero (c : ℝ)
    (φ : Torus d → SpatialVector d)
    (hφ : Continuous (spatialDerivative φ))
    (hdiv : ∀ x, spatialDivergence φ x = 0) :
    matrixMeasurePairing
        (SmoothLinearWeakEquation.matrixDensity (fun _ : Torus d =>
          c • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (operatorTestField (spatialDerivative φ) hφ) = 0 := by
  rw [isotropicDensity_pairing]
  simp only [operatorTestField_apply]
  change c * (∫ x : Torus d, spatialDivergence φ x ∂torusVolume d) = 0
  simp only [hdiv, integral_zero, mul_zero]

/-- The source covariance estimate and its exact scalar gap imply strict
positivity for the same normalized Reynolds matrix. -/
theorem normalizedMoment_reynolds_posDef (E : ℝ)
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (w : Torus d → SpatialVector d)
    (h : ℝ) (x : Torus d)
    (hcov : Matrix.PosSemidef
      (A x + h ^ 2 • 1 - Matrix.vecMulVec (w x) (w x)))
    (hgap : h ^ 2 < 2 * traceDiscrepancy E A / (d : ℝ)) :
    Matrix.PosDef (normalizedMoment E A x - Matrix.vecMulVec (w x) (w x)) := by
  have hid : Matrix.PosDef
      ((2 * traceDiscrepancy E A / (d : ℝ) - h ^ 2) •
        (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    Matrix.PosDef.one.smul (sub_pos.mpr hgap)
  have hpos := Matrix.PosDef.posSemidef_add hcov hid
  have heq : A x + h ^ 2 • 1 - Matrix.vecMulVec (w x) (w x) +
      (2 * traceDiscrepancy E A / (d : ℝ) - h ^ 2) • 1 =
      normalizedMoment E A x - Matrix.vecMulVec (w x) (w x) := by
    ext i j
    change A x i j + h ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j -
        w x i * w x j + (2 * traceDiscrepancy E A / (d : ℝ) - h ^ 2) *
          (1 : Matrix (Fin d) (Fin d) ℝ) i j =
      A x i j + (2 * traceDiscrepancy E A / (d : ℝ)) *
          (1 : Matrix (Fin d) (Fin d) ℝ) i j - w x i * w x j
    ring
  rwa [heq] at hpos

/-- An explicit source-compatible small scale makes the scalar correction
strictly dominate h² whenever δ is bounded below by the source slack−hE. -/
theorem scalar_gap_of_small_scale (hd : 0 < d) {E slack h δ : ℝ}
    (hE : 0 ≤ E) (hslack : 0 < slack) (hh : 0 < h)
    (hsmall : h < min 1 (slack / (2 * E + (d : ℝ))))
    (hδ : slack - h * E ≤ δ) :
    h ^ 2 < 2 * δ / (d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < 2 * E + (d : ℝ) := by linarith
  have h₁ : h < 1 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have h₂ : h * (2 * E + (d : ℝ)) < slack :=
    (lt_div_iff₀ hden).mp (lt_of_lt_of_le hsmall (min_le_right _ _))
  have hsq : h ^ 2 < h := by nlinarith
  apply (lt_div_iff₀ hdR).mpr
  nlinarith [mul_lt_mul_of_pos_right hsq hdR, mul_nonneg hh.le hE]

end AdmissibleEuler.TraceNormalization

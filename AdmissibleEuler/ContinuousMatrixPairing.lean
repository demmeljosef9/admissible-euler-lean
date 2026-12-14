module

public import AdmissibleEuler.SmoothLinearWeakEquation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The actual density pairing on continuous matrix fields

A fixed continuous matrix test defines a continuous linear functional on
the Banach space of continuous torus matrix fields. The functional is
built entry by entry from the actual finite torus measure and agrees with
the existing signed-density pairing. Consequently it commutes with any
genuinely integrable continuous-matrix-field-valued average.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.Elementwise

variable {d : ℕ}

-- Use the same inherited elementwise matrix structure as the actual
-- continuous-field Bochner averages. This instance is local to this file.
local instance densityPairingMatrixSeminormedAddCommGroup (d : ℕ) :
    SeminormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ)).toSeminormedAddCommGroup

-- Select the existing product structures explicitly at the matrix and
-- continuous-map boundaries of the density-pairing functional.
local instance densityPairingMatrixContinuousENorm (d : ℕ) :
    ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (ContinuousENorm (Fin d → Fin d → ℝ))

local instance densityPairingMatrixPseudoMetrizableSpace (d : ℕ) :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

local instance densityPairingMapNormedAddCommGroup (d : ℕ) :
    NormedAddCommGroup C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (NormedAddCommGroup C(Torus d, Fin d → Fin d → ℝ))

local instance densityPairingMapContinuousENorm (d : ℕ) :
    ContinuousENorm C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (ContinuousENorm C(Torus d, Fin d → Fin d → ℝ))

local instance densityPairingMapNormedSpace (d : ℕ) :
    NormedSpace ℝ C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (NormedSpace ℝ C(Torus d, Fin d → Fin d → ℝ))

private def matrixPairingEntry (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ))

/-- The literal spatial density pairing as a continuous linear functional.
Only scalar continuous-test pairings of the actual torus measure enter. -/
def matrixDensityPairingCLM (F : MatrixTestField d) :
    C(Torus d, Matrix (Fin d) (Fin d) ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    (signedMeasurePairing (torusVolume d).toSignedMeasure).comp
      ((ContinuousLinearMap.mul ℝ (C(Torus d, ℝ)) (F i j)).comp
        (((ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj i :
            Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ))).compLeftContinuous ℝ (Torus d)))

/-- The constructed functional is the existing signed matrix-density
pairing, with actual component integrability established by continuity. -/
theorem matrixDensityPairingCLM_apply (F : MatrixTestField d)
    (A : C(Torus d, Matrix (Fin d) (Fin d) ℝ)) :
    matrixDensityPairingCLM F A =
      matrixMeasurePairing (SmoothLinearWeakEquation.matrixDensity A) F := by
  have hi (i j : Fin d) : Integrable (fun x : Torus d => A x i j) (torusVolume d) :=
    continuous_torus_integrable _ ((matrixPairingEntry i j).continuous.comp A.continuous)
  simp only [matrixDensityPairingCLM, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply']
  change (∑ i : Fin d, ∑ j : Fin d,
    signedMeasurePairing (torusVolume d).toSignedMeasure
      ((F i j) * (matrixPairingEntry i j).compLeftContinuous ℝ (Torus d) A)) =
    ∑ i : Fin d, ∑ j : Fin d,
      signedMeasurePairing ((torusVolume d).withDensityᵥ (fun x => A x i j)) (F i j)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [signedMeasurePairing_toSignedMeasure, signedMeasurePairing_withDensity (hi i j)]
  rfl

/-- Genuine Bochner integrability suffices to move the actual density
pairing through the continuous-matrix-field average. -/
theorem matrixDensity_pairing_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (A : X → C(Torus d, Matrix (Fin d) (Fin d) ℝ))
    (hA : Integrable A μ) (F : MatrixTestField d) :
    Integrable (fun s => matrixMeasurePairing
      (SmoothLinearWeakEquation.matrixDensity (A s)) F) μ ∧
    matrixMeasurePairing (SmoothLinearWeakEquation.matrixDensity
      (∫ s, A s ∂μ : C(Torus d, Matrix (Fin d) (Fin d) ℝ))) F =
      ∫ s, matrixMeasurePairing (SmoothLinearWeakEquation.matrixDensity (A s)) F ∂μ := by
  have heq : (fun s => matrixDensityPairingCLM F (A s)) =
      (fun s => matrixMeasurePairing (SmoothLinearWeakEquation.matrixDensity (A s)) F) := by
    funext s
    exact matrixDensityPairingCLM_apply F (A s)
  refine ⟨?_, ?_⟩
  · rw [← heq]
    exact (matrixDensityPairingCLM F).integrable_comp hA
  · rw [← matrixDensityPairingCLM_apply]
    exact ((matrixDensityPairingCLM F).integral_comp_comm hA).symm.trans
      (congrArg (fun f => ∫ s, f s ∂μ) heq)

end AdmissibleEuler

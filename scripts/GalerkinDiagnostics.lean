module

public import AdmissibleEuler.GalerkinSpaces
public import AdmissibleEuler.SpatialAdvection
public import AdmissibleEuler.EnergyConservingODE
public import AdmissibleEuler.SolenoidalTopology
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
Mac-runner-only instance diagnostic. This file does not import the failing
GalerkinEvolution module and does not change any project instance.
Run only on the authorized Mac runner after its dependencies are built.
-/

@[expose] public section

namespace GalerkinInstanceDiagnostic

open AdmissibleEuler

abbrev G (d N : ℕ) := ↥(galerkinSubspace d N)

local instance gContinuousAdd (d N : ℕ) : ContinuousAdd (G d N) :=
  ((inferInstance : IsTopologicalAddGroup (G d N)).toContinuousAdd :)

variable (d N : ℕ)

-- Canonical source structures.
#synth AddCommGroup (G d N)
#synth Module ℝ (G d N)
#synth TopologicalSpace (G d N)
#synth NormedAddCommGroup (G d N)
#synth NormedSpace ℝ (G d N)
#synth ContinuousAdd (G d N)
#synth IsTopologicalAddGroup (G d N)
#synth ContinuousConstSMul ℝ (G d N)
#synth ContinuousSMul ℝ (G d N)
#synth SMulCommClass ℝ ℝ (G d N)
#synth FiniteDimensional ℝ (G d N)

-- The first operator layer, before asking for a nested bilinear map.
#synth AddCommGroup (G d N →L[ℝ] G d N)
#synth TopologicalSpace (G d N →L[ℝ] G d N)
#synth Module ℝ (G d N →L[ℝ] G d N)
#synth NormedAddCommGroup (G d N →L[ℝ] G d N)
#synth NormedSpace ℝ (G d N →L[ℝ] G d N)

-- Check inference from an actual bilinear argument, without an expected
-- nested CLM type or a locally replaced normed structure.
noncomputable def convertedBilinear
    (B : G d N →ₗ[ℝ] G d N →ₗ[ℝ] G d N) :=
  (LinearMap.toContinuousBilinearMap (𝕜 := ℝ)
    (E := G d N) (F := G d N) (G := G d N) B :)

end GalerkinInstanceDiagnostic

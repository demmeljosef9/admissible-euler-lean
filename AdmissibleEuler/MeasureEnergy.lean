module

public import AdmissibleEuler.EnergyBound
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Linarith

/-!
# Energy from a positive measure-valued Reynolds defect

Definition 2(ii)-(iii) and the first inequality in Lemma 2 of the paper use
finite matrix-valued measures, including moments with singular parts. Here
each entry is an actual finite signed measure on the actual product torus.
Positivity means that its mass on every measurable set is a positive
semidefinite matrix.

The velocity moment is the genuine signed measure with density `u_i * u_j`.
Coordinate square integrability and product integrability are proved before
using the density-evaluation formula; the totalized density constructor is
not used to replace a missing integrability argument. Its trace is the
integral of the squared Euclidean norm.

The final theorem combines the spatial estimate with weak continuity to
obtain the bound at every nonnegative time. This energy implication needs
neither the PDE nor weak measurability of the moment family. The actual
subsolution predicate and the solenoidal-space bridge remain separate work.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped BigOperators

/-- A finite matrix of genuine finite signed measures on the product torus. -/
abbrev MatrixSignedMeasure (d : ℕ) :=
  Matrix (Fin d) (Fin d) (SignedMeasure (Torus d))

/-- Positive semidefiniteness as a measure: every measurable-set mass matrix
is positive semidefinite. No absolute continuity is imposed. -/
def IsPosSemidefMeasure {d : ℕ} (M : MatrixSignedMeasure d) : Prop :=
  ∀ s : Set (Torus d), MeasurableSet s →
    (fun i j => M i j s : Matrix (Fin d) (Fin d) ℝ).PosSemidef

/-- Every coordinate of an actual Euclidean-valued `L²` velocity is in `L²`. -/
theorem velocity_component_memLp {d : ℕ} (u : VelocityL2 d) (i : Fin d) :
    MemLp (fun x : Torus d => u x i) 2 (torusVolume d) := by
  simpa [EuclideanSpace.inner_single_left] using
    (MemLp.const_inner (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)) (Lp.memLp u))

/-- All entries of the velocity tensor are integrable, by the `L² × L²` bound. -/
theorem velocity_component_mul_integrable {d : ℕ} (u : VelocityL2 d) (i j : Fin d) :
    Integrable (fun x : Torus d => u x i * u x j) (torusVolume d) := by
  exact (velocity_component_memLp u i).integrable_mul (velocity_component_memLp u j)

/-- The matrix-valued signed measure `u ⊗ u dx`, with its actual density. -/
def velocityMoment {d : ℕ} (u : VelocityL2 d) : MatrixSignedMeasure d :=
  fun i j => (torusVolume d).withDensityᵥ (fun x : Torus d => u x i * u x j)

/-- The velocity moment acts on every measurable set by the source integral. -/
theorem velocityMoment_apply {d : ℕ} (u : VelocityL2 d) (i j : Fin d)
    {s : Set (Torus d)} (hs : MeasurableSet s) :
    velocityMoment u i j s = ∫ x in s, u x i * u x j ∂torusVolume d := by
  exact withDensityᵥ_apply (velocity_component_mul_integrable u i j) hs

/-- Replacing the canonical `L²` representative by any a.e.-equal field gives
the same tensor measure. -/
theorem velocityMoment_eq_withDensity_of_aeEq {d : ℕ} (u : VelocityL2 d)
    (f : Torus d → SpatialVector d)
    (hf : f =ᵐ[torusVolume d] (u : Torus d → SpatialVector d)) :
    velocityMoment u =
      fun i j => (torusVolume d).withDensityᵥ (fun x => f x i * f x j) := by
  funext i j
  apply WithDensityᵥEq.congr_ae
  filter_upwards [hf] with x hx
  rw [hx]

/-- The trace mass of `u ⊗ u dx` on a measurable set is the integral of the
squared Euclidean norm, as used in equation `energy-ae`. -/
theorem velocityMoment_trace_apply {d : ℕ} (u : VelocityL2 d)
    {s : Set (Torus d)} (hs : MeasurableSet s) :
    (∑ i : Fin d, velocityMoment u i i s) =
      ∫ x in s, ‖u x‖ ^ 2 ∂torusVolume d := by
  calc
    (∑ i : Fin d, velocityMoment u i i s) =
        ∑ i : Fin d, ∫ x in s, u x i * u x i ∂torusVolume d := by
      apply Finset.sum_congr rfl
      intro i _
      exact velocityMoment_apply u i i hs
    _ = ∫ x in s, ∑ i : Fin d, u x i * u x i ∂torusVolume d := by
      symm
      exact integral_finsetSum Finset.univ
        (fun i _ => (velocity_component_mul_integrable u i i).integrableOn)
    _ = ∫ x in s, ‖u x‖ ^ 2 ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [EuclideanSpace.real_norm_sq_eq, pow_two]

/-- The spatial energy estimate from the genuine positive measure defect and
the literal finite-sum trace bound in Definition 2(iii). -/
theorem kineticEnergy_le_of_posSemidef_defect {d : ℕ}
    (u : VelocityL2 d) (V : MatrixSignedMeasure d) {E : ℝ}
    (hdefect : IsPosSemidefMeasure (V - velocityMoment u))
    (htrace : (1 / 2 : ℝ) * (∑ i : Fin d, V i i Set.univ) ≤ E) :
    kineticEnergy u ≤ E := by
  have hnonneg := (hdefect Set.univ MeasurableSet.univ).trace_nonneg
  change 0 ≤ ∑ i : Fin d,
    (V i i Set.univ - velocityMoment u i i Set.univ) at hnonneg
  rw [Finset.sum_sub_distrib, velocityMoment_trace_apply u MeasurableSet.univ,
    integral_univ] at hnonneg
  have henergy := kineticEnergy_eq_integral u
  linarith

/-- The measure hypotheses of Definition 2(ii)-(iii), together with actual
weak `L²` continuity, imply the kinetic-energy bound at every `t ≥ 0`.
No PDE or weak-measurability hypothesis on `V` is needed for this implication. -/
theorem kineticEnergy_le_all_times_of_measure_defect {d : ℕ}
    {u : ℝ → VelocityL2 d} {V : ℝ → MatrixSignedMeasure d} {E : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t)) (Set.Ici 0))
    (hdefect : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      IsPosSemidefMeasure (V t - velocityMoment (u t)))
    (htrace : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      (1 / 2 : ℝ) * (∑ i : Fin d, V t i i Set.univ) ≤ E) :
    ∀ t : ℝ, 0 ≤ t → kineticEnergy (u t) ≤ E := by
  apply kineticEnergy_le_of_ae_le_of_weak_continuousOn hu
  filter_upwards [hdefect, htrace] with t hd ht
  exact kineticEnergy_le_of_posSemidef_defect (u t) (V t) hd ht

end AdmissibleEuler

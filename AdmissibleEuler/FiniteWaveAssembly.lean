module

public import AdmissibleEuler.PeriodizedWaveEnergy
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-!
# Finite assembly of the actual localized torus waves

The finite family uses the already constructed cutoff waves and one common
frequency. Smoothness, compact support, symmetry and the integrated trace
constraint are retained by the actual sums. If the cutoff supports are
disjoint and contained in the source unit chart, at most one actual velocity
is nonzero at each torus point. Consequently the squared Euclidean norm and
the genuine exponentially weighted energy are exactly additive.

This is the assembly algebra in source Lemma 4. The cutoffs, spectral data
and cells are still supplied to these statements; their joint selection and
the final source gain/positivity conclusions are separate construction steps.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.FiniteWaveAssembly

open MeasureTheory Filter Set Function
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

variable {d : ℕ} {ι : Type*} [Fintype ι]

-- Select the existing seminormed structure through the normed matrix
-- structure, consistently with the actual single-wave definitions.
local instance matrixSeminormedAddCommGroup (d : ℕ) :
    SeminormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ)).toSeminormedAddCommGroup

/-- The actual finite sum, with one frequency shared by every cutoff. -/
def velocity (χ : ι → LocalizedStress.SpaceTime d → ℝ) (ρ : ι → ℝ) (N : ℝ)
    (n k w : ι → SpatialVector d) (t : ℝ) (y : Torus d) : SpatialVector d :=
  ∑ i, PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i) t y

/-- The corresponding sum of the actual symmetric stresses. -/
def stress (χ : ι → LocalizedStress.SpaceTime d → ℝ) (ρ : ι → ℝ) (N : ℝ)
    (n k w : ι → SpatialVector d) (t : ℝ) (y : Torus d) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) t y

private theorem smooth_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → ℝ → Torus d → F) (hf : ∀ i, IsSmoothSpaceTime (f i)) :
    IsSmoothSpaceTime (fun t y => ∑ i, f i t y) := by
  exact ContDiff.sum (fun i _ => hf i)

private theorem compact_sum {X F : Type*} [TopologicalSpace X] [AddCommMonoid F]
    (f : ι → X → F) (hf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i, f i x) := by
  have heq : (∑ i, f i) = (fun x => ∑ i, f i x) := by
    funext x
    simp only [Finset.sum_apply]
  rw [← heq]
  exact HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => hf i)

private def transposeHom : Matrix (Fin d) (Fin d) ℝ →+ Matrix (Fin d) (Fin d) ℝ where
  toFun := Matrix.transpose
  map_zero' := rfl
  map_add' _ _ := rfl

private def traceHom : Matrix (Fin d) (Fin d) ℝ →+ ℝ where
  toFun := Matrix.trace
  map_zero' := by simp
  map_add' A B := by
    change (∑ j : Fin d, (A j j + B j j)) = _
    exact Finset.sum_add_distrib

/-- Smoothness is proved for the actual finite velocity sum. -/
theorem velocity_isSmoothSpaceTime
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) :
    IsSmoothSpaceTime (velocity χ ρ N n k w) :=
  smooth_sum _ (fun i => PeriodizedWave.velocity_isSmoothSpaceTime
    (hχ i) (hs i) (ρ i) N (n i) (k i) (w i))

/-- The stress sum has the same joint smoothness. -/
theorem stress_isSmoothSpaceTime
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) :
    IsSmoothSpaceTime (stress χ ρ N n k w) :=
  smooth_sum _ (fun i => PeriodizedWave.stress_isSmoothSpaceTime
    (hχ i) (hs i) (ρ i) N (n i) (k i) (w i))

/-- Finiteness of the actual family retains compact space-time support. -/
theorem velocity_hasCompactSupport
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hs : ∀ i, HasCompactSupport (χ i))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) :
    HasCompactSupport (fun p : ℝ × Torus d => velocity χ ρ N n k w p.1 p.2) :=
  compact_sum _ (fun i => PeriodizedWave.velocity_hasCompactSupport_torus
    (hs i) (ρ i) N (n i) (k i) (w i))

/-- The actual stress sum is compactly supported as well. -/
theorem stress_hasCompactSupport
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hs : ∀ i, HasCompactSupport (χ i))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) :
    HasCompactSupport (fun p : ℝ × Torus d => stress χ ρ N n k w p.1 p.2) :=
  compact_sum _ (fun i => PeriodizedWave.stress_hasCompactSupport_torus
    (hs i) (ρ i) N (n i) (k i) (w i))

/-- Symmetry belongs to the same actual finite stress sum. -/
theorem stress_symmetric
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hs : ∀ i, HasCompactSupport (χ i))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) (t : ℝ) (y : Torus d) :
    (stress χ ρ N n k w t y).transpose = stress χ ρ N n k w t y := by
  classical
  change transposeHom (∑ i, PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) t y) =
    ∑ i, PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) t y
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact PeriodizedWave.stress_symmetric (hs i) (ρ i) N (n i) (k i) (w i) t y

/-- The integrated trace is zero after summing, with actual integrability
of every scalar trace proved before exchanging the finite sum and integral. -/
theorem stress_integral_trace_eq_zero
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) (t : ℝ) :
    (∫ y : Torus d, Matrix.trace (stress χ ρ N n k w t y) ∂torusVolume d) = 0 := by
  classical
  have hi (i : ι) : Integrable
      (fun y : Torus d => Matrix.trace
        (PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) t y))
      (torusVolume d) := by
    have hJoint : Continuous (fun p : ℝ × Torus d =>
        PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) p.1 p.2) :=
      (PeriodizedWave.stress_isSmoothSpaceTime (hχ i) (hs i)
        (ρ i) N (n i) (k i) (w i)).continuous
    have hSlice : Continuous (fun y : Torus d => (t, y)) :=
      continuous_const.prodMk continuous_id
    have hc : Continuous (PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) t) := by
      simpa only [Function.comp_def] using hJoint.comp hSlice
    apply continuous_torus_integrable
    exact continuous_finset_sum Finset.univ (fun j _ =>
      (continuous_apply j).comp ((continuous_apply j).comp hc))
  have heq (y : Torus d) : Matrix.trace (stress χ ρ N n k w t y) =
      ∑ i, Matrix.trace (PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) t y) := by
    change traceHom (∑ i, PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) t y) =
      ∑ i, traceHom (PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) t y)
    exact map_sum traceHom _ Finset.univ
  simp_rw [heq]
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  have hzero (i : ι) :
      (∫ y : Torus d, Matrix.trace
        (PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) t y) ∂torusVolume d) = 0 :=
    PeriodizedWave.stress_integral_trace_eq_zero (hχ i) (hs i)
      (ρ i) N (n i) (k i) (w i) t
  simp only [hzero, Finset.sum_const_zero]

private theorem velocity_ne_zero_mem_cutoff
    {χ : LocalizedStress.SpaceTime d → ℝ}
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ N : ℝ) (n k w : SpatialVector d) (t : ℝ) (y : Torus d)
    (hne : PeriodizedWave.velocity χ ρ N n k w t y ≠ 0) :
    (t, torusRepresentative y) ∈ tsupport χ := by
  have heq : PeriodizedWave.velocity χ ρ N n k w t y =
      PeriodizedWave.euclideanVelocity χ ρ N n k w (t, torusRepresentative y) := by
    simpa only [torusProjection_representative] using
      PeriodizedWaveEstimates.velocity_projection_eq hchart ρ N n k w t
        (torusRepresentative y) (PeriodizedWaveEstimates.representative_mem_spatialChart y)
  rw [heq] at hne
  exact PeriodizedWaveEstimates.euclideanVelocity_tsupport_subset_cutoff χ ρ N n k w
    (subset_tsupport _ hne)

/-- Disjoint cutoff supports imply actual pointwise nonoverlap on the torus.
The canonical representative is used only in the proof of this exact fact. -/
theorem velocity_pairwise_nonoverlap
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hchart : ∀ i, tsupport (χ i) ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (hdisjoint : Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d)
    (t : ℝ) (y : Torus d) (i j : ι) (hij : i ≠ j)
    (hi : PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i) t y ≠ 0) :
    PeriodizedWave.velocity (χ j) (ρ j) N (n j) (k j) (w j) t y = 0 := by
  by_contra hj
  exact Set.disjoint_left.mp (hdisjoint hij)
    (velocity_ne_zero_mem_cutoff (hchart i) (ρ i) N (n i) (k i) (w i) t y hi)
    (velocity_ne_zero_mem_cutoff (hchart j) (ρ j) N (n j) (k j) (w j) t y hj)

/-- The squared Euclidean norm of the actual sum is exactly additive.
No orthogonality or norm of coordinate functions is assumed. -/
theorem velocity_norm_sq_eq_sum
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hchart : ∀ i, tsupport (χ i) ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (hdisjoint : Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) (t : ℝ) (y : Torus d) :
    ‖velocity χ ρ N n k w t y‖ ^ 2 =
      ∑ i, ‖PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i) t y‖ ^ 2 := by
  classical
  by_cases hex : ∃ i, PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i) t y ≠ 0
  · obtain ⟨i, hi⟩ := hex
    have hz (j : ι) (hji : j ≠ i) :
        PeriodizedWave.velocity (χ j) (ρ j) N (n j) (k j) (w j) t y = 0 :=
      velocity_pairwise_nonoverlap hchart hdisjoint ρ N n k w t y i j hji.symm hi
    have hv : velocity χ ρ N n k w t y =
        PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i) t y := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        exact hz j hji
      · simp
    rw [hv]
    symm
    apply Finset.sum_eq_single i
    · intro j _ hji
      simp only [hz j hji, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    · simp
  · have hz : ∀ i, PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i) t y = 0 := by
      intro i
      by_contra hi
      exact hex ⟨i, hi⟩
    simp only [velocity, hz, Finset.sum_const_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0)]

/-- The actual sum has a genuinely integrable weighted energy, independently
of the disjointness needed for its additive formula. -/
theorem velocity_weighted_integrable
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) :
    Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) *
      ‖velocity χ ρ N n k w p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d)) := by
  have hc := (velocity_isSmoothSpaceTime hχ hs ρ N n k w).continuous
  have hsc := velocity_hasCompactSupport hs ρ N n k w
  have hcN : Continuous (fun p : ℝ × Torus d =>
      ‖velocity χ ρ N n k w p.1 p.2‖ ^ 2) := hc.norm.pow 2
  have hsN : HasCompactSupport (fun p : ℝ × Torus d =>
      ‖velocity χ ρ N n k w p.1 p.2‖ ^ 2) :=
    hsc.comp_left (g := fun z : SpatialVector d => ‖z‖ ^ 2) (by simp)
  have hw : Continuous (fun p : ℝ × Torus d => Real.exp (-p.1)) := by fun_prop
  exact (hw.mul hcN).integrable_of_hasCompactSupport
    (hsN.mul_left (f := fun p : ℝ × Torus d => Real.exp (-p.1)))

/-- The paper's weighted energy is exactly the sum of the actual single-wave
energies. Every integral and finite-sum interchange is genuinely integrable. -/
theorem weightedEnergy_velocity_eq_sum
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (hchart : ∀ i, tsupport (χ i) ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (hdisjoint : Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) :
    PeriodizedWaveEnergy.weightedEnergy (velocity χ ρ N n k w) =
      ∑ i, PeriodizedWaveEnergy.weightedEnergy
        (PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i)) := by
  classical
  unfold PeriodizedWaveEnergy.weightedEnergy
  simp_rw [velocity_norm_sq_eq_sum hchart hdisjoint, Finset.mul_sum]
  exact integral_finsetSum Finset.univ (fun i _ =>
    PeriodizedWaveEnergy.velocity_weighted_integrable (hχ i) (hs i)
      (ρ i) N (n i) (k i) (w i))

end AdmissibleEuler.FiniteWaveAssembly

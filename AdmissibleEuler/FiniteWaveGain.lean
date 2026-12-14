module

public import AdmissibleEuler.FiniteWaveAssembly
public import AdmissibleEuler.PeriodizedWaveCrossTerm
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common frequency for finite-wave energy and cross-term bounds

The actual finite sum has an exactly additive weighted energy for disjoint
cutoff supports, while its cross pairing is linear without disjointness.
The single-wave limits therefore hold for the same common frequency across
the finite family. Positive total amplitude-weighted cutoff mass gives the
quarter-mass energy bound and the source one-eighth relative cross bound
simultaneously for all sufficiently large frequencies.

The source selection of cells and eigenpairs must still supply the lower
bound for this actual mass in terms of the background trace deficit. No
such bound is included as an unproved assertion here.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.FiniteWaveGain

open MeasureTheory Filter Set Function
open scoped BigOperators ContDiff Topology

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The actual weighted cutoff mass carried by the fixed amplitudes. -/
def cutoffMass (χ : ι → LocalizedStress.SpaceTime d → ℝ) (ρ : ι → ℝ) : ℝ :=
  ∑ i, (ρ i) ^ 2 * (∫ p : LocalizedStress.SpaceTime d, Real.exp (-p.1) * ‖χ i p‖ ^ 2)

/-- The finite cross pairing is exactly linear in the actual velocities.
Only the source closed-cylinder continuity of the background is used. -/
theorem weightedCrossPairing_velocity_eq_sum
    (a c : ℝ) (hac : a ≤ c) (b : ℝ × Torus d → SpatialVector d)
    (hb : ContinuousOn b (Icc a c ×ˢ (univ : Set (Torus d))))
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (hI : ∀ i p, p ∈ tsupport (χ i) → p.1 ∈ Icc a c)
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) :
    PeriodizedWaveCrossTerm.weightedCrossPairing b (FiniteWaveAssembly.velocity χ ρ N n k w) =
      ∑ i, PeriodizedWaveCrossTerm.weightedCrossPairing b
        (PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i)) := by
  classical
  unfold PeriodizedWaveCrossTerm.weightedCrossPairing FiniteWaveAssembly.velocity
  simp_rw [inner_sum, Finset.mul_sum]
  exact integral_finsetSum Finset.univ (fun i _ =>
    PeriodizedWaveCrossTerm.velocity_weightedCross_integrable_of_continuousOn
      a c hac b hb (hχ i) (hs i) (hI i) (ρ i) N (n i) (k i) (w i))

/-- The actual cross pairing of the finite sum tends to zero at one shared
frequency. No disjointness or global background extension is assumed here. -/
theorem tendsto_weightedCrossPairing_velocity
    (a c : ℝ) (hac : a ≤ c) (b : ℝ × Torus d → SpatialVector d)
    (hb : ContinuousOn b (Icc a c ×ˢ (univ : Set (Torus d))))
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (hI : ∀ i p, p ∈ tsupport (χ i) → p.1 ∈ Icc a c)
    (hchart : ∀ i, tsupport (χ i) ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ι → ℝ) (n k w : ι → SpatialVector d)
    (hn : ∀ i, ‖n i‖ = 1) (hk : ∀ i, ‖k i‖ = 1)
    (hnk : ∀ i, inner ℝ (n i) (k i) = 0) :
    Tendsto (fun N : ℝ => PeriodizedWaveCrossTerm.weightedCrossPairing b
      (FiniteWaveAssembly.velocity χ ρ N n k w)) atTop (𝓝 0) := by
  have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
    PeriodizedWaveCrossTerm.tendsto_weightedCrossPairing_velocity_of_continuousOn
      a c hac b hb (hχ i) (hs i) (hI i) (hchart i)
      (ρ i) (n i) (k i) (w i) (hn i) (hk i) (hnk i))
  simp only [Finset.sum_const_zero] at hsum
  exact hsum.congr' (Eventually.of_forall fun N =>
    (weightedCrossPairing_velocity_eq_sum a c hac b hb hχ hs hI ρ N n k w).symm)

/-- The actual energy of the disjoint finite family has the same half-mass
limit as its constituent waves, at the same shared frequency. -/
theorem tendsto_weightedEnergy_velocity
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (hchart : ∀ i, tsupport (χ i) ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (hdisjoint : Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))))
    (ρ : ι → ℝ) (n k w : ι → SpatialVector d)
    (hn : ∀ i, ‖n i‖ = 1) (hk : ∀ i, ‖k i‖ = 1)
    (hnk : ∀ i, inner ℝ (n i) (k i) = 0) :
    Tendsto (fun N : ℝ => PeriodizedWaveEnergy.weightedEnergy
      (FiniteWaveAssembly.velocity χ ρ N n k w)) atTop
      (𝓝 ((1 / 2 : ℝ) * cutoffMass χ ρ)) := by
  have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
    PeriodizedWaveEnergy.tendsto_weightedEnergy_velocity (hχ i) (hs i) (hchart i)
      (ρ i) (n i) (k i) (w i) (hn i) (hk i) (hnk i))
  rw [← Finset.mul_sum] at hsum
  exact hsum.congr' (Eventually.of_forall fun N =>
    (FiniteWaveAssembly.weightedEnergy_velocity_eq_sum hχ hs hchart hdisjoint ρ N n k w).symm)

/-- One sufficiently large frequency gives the quarter-mass energy lower
bound for the actual finite sum. Zero total mass is included. -/
theorem eventually_weightedEnergy_velocity_ge_quarter
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (hchart : ∀ i, tsupport (χ i) ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (hdisjoint : Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))))
    (ρ : ι → ℝ) (n k w : ι → SpatialVector d)
    (hn : ∀ i, ‖n i‖ = 1) (hk : ∀ i, ‖k i‖ = 1)
    (hnk : ∀ i, inner ℝ (n i) (k i) = 0) :
    ∀ᶠ N : ℝ in atTop, (1 / 4 : ℝ) * cutoffMass χ ρ ≤
      PeriodizedWaveEnergy.weightedEnergy (FiniteWaveAssembly.velocity χ ρ N n k w) := by
  have hM : 0 ≤ cutoffMass χ ρ := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (sq_nonneg _) (integral_nonneg
      (fun p => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  by_cases hz : cutoffMass χ ρ = 0
  · filter_upwards with N
    rw [hz, mul_zero]
    exact integral_nonneg (fun p => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  · have hpos : 0 < cutoffMass χ ρ := lt_of_le_of_ne hM (Ne.symm hz)
    have hlim := tendsto_weightedEnergy_velocity hχ hs hchart hdisjoint ρ n k w hn hk hnk
    exact (((tendsto_order.mp hlim).1 ((1 / 4 : ℝ) * cutoffMass χ ρ)
      (by linarith)).mono fun _ h => h.le)

/-- The source one-eighth relative cross bound and actual energy gain hold
simultaneously for the same finite sum and all sufficiently large common
frequencies, whenever its fixed total cutoff mass is positive. -/
theorem eventually_energy_gain_and_cross_bound
    (a c : ℝ) (hac : a ≤ c) (b : ℝ × Torus d → SpatialVector d)
    (hb : ContinuousOn b (Icc a c ×ˢ (univ : Set (Torus d))))
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (hI : ∀ i p, p ∈ tsupport (χ i) → p.1 ∈ Icc a c)
    (hchart : ∀ i, tsupport (χ i) ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (hdisjoint : Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))))
    (ρ : ι → ℝ) (n k w : ι → SpatialVector d)
    (hn : ∀ i, ‖n i‖ = 1) (hk : ∀ i, ‖k i‖ = 1)
    (hnk : ∀ i, inner ℝ (n i) (k i) = 0) (hM : 0 < cutoffMass χ ρ) :
    ∀ᶠ N : ℝ in atTop,
      (1 / 4 : ℝ) * cutoffMass χ ρ ≤
        PeriodizedWaveEnergy.weightedEnergy (FiniteWaveAssembly.velocity χ ρ N n k w) ∧
      |PeriodizedWaveCrossTerm.weightedCrossPairing b
          (FiniteWaveAssembly.velocity χ ρ N n k w)| ≤
        (1 / 8 : ℝ) * PeriodizedWaveEnergy.weightedEnergy
          (FiniteWaveAssembly.velocity χ ρ N n k w) := by
  have hlim := tendsto_weightedCrossPairing_velocity
    a c hac b hb hχ hs hI hchart ρ n k w hn hk hnk
  have habs : Tendsto (fun N : ℝ =>
      |PeriodizedWaveCrossTerm.weightedCrossPairing b
        (FiniteWaveAssembly.velocity χ ρ N n k w)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hlim.abs
  have hcross := (tendsto_order.mp habs).2 (cutoffMass χ ρ / 32) (by linarith)
  filter_upwards [eventually_weightedEnergy_velocity_ge_quarter
    hχ hs hchart hdisjoint ρ n k w hn hk hnk, hcross] with N hgain hsmall
  exact ⟨hgain, by linarith⟩

end AdmissibleEuler.FiniteWaveGain

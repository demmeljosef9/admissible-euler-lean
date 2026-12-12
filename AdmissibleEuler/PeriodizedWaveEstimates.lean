module

public import AdmissibleEuler.PeriodizedWave
public import AdmissibleEuler.ChartVolume
public import AdmissibleEuler.WaveBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative bounds for the actual periodized velocity

The source cutoff is fixed before the frequency, and its actual topological
support is contained in the unit chart. This is the compact-inside-chart
localization used for the paper's source cuboids. The condition ensures that
the actual velocity and its differentiated cutoff terms have no overlapping
spatial translates.

The leading torus wave is expressed as the actual periodization of the
scalar cutoff wave times the constant amplitude vector. The Euclidean
remainder theorem therefore gives a uniform bound for the actual torus
velocity. The subsequent pointwise squared-norm error estimate is derived
from this bound and has an explicit constant independent of frequency.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.PeriodizedWaveEstimates

open Filter Function Set MeasureTheory
open scoped BigOperators ContDiff Topology

variable {d : ℕ}

/-- The canonical representative belongs to the unit fundamental chart. -/
theorem representative_mem_spatialChart (y : Torus d) :
    torusRepresentative y ∈ SpaceTimePeriodization.spatialChart (0 : SpatialVector d) := by
  intro i
  change 0 ≤ (AddCircle.equivIco (1 : ℝ) 0 (y i)).val ∧
    (AddCircle.equivIco (1 : ℝ) 0 (y i)).val < 0 + 1
  exact Set.mem_Ico.mp (AddCircle.equivIco (1 : ℝ) 0 (y i)).property

/-- The actual Euclidean velocity has support inside the cutoff support. -/
theorem euclideanVelocity_tsupport_subset_cutoff
    (χ : LocalizedStress.SpaceTime d → ℝ) (ρ N : ℝ) (n k w : SpatialVector d) :
    tsupport (PeriodizedWave.euclideanVelocity χ ρ N n k w) ⊆ tsupport χ := by
  have hsource : tsupport (WaveProfile.scalarSource χ N k w) ⊆ tsupport χ :=
    tsupport_mul_subset_left
  exact (tsupport_fderiv_apply_subset ℝ ((0 : ℝ), k)).trans
    ((PeriodizedWave.potential_tsupport_subset ρ N n k
      (WaveProfile.scalarSource χ N k w)).trans hsource)

/-- On the fixed chart, the actual torus velocity equals its actual
Euclidean construction, with every other translate proved to vanish. -/
theorem velocity_projection_eq
    {χ : LocalizedStress.SpaceTime d → ℝ}
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ N : ℝ) (n k w : SpatialVector d) (t : ℝ) (x : SpatialVector d)
    (hx : x ∈ SpaceTimePeriodization.spatialChart (0 : SpatialVector d)) :
    PeriodizedWave.velocity χ ρ N n k w t (torusProjection d x) =
      PeriodizedWave.euclideanVelocity χ ρ N n k w (t, x) :=
  SpaceTimePeriodization.periodize_projection_eq_of_support_in_chart
    ((subset_tsupport _).trans
      ((euclideanVelocity_tsupport_subset_cutoff χ ρ N n k w).trans hchart)) hx t

/-- The leading torus wave is defined using the actual descended scalar
source, so no coordinate representative occurs in its statement. -/
def leadingVelocity (χ : LocalizedStress.SpaceTime d → ℝ) (ρ N : ℝ)
    (n k w : SpatialVector d) (t : ℝ) (y : Torus d) : SpatialVector d :=
  (ρ * SpaceTimePeriodization.periodize (WaveProfile.scalarSource χ N k w) t y) • n

/-- Inside the fixed source chart, the leading torus wave is exactly the
paper's displayed leading Euclidean wave. -/
theorem leadingVelocity_projection_eq
    {χ : LocalizedStress.SpaceTime d → ℝ}
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ N : ℝ) (n k w : SpatialVector d) (t : ℝ) (x : SpatialVector d)
    (hx : x ∈ SpaceTimePeriodization.spatialChart (0 : SpatialVector d)) :
    leadingVelocity χ ρ N n k w t (torusProjection d x) =
      (ρ * χ (t, x) * Real.cos (WaveProfile.phase N k w (t, x))) • n := by
  have hsource : tsupport (WaveProfile.scalarSource χ N k w) ⊆ tsupport χ :=
    tsupport_mul_subset_left
  unfold leadingVelocity
  rw [SpaceTimePeriodization.periodize_projection_eq_of_support_in_chart
    ((subset_tsupport _).trans (hsource.trans hchart)) hx t]
  simp only [WaveProfile.scalarSource, mul_assoc]

/-- The actual torus velocity differs from its leading wave by at most
the already constructed cutoff derivative constant divided by frequency. -/
theorem velocity_remainder_norm_le
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (N : ℝ) (hN : 1 ≤ N) (t : ℝ) (y : Torus d) :
    ‖PeriodizedWave.velocity χ ρ N n k w t y - leadingVelocity χ ρ N n k w t y‖ ≤
      WaveBounds.velocityConstant χ ρ n k / N := by
  have hvel : PeriodizedWave.velocity χ ρ N n k w t y =
      PeriodizedWave.euclideanVelocity χ ρ N n k w (t, torusRepresentative y) := by
    simpa only [torusProjection_representative] using
      velocity_projection_eq hchart ρ N n k w t (torusRepresentative y)
        (representative_mem_spatialChart y)
  have hlead : leadingVelocity χ ρ N n k w t y =
      (ρ * χ (t, torusRepresentative y) *
        Real.cos (WaveProfile.phase N k w (t, torusRepresentative y))) • n := by
    simpa only [torusProjection_representative] using
      leadingVelocity_projection_eq hchart ρ N n k w t (torusRepresentative y)
        (representative_mem_spatialChart y)
  rw [hvel, hlead]
  exact WaveBounds.velocity_remainder_norm_le hχ hs ρ n k w hn hk hnk N hN
    (t, torusRepresentative y)

/-- The norm of the actual leading torus wave is bounded independently
of frequency by the fixed cutoff's genuine uniform norm. -/
theorem leadingVelocity_norm_le
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ N : ℝ) (n k w : SpatialVector d) (hn : ‖n‖ = 1) (t : ℝ) (y : Torus d) :
    ‖leadingVelocity χ ρ N n k w t y‖ ≤ ‖ρ‖ * WaveBounds.uniformNorm χ := by
  have hlead : leadingVelocity χ ρ N n k w t y =
      (ρ * χ (t, torusRepresentative y) *
        Real.cos (WaveProfile.phase N k w (t, torusRepresentative y))) • n := by
    simpa only [torusProjection_representative] using
      leadingVelocity_projection_eq hchart ρ N n k w t (torusRepresentative y)
        (representative_mem_spatialChart y)
  have hcos : ‖Real.cos (WaveProfile.phase N k w (t, torusRepresentative y))‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using
      Real.abs_cos_le_one (WaveProfile.phase N k w (t, torusRepresentative y))
  have hU := WaveBounds.norm_le_uniformNorm hχ.continuous hs (t, torusRepresentative y)
  have hU0 := WaveBounds.uniformNorm_nonneg hχ.continuous hs
  rw [hlead, norm_smul, norm_mul, norm_mul, hn, mul_one]
  calc
    _ ≤ (‖ρ‖ * WaveBounds.uniformNorm χ) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hU (norm_nonneg ρ)) hcos
        (norm_nonneg _) (mul_nonneg (norm_nonneg ρ) hU0)
    _ = _ := mul_one _

private theorem velocityConstant_nonneg
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0) :
    0 ≤ WaveBounds.velocityConstant χ ρ n k := by
  have h := WaveBounds.velocity_remainder_norm_le hχ hs ρ n k w hn hk hnk
    1 le_rfl (0 : LocalizedStress.SpaceTime d)
  have hnonneg := (norm_nonneg _).trans h
  simpa only [div_one] using hnonneg

private theorem norm_sq_error_bound
    {E : Type*} [NormedAddCommGroup E] (u v : E) {B C N : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hv : ‖v‖ ≤ B) (hr : ‖u - v‖ ≤ C / N) :
    |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ C * (2 * B + C) / N := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hdiv0 : 0 ≤ C / N := div_nonneg hC hNpos.le
  have hdivC : C / N ≤ C := by
    simpa only [div_one] using div_le_div_of_nonneg_left hC zero_lt_one hN
  have hu : ‖u‖ ≤ B + C / N := by
    calc
      ‖u‖ = ‖(u - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ C / N + B := add_le_add hr hv
      _ = _ := add_comm _ _
  have hnormdiff : |‖u‖ - ‖v‖| ≤ C / N := (abs_norm_sub_norm_le u v).trans hr
  have hsum : 0 ≤ ‖u‖ + ‖v‖ := add_nonneg (norm_nonneg u) (norm_nonneg v)
  calc
    |‖u‖ ^ 2 - ‖v‖ ^ 2| = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := by
      rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring,
        abs_mul, abs_of_nonneg hsum]
    _ ≤ (C / N) * (2 * B + C) :=
      mul_le_mul hnormdiff (by linarith) hsum hdiv0
    _ = _ := by ring

/-- A fixed constant controlling the actual pointwise squared-norm error.
It has no frequency, time, or spatial-point argument. -/
def energyErrorConstant (χ : LocalizedStress.SpaceTime d → ℝ) (ρ : ℝ)
    (n k : SpatialVector d) : ℝ :=
  WaveBounds.velocityConstant χ ρ n k *
    (2 * (‖ρ‖ * WaveBounds.uniformNorm χ) + WaveBounds.velocityConstant χ ρ n k)

/-- The actual velocity and leading wave have squared norms differing by
an explicitly bounded `1/N` remainder, uniformly on the actual torus. -/
theorem velocity_energy_error_le
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (N : ℝ) (hN : 1 ≤ N) (t : ℝ) (y : Torus d) :
    |‖PeriodizedWave.velocity χ ρ N n k w t y‖ ^ 2 -
      ‖leadingVelocity χ ρ N n k w t y‖ ^ 2| ≤ energyErrorConstant χ ρ n k / N := by
  exact norm_sq_error_bound _ _
    (mul_nonneg (norm_nonneg ρ) (WaveBounds.uniformNorm_nonneg hχ.continuous hs))
    (velocityConstant_nonneg hχ hs ρ n k w hn hk hnk) hN
    (leadingVelocity_norm_le hχ hs hchart ρ N n k w hn t y)
    (velocity_remainder_norm_le hχ hs hchart ρ n k w hn hk hnk N hN t y)

end AdmissibleEuler.PeriodizedWaveEstimates

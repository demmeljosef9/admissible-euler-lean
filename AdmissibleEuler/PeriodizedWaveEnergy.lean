module

public import AdmissibleEuler.PeriodizedWaveEstimates
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted energy of the actual localized torus wave

The actual velocity and its leading wave vanish outside one compact set:
the quotient image of the fixed cutoff's topological support. The pointwise
error from PeriodizedWaveEstimates is therefore integrable with the actual
weight exp(-t), and its integral is bounded by an explicit constant divided
by frequency. No integrated error or oscillatory limit is assumed.

The resulting energy limit is half the amplitude squared times the fixed
weighted cutoff mass. The eventual quarter-scale lower bound includes the
zero-mass and zero-amplitude cases. This is the one-cutoff energy step in
Lemma 4; selection of finitely many cuboids and the final Reynolds-trace
constant are separate obligations.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.PeriodizedWaveEnergy

open Filter Function Set MeasureTheory
open scoped BigOperators ContDiff Topology

variable {d : ℕ}

/-- One compact set supports every frequency of the constructed wave. -/
def cutoffImage (χ : LocalizedStress.SpaceTime d → ℝ) : Set (ℝ × Torus d) :=
  (fun p : LocalizedStress.SpaceTime d ↦ (p.1, torusProjection d p.2)) '' tsupport χ

/-- The finite weighted size of the fixed support set. -/
def cutoffWeight (χ : LocalizedStress.SpaceTime d → ℝ) : ℝ :=
  ∫ p in cutoffImage χ, Real.exp (-p.1)
    ∂((volume : Measure ℝ).prod (torusVolume d))

/-- The squared weighted norm, without a kinetic-energy factor of one half. -/
def weightedEnergy (v : ℝ → Torus d → SpatialVector d) : ℝ :=
  ∫ p : ℝ × Torus d, Real.exp (-p.1) * ‖v p.1 p.2‖ ^ 2
    ∂((volume : Measure ℝ).prod (torusVolume d))

/-- The fixed quotient support is compact by continuity of the actual projection. -/
theorem cutoffImage_isCompact {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) : IsCompact (cutoffImage χ) :=
  hs.isCompact.image (spaceTimeProjection_isOpenQuotientMap d).continuous

/-- The time weight is genuinely integrable over this compact set, even
when the cutoff's time support contains negative times. -/
theorem cutoffWeight_integrable {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) :
    IntegrableOn (fun p : ℝ × Torus d ↦ Real.exp (-p.1)) (cutoffImage χ)
      ((volume : Measure ℝ).prod (torusVolume d)) := by
  have hw : Continuous (fun p : ℝ × Torus d ↦ Real.exp (-p.1)) := by fun_prop
  exact hw.continuousOn.integrableOn_compact (cutoffImage_isCompact hs)

private theorem scalarSource_hasCompactSupport {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) (N : ℝ) (k w : SpatialVector d) :
    HasCompactSupport (WaveProfile.scalarSource χ N k w) := by
  change HasCompactSupport (fun p ↦ χ p * Real.cos (WaveProfile.phase N k w p))
  simpa only [Pi.mul_def] using
    (hs.mul_right (f' := fun p ↦ Real.cos (WaveProfile.phase N k w p)))

/-- The actual leading field is jointly continuous on time times the torus. -/
theorem leadingVelocity_continuous {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w : SpatialVector d) :
    Continuous (fun p : ℝ × Torus d ↦
      PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2) := by
  have hP := SpaceTimePeriodization.periodize_continuous
    (WaveProfile.scalarSource_contDiff hχ N k w)
    (scalarSource_hasCompactSupport hs N k w)
  change Continuous (fun p : ℝ × Torus d ↦
    (ρ * SpaceTimePeriodization.periodize (WaveProfile.scalarSource χ N k w) p.1 p.2) • n)
  exact (continuous_const.mul hP).smul continuous_const

/-- The leading field has genuine compact support, independently of any
chart restriction or unit-vector hypothesis. -/
theorem leadingVelocity_hasCompactSupport {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) (ρ N : ℝ) (n k w : SpatialVector d) :
    HasCompactSupport (fun p : ℝ × Torus d ↦
      PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2) := by
  have hP := SpaceTimePeriodization.periodize_hasCompactSupport
    (scalarSource_hasCompactSupport hs N k w)
  exact hP.comp_left (g := fun r : ℝ ↦ (ρ * r) • n) (by simp)

/-- The leading wave and the actual velocity share the same fixed quotient
support. This set does not depend on the frequency. -/
theorem leadingVelocity_tsupport_subset_cutoff {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) (ρ N : ℝ) (n k w : SpatialVector d) :
    tsupport (fun p : ℝ × Torus d ↦
      PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2) ⊆ cutoffImage χ := by
  apply (cutoffImage_isCompact hs).isClosed.closure_subset_iff.mpr
  intro p hp
  have hnonzero : SpaceTimePeriodization.periodize
      (WaveProfile.scalarSource χ N k w) p.1 p.2 ≠ 0 := by
    intro hz
    apply hp
    simp only [PeriodizedWaveEstimates.leadingVelocity, hz, mul_zero, zero_smul]
  have hsource : tsupport (WaveProfile.scalarSource χ N k w) ⊆ tsupport χ :=
    tsupport_mul_subset_left
  exact (Set.image_mono hsource)
    (SpaceTimePeriodization.periodize_tsupport_subset
      (scalarSource_hasCompactSupport hs N k w) (subset_tsupport _ hnonzero))

private theorem velocity_zero_off_cutoffImage {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) (ρ N : ℝ) (n k w : SpatialVector d)
    (p : ℝ × Torus d) (hp : p ∉ cutoffImage χ) :
    PeriodizedWave.velocity χ ρ N n k w p.1 p.2 = 0 := by
  by_contra hz
  exact hp (PeriodizedWave.velocity_tsupport_subset_cutoff hs ρ N n k w
    (subset_tsupport _ hz))

private theorem leadingVelocity_zero_off_cutoffImage {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) (ρ N : ℝ) (n k w : SpatialVector d)
    (p : ℝ × Torus d) (hp : p ∉ cutoffImage χ) :
    PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2 = 0 := by
  by_contra hz
  exact hp (leadingVelocity_tsupport_subset_cutoff hs ρ N n k w (subset_tsupport _ hz))

private theorem weighted_norm_sq_integrable
    {f : ℝ × Torus d → SpatialVector d} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun p : ℝ × Torus d ↦ Real.exp (-p.1) * ‖f p‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d)) := by
  have hnorm : Continuous (fun p ↦ ‖f p‖ ^ 2) := by
    simpa only [Pi.pow_def] using hf.norm.pow 2
  have hsNorm : HasCompactSupport (fun p ↦ ‖f p‖ ^ 2) :=
    hs.comp_left (g := fun z : SpatialVector d ↦ ‖z‖ ^ 2) (by simp)
  have hw : Continuous (fun p : ℝ × Torus d ↦ Real.exp (-p.1)) := by fun_prop
  have hc : Continuous (fun p : ℝ × Torus d ↦ Real.exp (-p.1) * ‖f p‖ ^ 2) := by
    simpa only [Pi.mul_def] using hw.mul hnorm
  have hsupport : HasCompactSupport (fun p : ℝ × Torus d ↦ Real.exp (-p.1) * ‖f p‖ ^ 2) := by
    simpa only [Pi.mul_def] using
      (hsNorm.mul_left (f := fun p : ℝ × Torus d ↦ Real.exp (-p.1)))
  exact hc.integrable_of_hasCompactSupport hsupport

/-- Genuine integrability of the actual velocity energy. -/
theorem velocity_weighted_integrable {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w : SpatialVector d) :
    Integrable (fun p : ℝ × Torus d ↦ Real.exp (-p.1) *
      ‖PeriodizedWave.velocity χ ρ N n k w p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d)) :=
  weighted_norm_sq_integrable
    (PeriodizedWave.velocity_isSmoothSpaceTime hχ hs ρ N n k w).continuous
    (PeriodizedWave.velocity_hasCompactSupport_torus hs ρ N n k w)

/-- Genuine integrability of the actual leading-wave energy. -/
theorem leadingVelocity_weighted_integrable {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w : SpatialVector d) :
    Integrable (fun p : ℝ × Torus d ↦ Real.exp (-p.1) *
      ‖PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d)) :=
  weighted_norm_sq_integrable (leadingVelocity_continuous hχ hs ρ N n k w)
    (leadingVelocity_hasCompactSupport hs ρ N n k w)

private theorem weighted_abs_sub (a b t : ℝ) :
    Real.exp (-t) * |a - b| = ‖Real.exp (-t) * a - Real.exp (-t) * b‖ := by
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- The weighted absolute squared-norm error is an actual L¹ function. -/
theorem weighted_error_integrable {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w : SpatialVector d) :
    Integrable (fun p : ℝ × Torus d ↦ Real.exp (-p.1) *
      |‖PeriodizedWave.velocity χ ρ N n k w p.1 p.2‖ ^ 2 -
        ‖PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2‖ ^ 2|)
      ((volume : Measure ℝ).prod (torusVolume d)) := by
  have h := ((velocity_weighted_integrable hχ hs ρ N n k w).sub
    (leadingVelocity_weighted_integrable hχ hs ρ N n k w)).norm
  simpa only [Pi.sub_apply, ← weighted_abs_sub] using h

/-- Integrating the actual pointwise error over its fixed compact support
gives an explicit frequency-independent constant divided by frequency. -/
theorem integral_weighted_error_le {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (N : ℝ) (hN : 1 ≤ N) :
    (∫ p : ℝ × Torus d, Real.exp (-p.1) *
      |‖PeriodizedWave.velocity χ ρ N n k w p.1 p.2‖ ^ 2 -
        ‖PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2‖ ^ 2|
      ∂((volume : Measure ℝ).prod (torusVolume d))) ≤
        (PeriodizedWaveEstimates.energyErrorConstant χ ρ n k * cutoffWeight χ) / N := by
  let e : ℝ × Torus d → ℝ := fun p ↦ Real.exp (-p.1) *
    |‖PeriodizedWave.velocity χ ρ N n k w p.1 p.2‖ ^ 2 -
      ‖PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2‖ ^ 2|
  have he : Integrable e ((volume : Measure ℝ).prod (torusVolume d)) :=
    weighted_error_integrable hχ hs ρ N n k w
  have hz (p : ℝ × Torus d) (hp : p ∉ cutoffImage χ) : e p = 0 := by
    dsimp only [e]
    rw [velocity_zero_off_cutoffImage hs ρ N n k w p hp,
      leadingVelocity_zero_off_cutoffImage hs ρ N n k w p hp]
    simp
  calc
    _ = ∫ p in cutoffImage χ, e p
        ∂((volume : Measure ℝ).prod (torusVolume d)) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ p in cutoffImage χ,
        Real.exp (-p.1) * (PeriodizedWaveEstimates.energyErrorConstant χ ρ n k / N)
        ∂((volume : Measure ℝ).prod (torusVolume d)) := by
      apply integral_mono_ae he.integrableOn ((cutoffWeight_integrable hs).mul_const _)
      exact Filter.Eventually.of_forall (fun p ↦
        mul_le_mul_of_nonneg_left
          (PeriodizedWaveEstimates.velocity_energy_error_le hχ hs hchart ρ n k w
            hn hk hnk N hN p.1 p.2) (Real.exp_pos _).le)
    _ = _ := by
      rw [integral_mul_const]
      change cutoffWeight χ * (PeriodizedWaveEstimates.energyErrorConstant χ ρ n k / N) = _
      ring

/-- The difference of the two actual weighted energies satisfies the same
explicit bound. Both integrals are genuinely integrable before subtraction. -/
theorem weightedEnergy_error_le {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (N : ℝ) (hN : 1 ≤ N) :
    |weightedEnergy (PeriodizedWave.velocity χ ρ N n k w) -
      weightedEnergy (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w)| ≤
        (PeriodizedWaveEstimates.energyErrorConstant χ ρ n k * cutoffWeight χ) / N := by
  have hzi := velocity_weighted_integrable hχ hs ρ N n k w
  have hLi := leadingVelocity_weighted_integrable hχ hs ρ N n k w
  calc
    _ = ‖∫ p : ℝ × Torus d,
        Real.exp (-p.1) * ‖PeriodizedWave.velocity χ ρ N n k w p.1 p.2‖ ^ 2 -
          Real.exp (-p.1) * ‖PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2‖ ^ 2
        ∂((volume : Measure ℝ).prod (torusVolume d))‖ := by
      simp only [weightedEnergy, integral_sub hzi hLi, Real.norm_eq_abs]
    _ ≤ ∫ p : ℝ × Torus d,
        ‖Real.exp (-p.1) * ‖PeriodizedWave.velocity χ ρ N n k w p.1 p.2‖ ^ 2 -
          Real.exp (-p.1) * ‖PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2‖ ^ 2‖
        ∂((volume : Measure ℝ).prod (torusVolume d)) :=
      norm_integral_le_integral_norm _
    _ = ∫ p : ℝ × Torus d, Real.exp (-p.1) *
        |‖PeriodizedWave.velocity χ ρ N n k w p.1 p.2‖ ^ 2 -
          ‖PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2‖ ^ 2|
        ∂((volume : Measure ℝ).prod (torusVolume d)) := by
      apply integral_congr_ae
      filter_upwards with p
      exact (weighted_abs_sub _ _ _).symm
    _ ≤ _ := integral_weighted_error_le hχ hs hchart ρ n k w hn hk hnk N hN

/-- Fubini identifies the product-measure energy with the paper's order of
time and space integration, after genuine integrability is provided. -/
theorem weightedEnergy_eq_iterated {v : ℝ → Torus d → SpatialVector d}
    (hv : Integrable (fun p : ℝ × Torus d ↦ Real.exp (-p.1) * ‖v p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d))) :
    weightedEnergy v =
      ∫ t : ℝ, ∫ y : Torus d, Real.exp (-t) * ‖v t y‖ ^ 2 ∂torusVolume d :=
  integral_prod _ hv

/-- Unit amplitude direction gives the exact leading-wave energy factor. -/
theorem weightedEnergy_leading_eq {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w : SpatialVector d) (hn : ‖n‖ = 1) :
    weightedEnergy (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w) =
      ρ ^ 2 * (∫ t : ℝ, ∫ y : Torus d, Real.exp (-t) *
        ‖SpaceTimePeriodization.periodize (WaveProfile.scalarSource χ N k w) t y‖ ^ 2
        ∂torusVolume d) := by
  have hi := ChartVolume.weighted_periodized_norm_sq_integrable
    (WaveProfile.scalarSource_contDiff hχ N k w)
    (scalarSource_hasCompactSupport hs N k w)
  calc
    _ = ∫ p : ℝ × Torus d, ρ ^ 2 * (Real.exp (-p.1) *
        ‖SpaceTimePeriodization.periodize (WaveProfile.scalarSource χ N k w) p.1 p.2‖ ^ 2)
        ∂((volume : Measure ℝ).prod (torusVolume d)) := by
      apply integral_congr_ae
      filter_upwards with p
      simp only [PeriodizedWaveEstimates.leadingVelocity, norm_smul, norm_mul,
        hn, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    _ = ρ ^ 2 * (∫ p : ℝ × Torus d, Real.exp (-p.1) *
        ‖SpaceTimePeriodization.periodize (WaveProfile.scalarSource χ N k w) p.1 p.2‖ ^ 2
        ∂((volume : Measure ℝ).prod (torusVolume d))) := integral_const_mul _ _
    _ = _ := by rw [integral_prod _ hi]

/-- The actual leading torus wave has the proved half-average energy. -/
theorem tendsto_weightedEnergy_leading {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d) (hn : ‖n‖ = 1) (hk : k ≠ 0) :
    Tendsto (fun N : ℝ ↦ weightedEnergy
      (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w)) atTop
      (𝓝 ((1 / 2 : ℝ) * (ρ ^ 2 * (∫ p : LocalizedStress.SpaceTime d,
        Real.exp (-p.1) * ‖χ p‖ ^ 2)))) := by
  have hlim := (ChartVolume.tendsto_integral_weighted_scalarWave_sq hχ hs
    ((subset_tsupport χ).trans hchart) k w hk).const_mul (ρ ^ 2)
  have htarget : ρ ^ 2 * ((1 / 2 : ℝ) *
      (∫ p : LocalizedStress.SpaceTime d, Real.exp (-p.1) * ‖χ p‖ ^ 2)) =
      (1 / 2 : ℝ) * (ρ ^ 2 *
        (∫ p : LocalizedStress.SpaceTime d, Real.exp (-p.1) * ‖χ p‖ ^ 2)) := by ring
  rw [htarget] at hlim
  exact (hlim.congr' (Filter.Eventually.of_forall fun N ↦
    (weightedEnergy_leading_eq hχ hs ρ N n k w hn).symm) :)

/-- The actual differentiated, divergence-free torus velocity has the
same half-average. Its energy error tends to zero by the proved 1/N bound. -/
theorem tendsto_weightedEnergy_velocity {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0) :
    Tendsto (fun N : ℝ ↦ weightedEnergy (PeriodizedWave.velocity χ ρ N n k w)) atTop
      (𝓝 ((1 / 2 : ℝ) * (ρ ^ 2 * (∫ p : LocalizedStress.SpaceTime d,
        Real.exp (-p.1) * ‖χ p‖ ^ 2)))) := by
  have hk0 : k ≠ 0 := by
    intro hz
    simpa [hz] using hk
  have herror : Tendsto (fun N : ℝ ↦
      weightedEnergy (PeriodizedWave.velocity χ ρ N n k w) -
        weightedEnergy (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hbound : ∀ᶠ N : ℝ in atTop,
        |weightedEnergy (PeriodizedWave.velocity χ ρ N n k w) -
          weightedEnergy (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w)| ≤
            (PeriodizedWaveEstimates.energyErrorConstant χ ρ n k * cutoffWeight χ) / N := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
      exact weightedEnergy_error_le hχ hs hchart ρ n k w hn hk hnk N hN
    have hdiv : Tendsto (fun N : ℝ ↦
        (PeriodizedWaveEstimates.energyErrorConstant χ ρ n k * cutoffWeight χ) / N)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbound hdiv
  have hlim := herror.add (tendsto_weightedEnergy_leading hχ hs hchart ρ n k w hn hk0)
  simpa only [sub_add_cancel, zero_add] using hlim

/-- The actual one-cutoff perturbation eventually carries at least one
quarter of amplitude squared times weighted cutoff mass. The statement
does not assume nonzero amplitude or positive mass. -/
theorem eventually_weightedEnergy_velocity_ge_quarter
    {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0) :
    ∀ᶠ N : ℝ in atTop,
      (1 / 4 : ℝ) * (ρ ^ 2 * (∫ p : LocalizedStress.SpaceTime d,
        Real.exp (-p.1) * ‖χ p‖ ^ 2)) ≤
        weightedEnergy (PeriodizedWave.velocity χ ρ N n k w) := by
  let M : ℝ := ρ ^ 2 * (∫ p : LocalizedStress.SpaceTime d,
    Real.exp (-p.1) * ‖χ p‖ ^ 2)
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg ρ)
    (integral_nonneg (fun p ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  by_cases hzero : M = 0
  · filter_upwards with N
    change (1 / 4 : ℝ) * M ≤ _
    rw [hzero, mul_zero]
    exact integral_nonneg (fun p ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  · have hpos : 0 < M := by
      rcases lt_or_eq_of_le hM with h | h
      · exact h
      · exact False.elim (hzero h.symm)
    have hlim := tendsto_weightedEnergy_velocity hχ hs hchart ρ n k w hn hk hnk
    have hgap : (1 / 4 : ℝ) * M < (1 / 2 : ℝ) * M := by linarith
    exact ((tendsto_order.mp hlim).1 ((1 / 4 : ℝ) * M) hgap).mono (fun _ h ↦ h.le)

/-- If the original cutoff is supported in a chosen time set, the actual
energy equals the paper's integral over that same time set. No restriction
of a nonintegrable function is used in this transfer. -/
theorem weightedEnergy_velocity_eq_integral_on_time
    {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) {I : Set ℝ}
    (hI : ∀ p ∈ tsupport χ, p.1 ∈ I) (ρ N : ℝ) (n k w : SpatialVector d) :
    weightedEnergy (PeriodizedWave.velocity χ ρ N n k w) =
      ∫ t in I, ∫ y : Torus d, Real.exp (-t) *
        ‖PeriodizedWave.velocity χ ρ N n k w t y‖ ^ 2 ∂torusVolume d := by
  rw [weightedEnergy_eq_iterated (velocity_weighted_integrable hχ hs ρ N n k w)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hz (y : Torus d) : PeriodizedWave.velocity χ ρ N n k w t y = 0 := by
    apply velocity_zero_off_cutoffImage hs ρ N n k w (t, y)
    rintro ⟨p, hp, heq⟩
    have htime : p.1 = t := congrArg Prod.fst heq
    exact ht (htime ▸ hI p hp)
  simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, integral_zero]

/-- The same proved one-cutoff gain is available in the paper's chosen
time interval, once the cutoff's actual time support lies there. -/
theorem eventually_velocity_energy_on_time_ge_quarter
    {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    {I : Set ℝ} (hI : ∀ p ∈ tsupport χ, p.1 ∈ I)
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0) :
    ∀ᶠ N : ℝ in atTop,
      (1 / 4 : ℝ) * (ρ ^ 2 * (∫ p : LocalizedStress.SpaceTime d,
        Real.exp (-p.1) * ‖χ p‖ ^ 2)) ≤
      ∫ t in I, ∫ y : Torus d, Real.exp (-t) *
        ‖PeriodizedWave.velocity χ ρ N n k w t y‖ ^ 2 ∂torusVolume d := by
  filter_upwards [eventually_weightedEnergy_velocity_ge_quarter hχ hs hchart
    ρ n k w hn hk hnk] with N hN
  rw [← weightedEnergy_velocity_eq_integral_on_time hχ hs hI ρ N n k w]
  exact hN

end AdmissibleEuler.PeriodizedWaveEnergy

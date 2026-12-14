module

public import AdmissibleEuler.PeriodizedWaveEnergy
public import AdmissibleEuler.OscillatoryAveraging
public import AdmissibleEuler.ChartVolume
import Mathlib.Tactic.Ring

/-!
# The cross pairing of the actual localized wave

The actual leading torus wave has an exact Euclidean chart integral. Its
pairing with a continuous background tends to zero by the already proved
Riemann--Lebesgue limit for a fixed, genuinely integrable compact weight.
The actual differentiated velocity has the same limit: its remainder is
bounded by the fixed velocity constant divided by frequency, and both
fields are supported in the same fixed compact quotient image.

For the source closed cylinder, a continuous time clamp extends a background
that is only continuous on that cylinder. The pairing integrands agree
everywhere because the actual wave vanishes outside its cutoff's time
support. Thus the source result requires neither a global continuity nor a
boundedness hypothesis. All cutoffs and constants precede the frequency.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.PeriodizedWaveCrossTerm

open Filter Function Set MeasureTheory PeriodizedWaveEnergy
open scoped ContDiff Topology

variable {d : ℕ}

/-- The source exponentially weighted background/velocity pairing. -/
def weightedCrossPairing (b : ℝ × Torus d → SpatialVector d)
    (v : ℝ → Torus d → SpatialVector d) : ℝ :=
  ∫ p : ℝ × Torus d, Real.exp (-p.1) * inner ℝ (b p) (v p.1 p.2)
    ∂((volume : Measure ℝ).prod (torusVolume d))

private theorem weighted_pairing_hasCompactSupport
    (b v : ℝ × Torus d → SpatialVector d) (hs : HasCompactSupport v) :
    HasCompactSupport (fun p : ℝ × Torus d =>
      Real.exp (-p.1) * inner ℝ (b p) (v p)) := by
  apply hs.mono
  intro p hp hz
  apply hp
  simp only [hz, inner_zero_right, mul_zero]

private theorem weighted_pairing_integrable
    (b v : ℝ × Torus d → SpatialVector d)
    (hb : Continuous b) (hv : Continuous v) (hs : HasCompactSupport v) :
    Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) * inner ℝ (b p) (v p))
      ((volume : Measure ℝ).prod (torusVolume d)) := by
  have hw : Continuous (fun p : ℝ × Torus d => Real.exp (-p.1)) := by fun_prop
  exact (hw.mul (hb.inner hv)).integrable_of_hasCompactSupport
    (weighted_pairing_hasCompactSupport b v hs)

/-- The actual weighted cross integrand is genuinely integrable. -/
theorem velocity_weightedCross_integrable
    (b : ℝ × Torus d → SpatialVector d) (hb : Continuous b)
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (ρ N : ℝ) (n k w : SpatialVector d) :
    Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) *
      inner ℝ (b p) (PeriodizedWave.velocity χ ρ N n k w p.1 p.2))
      ((volume : Measure ℝ).prod (torusVolume d)) :=
  weighted_pairing_integrable b _ hb
    (PeriodizedWave.velocity_isSmoothSpaceTime hχ hs ρ N n k w).continuous
    (PeriodizedWave.velocity_hasCompactSupport_torus hs ρ N n k w)

private theorem integral_chart_transfer
    (f : ℝ × Torus d → ℝ) (g : LocalizedStress.SpaceTime d → ℝ)
    (hf : Continuous f) (hsf : HasCompactSupport f)
    (hg : Continuous g) (hsg : HasCompactSupport g)
    (hchart : Function.support g ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (hproj : ∀ t x, x ∈ SpaceTimePeriodization.spatialChart (0 : SpatialVector d) →
      f (t, torusProjection d x) = g (t, x)) :
    (∫ p : ℝ × Torus d, f p ∂((volume : Measure ℝ).prod (torusVolume d))) =
      ∫ p : LocalizedStress.SpaceTime d, g p := by
  have hfi : Integrable f ((volume : Measure ℝ).prod (torusVolume d)) :=
    hf.integrable_of_hasCompactSupport hsf
  have hgi : Integrable g (volume : Measure (LocalizedStress.SpaceTime d)) :=
    hg.integrable_of_hasCompactSupport hsg
  have hslice (t : ℝ) :
      (∫ y : Torus d, f (t, y) ∂torusVolume d) = ∫ x : SpatialVector d, g (t, x) := by
    have hft : Continuous (fun y : Torus d => f (t, y)) :=
      hf.comp (continuous_const.prodMk continuous_id)
    have hfti : Integrable (fun y : Torus d => f (t, y)) (torusVolume d) := by
      simpa only [integrableOn_univ] using
        hft.continuousOn.integrableOn_compact (μ := torusVolume d) isCompact_univ
    have hgt : Continuous (fun x : SpatialVector d => g (t, x)) :=
      hg.comp (continuous_const.prodMk continuous_id)
    have hgti : Integrable (fun x : SpatialVector d => g (t, x)) :=
      hgt.integrable_of_hasCompactSupport (SpaceTimePeriodization.slice_hasCompactSupport hsg t)
    calc
      _ = ∫ x in fundamentalCube d, f (t, torusCoordinateProjection d x)
          ∂coordinateVolume d :=
        (integral_fundamentalCube_lift (fun y : Torus d => f (t, y)) hfti).symm
      _ = ∫ x in fundamentalCube d, g (t, WithLp.toLp 2 x) ∂coordinateVolume d := by
        apply setIntegral_congr_fun (fundamentalCube_measurableSet d)
        intro x hx
        have hxchart : WithLp.toLp 2 x ∈
            SpaceTimePeriodization.spatialChart (0 : SpatialVector d) := by
          intro i
          have hi := hx i (Set.mem_univ i)
          change 0 ≤ x i ∧ x i < 0 + 1
          simpa only [Set.mem_Ico, zero_add] using hi
        simpa only [torusCoordinateProjection_eq] using hproj t (WithLp.toLp 2 x) hxchart
      _ = ∫ x : Fin d → ℝ, g (t, WithLp.toLp 2 x) ∂coordinateVolume d := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        by_contra hn
        apply hx
        have hinside := hchart hn
        intro i _
        have hi := hinside i
        change 0 ≤ x i ∧ x i < 0 + 1 at hi
        simpa only [Set.mem_Ico, zero_add] using hi
      _ = _ := ChartVolume.integral_coordinateToSpatial (fun x => g (t, x)) hgti
  calc
    _ = ∫ t : ℝ, ∫ y : Torus d, f (t, y) ∂torusVolume d := integral_prod _ hfi
    _ = ∫ t : ℝ, ∫ x : SpatialVector d, g (t, x) := by
      apply integral_congr_ae
      filter_upwards with t
      exact hslice t
    _ = _ := (integral_prod _ hgi).symm

private theorem leading_weight_properties
    (b : ℝ × Torus d → SpatialVector d) (hb : Continuous b)
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : Continuous χ)
    (hs : HasCompactSupport χ) (ρ : ℝ) (n : SpatialVector d) :
    Continuous (fun p : LocalizedStress.SpaceTime d => Real.exp (-p.1) * ρ * χ p *
      inner ℝ (b (p.1, torusProjection d p.2)) n) ∧
    HasCompactSupport (fun p : LocalizedStress.SpaceTime d => Real.exp (-p.1) * ρ * χ p *
      inner ℝ (b (p.1, torusProjection d p.2)) n) := by
  have hw : Continuous (fun p : LocalizedStress.SpaceTime d => Real.exp (-p.1)) := by
    fun_prop
  have hb' : Continuous (fun p : LocalizedStress.SpaceTime d =>
      b (p.1, torusProjection d p.2)) :=
    hb.comp (spaceTimeProjection_isOpenQuotientMap d).continuous
  refine ⟨((hw.mul continuous_const).mul hχ).mul (hb'.inner continuous_const), ?_⟩
  apply hs.mono
  intro p hp hz
  apply hp
  simp only [hz, mul_zero, zero_mul]

/-- The leading torus pairing is exactly one Euclidean oscillatory integral
with the actual background lifted through the quotient map. -/
theorem weightedCrossPairing_leading_eq
    (b : ℝ × Torus d → SpatialVector d) (hb : Continuous b)
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ N : ℝ) (n k w : SpatialVector d) :
    weightedCrossPairing b (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w) =
      ∫ p : LocalizedStress.SpaceTime d,
        (Real.exp (-p.1) * ρ * χ p * inner ℝ (b (p.1, torusProjection d p.2)) n) *
          Real.cos (WaveProfile.phase N k w p) := by
  let F : ℝ × Torus d → ℝ := fun p => Real.exp (-p.1) *
    inner ℝ (b p) (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2)
  let a : LocalizedStress.SpaceTime d → ℝ := fun p =>
    Real.exp (-p.1) * ρ * χ p * inner ℝ (b (p.1, torusProjection d p.2)) n
  let G : LocalizedStress.SpaceTime d → ℝ := fun p => a p * Real.cos (WaveProfile.phase N k w p)
  obtain ⟨ha, hsa⟩ := leading_weight_properties b hb hχ.continuous hs ρ n
  have hw : Continuous (fun p : ℝ × Torus d => Real.exp (-p.1)) := by fun_prop
  have hF : Continuous F :=
    hw.mul (hb.inner (leadingVelocity_continuous hχ hs ρ N n k w))
  have hsF : HasCompactSupport F := weighted_pairing_hasCompactSupport b _
    (leadingVelocity_hasCompactSupport hs ρ N n k w)
  have hG : Continuous G :=
    ha.mul (Real.continuous_cos.comp (WaveProfile.phase_contDiff N k w).continuous)
  have hsG : HasCompactSupport G := by
    simpa only [G, a, Pi.mul_def] using
      hsa.mul_right (f' := fun p => Real.cos (WaveProfile.phase N k w p))
  apply integral_chart_transfer F G hF hsF hG hsG
  · intro p hp
    apply hchart
    apply subset_tsupport χ
    intro hz
    apply hp
    simp only [G, a, hz, mul_zero, zero_mul]
  · intro t x hx
    dsimp only [F, G, a]
    rw [PeriodizedWaveEstimates.leadingVelocity_projection_eq hchart ρ N n k w t x hx,
      inner_smul_right]
    ring

/-- With the cutoff and background fixed, the actual leading-wave cross
pairing tends to zero. No smoothness of the background is used. -/
theorem tendsto_weightedCrossPairing_leading
    (b : ℝ × Torus d → SpatialVector d) (hb : Continuous b)
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d) (hk : k ≠ 0) :
    Tendsto (fun N : ℝ => weightedCrossPairing b
      (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w)) atTop (𝓝 0) := by
  obtain ⟨ha, hsa⟩ := leading_weight_properties b hb hχ.continuous hs ρ n
  have hlim := OscillatoryAveraging.tendsto_integral_weight_mul_cos_volume _
    (ha.integrable_of_hasCompactSupport hsa) k w hk
  exact hlim.congr' (Eventually.of_forall fun N =>
    (weightedCrossPairing_leading_eq b hb hχ hs hchart ρ N n k w).symm)

private theorem wave_zero_off_cutoffImage
    {χ : LocalizedStress.SpaceTime d → ℝ} (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w : SpatialVector d)
    (p : ℝ × Torus d) (hp : p ∉ cutoffImage χ) :
    PeriodizedWave.velocity χ ρ N n k w p.1 p.2 = 0 ∧
      PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2 = 0 := by
  constructor
  · by_contra hn
    exact hp (PeriodizedWave.velocity_tsupport_subset_cutoff hs ρ N n k w
      (subset_tsupport _ hn))
  · by_contra hn
    exact hp (leadingVelocity_tsupport_subset_cutoff hs ρ N n k w (subset_tsupport _ hn))

/-- Integrating the actual velocity remainder over the fixed cutoff image
gives a fixed constant divided by frequency. Genuine integrability of both
cross integrands precedes subtraction. -/
theorem weightedCrossPairing_error_le
    (b : ℝ × Torus d → SpatialVector d) (hb : Continuous b)
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ p ∈ cutoffImage χ, ‖b p‖ ≤ B)
    (N : ℝ) (hN : 1 ≤ N) :
    |weightedCrossPairing b (PeriodizedWave.velocity χ ρ N n k w) -
      weightedCrossPairing b (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w)| ≤
        (B * WaveBounds.velocityConstant χ ρ n k * cutoffWeight χ) / N := by
  let e : ℝ × Torus d → ℝ := fun p => Real.exp (-p.1) * inner ℝ (b p)
    (PeriodizedWave.velocity χ ρ N n k w p.1 p.2 -
      PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2)
  have hvi := velocity_weightedCross_integrable b hb hχ hs ρ N n k w
  have hLi := weighted_pairing_integrable b
    (fun p => PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2) hb
    (leadingVelocity_continuous hχ hs ρ N n k w)
    (leadingVelocity_hasCompactSupport hs ρ N n k w)
  have he : Integrable e ((volume : Measure ℝ).prod (torusVolume d)) := by
    apply (hvi.sub hLi).congr
    filter_upwards with p
    simp only [e, Pi.sub_apply, inner_sub_right, mul_sub]
  have hz (p : ℝ × Torus d) (hp : p ∉ cutoffImage χ) : ‖e p‖ = 0 := by
    obtain ⟨hv, hL⟩ := wave_zero_off_cutoffImage hs ρ N n k w p hp
    simp only [e, hv, hL, sub_zero, inner_zero_right, mul_zero, norm_zero]
  have hbound (p : ℝ × Torus d) (hp : p ∈ cutoffImage χ) :
      ‖e p‖ ≤ Real.exp (-p.1) * (B * (WaveBounds.velocityConstant χ ρ n k / N)) := by
    rw [show ‖e p‖ = Real.exp (-p.1) *
        |inner ℝ (b p) (PeriodizedWave.velocity χ ρ N n k w p.1 p.2 -
          PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2)| by
      simp only [e, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hB p hp)
        (PeriodizedWaveEstimates.velocity_remainder_norm_le hχ hs hchart ρ n k w
          hn hk hnk N hN p.1 p.2) (norm_nonneg _) hB0)
  calc
    _ = ‖∫ p : ℝ × Torus d, e p ∂((volume : Measure ℝ).prod (torusVolume d))‖ := by
      simp only [weightedCrossPairing]
      rw [← integral_sub hvi hLi, Real.norm_eq_abs]
      congr 1
      apply integral_congr_ae
      filter_upwards with p
      simp only [e, inner_sub_right, mul_sub]
    _ ≤ ∫ p : ℝ × Torus d, ‖e p‖ ∂((volume : Measure ℝ).prod (torusVolume d)) :=
      norm_integral_le_integral_norm _
    _ = ∫ p in cutoffImage χ, ‖e p‖
        ∂((volume : Measure ℝ).prod (torusVolume d)) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ p in cutoffImage χ,
        Real.exp (-p.1) * (B * (WaveBounds.velocityConstant χ ρ n k / N))
        ∂((volume : Measure ℝ).prod (torusVolume d)) := by
      apply integral_mono_ae he.norm.integrableOn ((cutoffWeight_integrable hs).mul_const _)
      filter_upwards [ae_restrict_mem (cutoffImage_isCompact hs).measurableSet] with p hp
      exact hbound p hp
    _ = _ := by
      rw [integral_mul_const]
      change cutoffWeight χ * (B * (WaveBounds.velocityConstant χ ρ n k / N)) = _
      ring

/-- The actual localized differentiated velocity has vanishing cross
pairing. The background bound is derived on the fixed compact cutoff image. -/
theorem tendsto_weightedCrossPairing_velocity
    (b : ℝ × Torus d → SpatialVector d) (hb : Continuous b)
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0) :
    Tendsto (fun N : ℝ => weightedCrossPairing b
      (PeriodizedWave.velocity χ ρ N n k w)) atTop (𝓝 0) := by
  obtain ⟨B₀, hB₀⟩ := (cutoffImage_isCompact hs).exists_bound_of_continuousOn hb.continuousOn
  let B : ℝ := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ p ∈ cutoffImage χ, ‖b p‖ ≤ B :=
    fun p hp => (hB₀ p hp).trans (le_max_left _ _)
  have hk0 : k ≠ 0 := by
    intro hz
    simpa [hz] using hk
  have herror : Tendsto (fun N : ℝ =>
      weightedCrossPairing b (PeriodizedWave.velocity χ ρ N n k w) -
        weightedCrossPairing b (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hbound : ∀ᶠ N : ℝ in atTop,
        |weightedCrossPairing b (PeriodizedWave.velocity χ ρ N n k w) -
          weightedCrossPairing b (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w)| ≤
            (B * WaveBounds.velocityConstant χ ρ n k * cutoffWeight χ) / N := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
      exact weightedCrossPairing_error_le b hb hχ hs hchart ρ n k w hn hk hnk B hB0 hB N hN
    have hdiv : Tendsto (fun N : ℝ =>
        (B * WaveBounds.velocityConstant χ ρ n k * cutoffWeight χ) / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound hdiv
  have hlim := herror.add (tendsto_weightedCrossPairing_leading b hb hχ hs hchart ρ n k w hk0)
  simpa only [sub_add_cancel, add_zero] using hlim

private def clampedBackground (a c : ℝ) (b : ℝ × Torus d → SpatialVector d) :
    ℝ × Torus d → SpatialVector d :=
  fun p => b (max a (min c p.1), p.2)

private theorem clampedBackground_continuous (a c : ℝ) (hac : a ≤ c)
    (b : ℝ × Torus d → SpatialVector d)
    (hb : ContinuousOn b (Icc a c ×ˢ (univ : Set (Torus d)))) :
    Continuous (clampedBackground a c b) := by
  change Continuous (b ∘ (fun p : ℝ × Torus d => (max a (min c p.1), p.2)))
  apply hb.comp_continuous
  · exact (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
  · intro p
    exact ⟨⟨le_max_left _ _, max_le hac (min_le_left _ _)⟩, mem_univ _⟩

private theorem velocity_zero_off_time
    {χ : LocalizedStress.SpaceTime d → ℝ} (hs : HasCompactSupport χ)
    {I : Set ℝ} (hI : ∀ p ∈ tsupport χ, p.1 ∈ I)
    (ρ N : ℝ) (n k w : SpatialVector d) (t : ℝ) (ht : t ∉ I) (y : Torus d) :
    PeriodizedWave.velocity χ ρ N n k w t y = 0 := by
  by_contra hn
  have hmem : (t, y) ∈ Function.support (fun p : ℝ × Torus d =>
      PeriodizedWave.velocity χ ρ N n k w p.1 p.2) := hn
  obtain ⟨p, hp, heq⟩ := PeriodizedWave.velocity_tsupport_subset_cutoff hs ρ N n k w
    (subset_tsupport _ hmem)
  have htime : p.1 = t := congrArg Prod.fst heq
  exact ht (htime ▸ hI p hp)

private theorem cross_integrand_eq_clamped
    (a c : ℝ) (b : ℝ × Torus d → SpatialVector d)
    {χ : LocalizedStress.SpaceTime d → ℝ} (hs : HasCompactSupport χ)
    (hI : ∀ p ∈ tsupport χ, p.1 ∈ Icc a c)
    (ρ N : ℝ) (n k w : SpatialVector d) :
    (fun p : ℝ × Torus d => Real.exp (-p.1) *
      inner ℝ (b p) (PeriodizedWave.velocity χ ρ N n k w p.1 p.2)) =
    (fun p : ℝ × Torus d => Real.exp (-p.1) *
      inner ℝ (clampedBackground a c b p) (PeriodizedWave.velocity χ ρ N n k w p.1 p.2)) := by
  funext p
  by_cases ht : p.1 ∈ Icc a c
  · simp only [clampedBackground, min_eq_right ht.2, max_eq_right ht.1, Prod.eta]
  · rw [velocity_zero_off_time hs hI ρ N n k w p.1 ht p.2]
    simp only [inner_zero_right, mul_zero]

/-- Source cylinder continuity suffices for genuine integrability, because
the actual velocity vanishes outside that cylinder. -/
theorem velocity_weightedCross_integrable_of_continuousOn
    (a c : ℝ) (hac : a ≤ c) (b : ℝ × Torus d → SpatialVector d)
    (hb : ContinuousOn b (Icc a c ×ˢ (univ : Set (Torus d))))
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (hI : ∀ p ∈ tsupport χ, p.1 ∈ Icc a c)
    (ρ N : ℝ) (n k w : SpatialVector d) :
    Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) *
      inner ℝ (b p) (PeriodizedWave.velocity χ ρ N n k w p.1 p.2))
      ((volume : Measure ℝ).prod (torusVolume d)) := by
  rw [cross_integrand_eq_clamped a c b hs hI ρ N n k w]
  exact velocity_weightedCross_integrable _ (clampedBackground_continuous a c hac b hb)
    hχ hs ρ N n k w

/-- The source cross-term limit uses only continuity on the closed source
cylinder. The cutoff and all wave parameters are fixed before frequency. -/
theorem tendsto_weightedCrossPairing_velocity_of_continuousOn
    (a c : ℝ) (hac : a ≤ c) (b : ℝ × Torus d → SpatialVector d)
    (hb : ContinuousOn b (Icc a c ×ˢ (univ : Set (Torus d))))
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (hI : ∀ p ∈ tsupport χ, p.1 ∈ Icc a c)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0) :
    Tendsto (fun N : ℝ => weightedCrossPairing b
      (PeriodizedWave.velocity χ ρ N n k w)) atTop (𝓝 0) := by
  have hlim := tendsto_weightedCrossPairing_velocity _
    (clampedBackground_continuous a c hac b hb) hχ hs hchart ρ n k w hn hk hnk
  apply hlim.congr'
  exact Eventually.of_forall fun N => by
    unfold weightedCrossPairing
    apply integral_congr_ae
    exact Eventually.of_forall fun p =>
      (congrFun (cross_integrand_eq_clamped a c b hs hI ρ N n k w) p).symm

/-- The same actual pairing is the source iterated integral on the chosen
time interval. Fubini uses the proved cylinder integrability. -/
theorem weightedCrossPairing_velocity_eq_integral_on_time
    (a c : ℝ) (hac : a ≤ c) (b : ℝ × Torus d → SpatialVector d)
    (hb : ContinuousOn b (Icc a c ×ˢ (univ : Set (Torus d))))
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (hI : ∀ p ∈ tsupport χ, p.1 ∈ Icc a c)
    (ρ N : ℝ) (n k w : SpatialVector d) :
    weightedCrossPairing b (PeriodizedWave.velocity χ ρ N n k w) =
      ∫ t in Icc a c, ∫ y : Torus d, Real.exp (-t) *
        inner ℝ (b (t, y)) (PeriodizedWave.velocity χ ρ N n k w t y) ∂torusVolume d := by
  have hi := velocity_weightedCross_integrable_of_continuousOn a c hac b hb hχ hs hI ρ N n k w
  unfold weightedCrossPairing
  rw [integral_prod _ hi]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hz := velocity_zero_off_time hs hI ρ N n k w t ht
  simp only [hz, inner_zero_right, mul_zero, integral_zero]

end AdmissibleEuler.PeriodizedWaveCrossTerm

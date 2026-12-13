module

public import AdmissibleEuler.SpaceTimePeriodization
public import AdmissibleEuler.OscillatoryAveraging
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate and Euclidean volume for localized torus fields

The coordinate product measure used by TorusIntegration is identified with
the actual Euclidean volume through mathlib's proved volume preservation of
`WithLp.toLp 2`. The corresponding product map also preserves the existing
space-time volume. No inner product is placed on the product normed space.

For a genuinely smooth compactly supported field in the unit chart, this
normalization and the proved no-overlap identity transfer its squared norm
and its exponentially weighted space-time integral exactly to the torus.
All integrability needed for change of measure and Fubini is proved.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.ChartVolume

open Filter Function Set MeasureTheory
open scoped BigOperators ContDiff Topology

variable {d : ℕ}

/-- Coordinate product Lebesgue measure has exactly the Euclidean volume
normalization of the project's actual spatial vector space. -/
theorem coordinateToSpatial_measurePreserving (d : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → SpatialVector d)
      (coordinateVolume d) (volume : Measure (SpatialVector d)) := by
  change MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → SpatialVector d)
    (volume : Measure (Fin d → ℝ)) (volume : Measure (SpatialVector d))
  exact PiLp.volume_preserving_toLp (Fin d)

/-- Adding the unchanged real time coordinate gives the actual space-time
volume, with the ordinary product norm and product measure. -/
theorem coordinateToSpaceTime_measurePreserving (d : ℕ) :
    MeasurePreserving
      (fun p : ℝ × (Fin d → ℝ) ↦ ((p.1, WithLp.toLp 2 p.2) : LocalizedStress.SpaceTime d))
      ((volume : Measure ℝ).prod (coordinateVolume d))
      (volume : Measure (LocalizedStress.SpaceTime d)) := by
  letI : SFinite (coordinateVolume d) := by
    change SFinite (volume : Measure (Fin d → ℝ))
    infer_instance
  change MeasurePreserving
    (Prod.map (id : ℝ → ℝ) (WithLp.toLp 2 : (Fin d → ℝ) → SpatialVector d))
    ((volume : Measure ℝ).prod (coordinateVolume d))
    ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d)))
  exact (MeasurePreserving.id volume).prod (coordinateToSpatial_measurePreserving d)

section IntegralTransport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem integral_of_measurePreserving
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {q : X → Y}
    (hq : MeasurePreserving q μ ν) (f : Y → F) (hf : Integrable f ν) :
    (∫ x, f (q x) ∂μ) = ∫ y, f y ∂ν := by
  have hmap : AEStronglyMeasurable f (Measure.map q μ) := by
    rw [hq.map_eq]
    exact hf.aestronglyMeasurable
  calc
    _ = ∫ y, f y ∂Measure.map q μ := (integral_map hq.measurable.aemeasurable hmap).symm
    _ = _ := by rw [hq.map_eq]

/-- Genuine spatial integrability transports to the coordinate product. -/
theorem integrable_coordinateToSpatial (f : SpatialVector d → F)
    (hf : Integrable f (volume : Measure (SpatialVector d))) :
    Integrable (fun x : Fin d → ℝ ↦ f (WithLp.toLp 2 x)) (coordinateVolume d) :=
  (coordinateToSpatial_measurePreserving d).integrable_comp_of_integrable hf

/-- Integrals in actual Euclidean space and coordinate product space agree.
The hypothesis records genuine integrability, not totalized-integral equality. -/
theorem integral_coordinateToSpatial (f : SpatialVector d → F)
    (hf : Integrable f (volume : Measure (SpatialVector d))) :
    (∫ x : Fin d → ℝ, f (WithLp.toLp 2 x) ∂coordinateVolume d) =
      ∫ x : SpatialVector d, f x :=
  integral_of_measurePreserving (coordinateToSpatial_measurePreserving d) f hf

/-- Genuine space-time integrability transports to the coordinate product. -/
theorem integrable_coordinateToSpaceTime (f : LocalizedStress.SpaceTime d → F)
    (hf : Integrable f (volume : Measure (LocalizedStress.SpaceTime d))) :
    Integrable (fun p : ℝ × (Fin d → ℝ) ↦ f (p.1, WithLp.toLp 2 p.2))
      ((volume : Measure ℝ).prod (coordinateVolume d)) :=
  (coordinateToSpaceTime_measurePreserving d).integrable_comp_of_integrable hf

/-- The coordinate space-time integral equals the genuine Euclidean
space-time integral used by the oscillatory averaging theorem. -/
theorem integral_coordinateToSpaceTime (f : LocalizedStress.SpaceTime d → F)
    (hf : Integrable f (volume : Measure (LocalizedStress.SpaceTime d))) :
    (∫ p : ℝ × (Fin d → ℝ), f (p.1, WithLp.toLp 2 p.2)
      ∂((volume : Measure ℝ).prod (coordinateVolume d))) =
      ∫ p : LocalizedStress.SpaceTime d, f p :=
  integral_of_measurePreserving (coordinateToSpaceTime_measurePreserving d) f hf

end IntegralTransport

section NormIntegrals

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_sq_continuous {X : Type*} [TopologicalSpace X]
    {f : X → F} (hf : Continuous f) : Continuous (fun x ↦ ‖f x‖ ^ 2) := by
  simpa only [Pi.pow_def] using hf.norm.pow 2

private theorem norm_sq_hasCompactSupport {X : Type*} [TopologicalSpace X]
    {f : X → F} (hs : HasCompactSupport f) : HasCompactSupport (fun x ↦ ‖f x‖ ^ 2) :=
  hs.comp_left (g := fun z : F ↦ ‖z‖ ^ 2) (by simp)

/-- The exponentially weighted squared norm of an actual compactly
supported continuous Euclidean field is genuinely integrable. -/
theorem weighted_norm_sq_integrable {f : LocalizedStress.SpaceTime d → F}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun p ↦ Real.exp (-p.1) * ‖f p‖ ^ 2)
      (volume : Measure (LocalizedStress.SpaceTime d)) := by
  have hw : Continuous (fun p : LocalizedStress.SpaceTime d ↦ Real.exp (-p.1)) := by fun_prop
  have hc : Continuous (fun p : LocalizedStress.SpaceTime d ↦ Real.exp (-p.1) * ‖f p‖ ^ 2) := by
    simpa only [Pi.mul_def] using hw.mul (norm_sq_continuous hf)
  have hsupport : HasCompactSupport (fun p : LocalizedStress.SpaceTime d ↦
      Real.exp (-p.1) * ‖f p‖ ^ 2) := by
    simpa only [Pi.mul_def] using
      ((norm_sq_hasCompactSupport hs).mul_left
        (f := fun p : LocalizedStress.SpaceTime d ↦ Real.exp (-p.1)))
  exact hc.integrable_of_hasCompactSupport hsupport

/-- The corresponding actual torus space-time integrand is genuinely
integrable by proved compact support and joint continuity. -/
theorem weighted_periodized_norm_sq_integrable {f : LocalizedStress.SpaceTime d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Integrable (fun p : ℝ × Torus d ↦
      Real.exp (-p.1) * ‖SpaceTimePeriodization.periodize f p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d)) := by
  have hP := SpaceTimePeriodization.periodize_continuous hf hs
  have hsP := SpaceTimePeriodization.periodize_hasCompactSupport hs
  have hw : Continuous (fun p : ℝ × Torus d ↦ Real.exp (-p.1)) := by fun_prop
  have hc : Continuous (fun p : ℝ × Torus d ↦
      Real.exp (-p.1) * ‖SpaceTimePeriodization.periodize f p.1 p.2‖ ^ 2) := by
    simpa only [Pi.mul_def] using hw.mul (norm_sq_continuous hP)
  have hsupport : HasCompactSupport (fun p : ℝ × Torus d ↦
      Real.exp (-p.1) * ‖SpaceTimePeriodization.periodize f p.1 p.2‖ ^ 2) := by
    simpa only [Pi.mul_def] using
      ((norm_sq_hasCompactSupport hsP).mul_left
        (f := fun p : ℝ × Torus d ↦ Real.exp (-p.1)))
  exact hc.integrable_of_hasCompactSupport hsupport

/-- In the unit chart, the exact torus squared-norm integral equals its
genuine whole Euclidean-space integral, with no overlapping translates. -/
theorem integral_norm_sq_periodize_eq {f : LocalizedStress.SpaceTime d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hchart : Function.support f ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d)) (t : ℝ) :
    (∫ y : Torus d, ‖SpaceTimePeriodization.periodize f t y‖ ^ 2 ∂torusVolume d) =
      ∫ x : SpatialVector d, ‖f (t, x)‖ ^ 2 := by
  have hc : Continuous (fun x : SpatialVector d ↦ f (t, x)) := by
    simpa only [Function.comp_def, id_eq] using
      hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun x : SpatialVector d ↦ ‖f (t, x)‖ ^ 2) volume :=
    (norm_sq_continuous hc).integrable_of_hasCompactSupport
      (norm_sq_hasCompactSupport (SpaceTimePeriodization.slice_hasCompactSupport hs t))
  calc
    _ = ∫ x in fundamentalCube d, ‖f (t, WithLp.toLp 2 x)‖ ^ 2 ∂coordinateVolume d :=
      SpaceTimePeriodization.integral_norm_sq_periodize_eq_fundamentalCube hf hs hchart t
    _ = ∫ x : Fin d → ℝ, ‖f (t, WithLp.toLp 2 x)‖ ^ 2 ∂coordinateVolume d := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : f (t, WithLp.toLp 2 x) = 0 := by
        by_contra hnonzero
        apply hx
        have hinside := hchart hnonzero
        intro i _
        have hi := hinside i
        change 0 ≤ x i ∧ x i < 0 + 1 at hi
        apply Set.mem_Ico.mpr
        simpa only [zero_add] using hi
      rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ = _ := integral_coordinateToSpatial (fun x : SpatialVector d ↦ ‖f (t, x)‖ ^ 2) hi

/-- The weighted time-integrated torus norm equals the actual Euclidean
space-time integral. Both space-time integrands are genuinely integrable;
Fubini is applied only after proving the Euclidean integrability. -/
theorem integral_weighted_norm_sq_periodize_eq {f : LocalizedStress.SpaceTime d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hchart : Function.support f ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d)) :
    (∫ t : ℝ, ∫ y : Torus d,
      Real.exp (-t) * ‖SpaceTimePeriodization.periodize f t y‖ ^ 2 ∂torusVolume d) =
      ∫ p : LocalizedStress.SpaceTime d, Real.exp (-p.1) * ‖f p‖ ^ 2 := by
  calc
    _ = ∫ t : ℝ, Real.exp (-t) *
        (∫ y : Torus d, ‖SpaceTimePeriodization.periodize f t y‖ ^ 2 ∂torusVolume d) := by
      apply integral_congr_ae
      filter_upwards with t
      exact integral_const_mul _ _
    _ = ∫ t : ℝ, Real.exp (-t) * (∫ x : SpatialVector d, ‖f (t, x)‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [integral_norm_sq_periodize_eq hf hs hchart t]
    _ = ∫ t : ℝ, ∫ x : SpatialVector d, Real.exp (-t) * ‖f (t, x)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards with t
      exact (integral_const_mul _ _).symm
    _ = _ := by
      have hi : Integrable (fun p : LocalizedStress.SpaceTime d ↦
          Real.exp (-p.1) * ‖f p‖ ^ 2)
          ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) :=
        weighted_norm_sq_integrable hf.continuous hs
      exact (integral_prod _ hi).symm

end NormIntegrals

private theorem scalarSource_support_subset (χ : LocalizedStress.SpaceTime d → ℝ)
    (N : ℝ) (k w : SpatialVector d) :
    Function.support (WaveProfile.scalarSource χ N k w) ⊆ Function.support χ := by
  intro p hp
  intro hzero
  apply hp
  simp only [WaveProfile.scalarSource, hzero, zero_mul]

/-- The actual periodized scalar cutoff wave has the weighted squared
average one half. This transfers the proved Euclidean Riemann--Lebesgue
limit through the proved chart-volume identity, with the cutoff fixed
before the frequency and with genuine integrability of its weight. -/
theorem tendsto_integral_weighted_scalarWave_sq
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : Function.support χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (k w : SpatialVector d) (hk : k ≠ 0) :
    Tendsto (fun N : ℝ ↦ ∫ t : ℝ, ∫ y : Torus d, Real.exp (-t) *
      ‖SpaceTimePeriodization.periodize (WaveProfile.scalarSource χ N k w) t y‖ ^ 2
      ∂torusVolume d) atTop
      (𝓝 ((1 / 2 : ℝ) * (∫ p : LocalizedStress.SpaceTime d,
        Real.exp (-p.1) * ‖χ p‖ ^ 2))) := by
  let a : LocalizedStress.SpaceTime d → ℝ := fun p ↦ Real.exp (-p.1) * ‖χ p‖ ^ 2
  have ha : Integrable a (volume : Measure (LocalizedStress.SpaceTime d)) :=
    weighted_norm_sq_integrable hχ.continuous hs
  have heq (N : ℝ) :
      (∫ t : ℝ, ∫ y : Torus d, Real.exp (-t) *
        ‖SpaceTimePeriodization.periodize (WaveProfile.scalarSource χ N k w) t y‖ ^ 2
        ∂torusVolume d) =
      ∫ p : LocalizedStress.SpaceTime d, a p * Real.cos (WaveProfile.phase N k w p) ^ 2 := by
    rw [integral_weighted_norm_sq_periodize_eq (WaveProfile.scalarSource_contDiff hχ N k w)
      (hs.mono (scalarSource_support_subset χ N k w))
      ((scalarSource_support_subset χ N k w).trans hchart)]
    apply integral_congr_ae
    filter_upwards with p
    dsimp only [a, WaveProfile.scalarSource]
    simp only [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hlim := OscillatoryAveraging.tendsto_integral_weight_mul_cos_sq_volume a ha k w hk
  exact (hlim.congr' (Filter.Eventually.of_forall fun N ↦ (heq N).symm) :)

/-- For sufficiently large frequency, the actual scalar cutoff-wave energy
is at least one quarter of the fixed weighted cutoff mass. Positivity of
that mass is not assumed: its zero case follows from nonnegativity, and
the positive case follows from the actual half-average limit. -/
theorem eventually_scalarWave_energy_ge_quarter
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : Function.support χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (k w : SpatialVector d) (hk : k ≠ 0) :
    ∀ᶠ N : ℝ in atTop,
      (1 / 4 : ℝ) * (∫ p : LocalizedStress.SpaceTime d, Real.exp (-p.1) * ‖χ p‖ ^ 2) ≤
        ∫ t : ℝ, ∫ y : Torus d, Real.exp (-t) *
          ‖SpaceTimePeriodization.periodize (WaveProfile.scalarSource χ N k w) t y‖ ^ 2
          ∂torusVolume d := by
  let M : ℝ := ∫ p : LocalizedStress.SpaceTime d, Real.exp (-p.1) * ‖χ p‖ ^ 2
  have hM : 0 ≤ M := integral_nonneg (fun p ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  by_cases hzero : M = 0
  · filter_upwards with N
    change (1 / 4 : ℝ) * M ≤ _
    rw [hzero, mul_zero]
    apply integral_nonneg
    intro t
    apply integral_nonneg
    intro y
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · have hpos : 0 < M := by
      rcases lt_or_eq_of_le hM with h | h
      · exact h
      · exact False.elim (hzero h.symm)
    have hlim := tendsto_integral_weighted_scalarWave_sq hχ hs hchart k w hk
    have hgap : (1 / 4 : ℝ) * M < (1 / 2 : ℝ) * M := by linarith
    have hlarge := (tendsto_order.mp hlim).1 ((1 / 4 : ℝ) * M) hgap
    exact hlarge.mono (fun _ h ↦ le_of_lt h)

end AdmissibleEuler.ChartVolume

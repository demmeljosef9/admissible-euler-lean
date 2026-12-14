module

public import AdmissibleEuler.WaveProfile
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Actual averaging of the transported waves

The spacetime is the existing product `ℝ × SpatialVector d`, with its
ordinary product norm. Its oscillatory phase is represented by a continuous
linear functional, so the dual-space Riemann--Lebesgue theorem applies
without an inner-product structure on the product.

For every integrable real scalar weight and every nonzero spatial direction
`k`, the weighted cosine integral tends to zero as the real frequency tends
to positive infinity. The weighted squared cosine tends to half the integral
of the weight. The drift is arbitrary and fixed before the frequency.

All products whose integrals are used below are proved integrable. In
particular, passage to real parts does not use a totalized integral of a
nonintegrable function. These are whole-space averaging statements; cutoff
construction, restriction to source cells, and torus gluing are separate.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.OscillatoryAveraging

open MeasureTheory Filter
open scoped Topology

variable {d : ℕ}

/-- The phase covector is nonzero whenever the actual spatial wave
direction is nonzero. Evaluation at `(0,k)` witnesses this fact. -/
theorem phaseLinear_ne_zero (k w : SpatialVector d) (hk : k ≠ 0) :
    WaveProfile.phaseLinear 1 k w ≠ 0 := by
  intro h
  have hval : WaveProfile.phaseLinear 1 k w ((0 : ℝ), k) = 0 :=
    congrArg (fun L : LocalizedStress.SpaceTime d →L[ℝ] ℝ ↦ L ((0 : ℝ), k)) h
  have hsq : ‖k‖ ^ 2 = 0 := by
    calc
      ‖k‖ ^ 2 = WaveProfile.phase 1 k w ((0 : ℝ), k) := by
        simp [WaveProfile.phase, real_inner_self_eq_norm_sq]
      _ = WaveProfile.phaseLinear 1 k w ((0 : ℝ), k) :=
        congrFun (WaveProfile.phase_eq_linear 1 k w) ((0 : ℝ), k)
      _ = 0 := hval
  exact hk (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- The dual frequency which converts mathlib's `exp(-2πi ξ(p))`
convention into the paper's `exp(i N ⟪k,x-tw⟫)` convention. -/
def frequency (N : ℝ) (k w : SpatialVector d) :
    StrongDual ℝ (LocalizedStress.SpaceTime d) :=
  (-N / (2 * Real.pi)) • WaveProfile.phaseLinear 1 k w

/-- The exact norm of the frequency for nonnegative real `N`. -/
theorem frequency_norm (N : ℝ) (hN : 0 ≤ N) (k w : SpatialVector d) :
    ‖frequency N k w‖ =
      (N / (2 * Real.pi)) * ‖WaveProfile.phaseLinear 1 k w‖ := by
  unfold frequency
  rw [norm_smul, norm_div, norm_neg, Real.norm_of_nonneg hN,
    Real.norm_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).le]

/-- Nonzero spatial direction forces the actual covector norm to infinity.
No norm or inner product on a coordinate function space is substituted. -/
theorem frequency_norm_tendsto_atTop (k w : SpatialVector d) (hk : k ≠ 0) :
    Tendsto (fun N : ℝ ↦ ‖frequency N k w‖) atTop atTop := by
  have hpi : (0 : ℝ) < 2 * Real.pi :=
    mul_pos (by norm_num) Real.pi_pos
  have hcov : 0 < ‖WaveProfile.phaseLinear 1 k w‖ :=
    norm_pos_iff.mpr (phaseLinear_ne_zero k w hk)
  have hdiv : Tendsto (fun N : ℝ ↦ N / (2 * Real.pi)) atTop atTop :=
    (tendsto_id : Tendsto (fun N : ℝ ↦ N) atTop atTop).atTop_div_const hpi
  have hbase : Tendsto
      (fun N : ℝ ↦ (N / (2 * Real.pi)) * ‖WaveProfile.phaseLinear 1 k w‖)
      atTop atTop :=
    hdiv.atTop_mul_const hcov
  apply hbase.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  exact (frequency_norm N hN k w).symm

/-- The dual frequencies leave every compact subset of the actual dual
space. This is the hypothesis needed by Riemann--Lebesgue. -/
theorem frequency_tendsto_cocompact (k w : SpatialVector d) (hk : k ≠ 0) :
    Tendsto (fun N : ℝ ↦ frequency N k w) atTop
      (cocompact (StrongDual ℝ (LocalizedStress.SpaceTime d))) := by
  apply tendsto_cocompact_of_tendsto_dist_comp_atTop
    (0 : StrongDual ℝ (LocalizedStress.SpaceTime d))
  simpa only [dist_eq_norm, sub_zero] using frequency_norm_tendsto_atTop k w hk

private theorem frequency_phase (N : ℝ) (k w : SpatialVector d)
    (p : LocalizedStress.SpaceTime d) :
    2 * Real.pi * (-frequency N k w p) = WaveProfile.phase N k w p := by
  have hlin : WaveProfile.phaseLinear 1 k w p = inner ℝ k (p.2 - p.1 • w) := by
    simpa only [WaveProfile.phase, one_mul] using
      congrFun (WaveProfile.phase_eq_linear 1 k w).symm p
  change 2 * Real.pi * (-((-N / (2 * Real.pi)) *
    WaveProfile.phaseLinear 1 k w p)) = N * inner ℝ k (p.2 - p.1 • w)
  rw [hlin]
  field_simp [Real.pi_ne_zero] <;> ring

private theorem character_re (N : ℝ) (k w : SpatialVector d)
    (p : LocalizedStress.SpaceTime d) :
    (Real.fourierChar (-frequency N k w p) : ℂ).re =
      Real.cos (WaveProfile.phase N k w p) := by
  rw [Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re, frequency_phase]

private theorem character_weight_re (a : LocalizedStress.SpaceTime d → ℝ)
    (N : ℝ) (k w : SpatialVector d) (p : LocalizedStress.SpaceTime d) :
    (Real.fourierChar (-frequency N k w p) • (a p : ℂ)).re =
      a p * Real.cos (WaveProfile.phase N k w p) := by
  rw [Circle.smul_def, smul_eq_mul, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [character_re]
  ring

private theorem integrable_character_weight {μ : Measure (LocalizedStress.SpaceTime d)}
    (a : LocalizedStress.SpaceTime d → ℝ) (ha : Integrable a μ)
    (N : ℝ) (k w : SpatialVector d) :
    Integrable (fun p ↦ Real.fourierChar (-frequency N k w p) • (a p : ℂ)) μ := by
  have haC : Integrable (fun p ↦ (a p : ℂ)) μ := ha.ofReal
  have hc : Continuous (fun p ↦ Real.fourierChar (-frequency N k w p)) :=
    Real.continuous_fourierChar.comp (frequency N k w).continuous.neg
  have hm : AEStronglyMeasurable
      (fun p ↦ Real.fourierChar (-frequency N k w p) • (a p : ℂ)) μ :=
    hc.aestronglyMeasurable.fun_smul haC.aestronglyMeasurable
  apply (integrable_norm_iff hm).mp
  simpa only [Circle.norm_smul] using haC.norm

/-- Every cosine-weighted integrand is genuinely integrable. No Haar or
nonzero-direction hypothesis is needed for this fact. -/
theorem integrable_weight_mul_cos {μ : Measure (LocalizedStress.SpaceTime d)}
    (a : LocalizedStress.SpaceTime d → ℝ) (ha : Integrable a μ)
    (N : ℝ) (k w : SpatialVector d) :
    Integrable (fun p ↦ a p * Real.cos (WaveProfile.phase N k w p)) μ := by
  apply (integrable_character_weight a ha N k w).re.congr
  filter_upwards with p
  exact character_weight_re a N k w p

/-- The actual weighted cosine integral tends to zero for every integrable
real weight and nonzero spatial direction, with arbitrary fixed drift. -/
theorem tendsto_integral_weight_mul_cos
    {μ : Measure (LocalizedStress.SpaceTime d)} [μ.IsAddHaarMeasure]
    (a : LocalizedStress.SpaceTime d → ℝ) (ha : Integrable a μ)
    (k w : SpatialVector d) (hk : k ≠ 0) :
    Tendsto (fun N : ℝ ↦ ∫ p, a p * Real.cos (WaveProfile.phase N k w p) ∂μ)
      atTop (𝓝 0) := by
  have hRL : Tendsto
      (fun ξ : StrongDual ℝ (LocalizedStress.SpaceTime d) ↦
        ∫ p, Real.fourierChar (-ξ p) • (a p : ℂ) ∂μ)
      (cocompact (StrongDual ℝ (LocalizedStress.SpaceTime d))) (𝓝 0) :=
    tendsto_integral_exp_smul_cocompact (fun p ↦ (a p : ℂ)) μ
  have hcomplex := (hRL.comp (frequency_tendsto_cocompact k w hk) :)
  have hreal := ((Complex.continuous_re.tendsto (0 : ℂ)).comp hcomplex :)
  have heq (N : ℝ) :
      (∫ p, Real.fourierChar (-frequency N k w p) • (a p : ℂ) ∂μ).re =
        ∫ p, a p * Real.cos (WaveProfile.phase N k w p) ∂μ := by
    calc
      _ = ∫ p, (Real.fourierChar (-frequency N k w p) • (a p : ℂ)).re ∂μ := by
        simpa only [RCLike.re_eq_complex_re] using
          (integral_re (integrable_character_weight a ha N k w)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with p
        exact character_weight_re a N k w p
  simpa only [Function.comp_def, Complex.zero_re, heq] using hreal

private theorem cos_sq_phase (N : ℝ) (k w : SpatialVector d)
    (p : LocalizedStress.SpaceTime d) :
    Real.cos (WaveProfile.phase N k w p) ^ 2 =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (WaveProfile.phase (2 * N) k w p) := by
  rw [Real.cos_sq,
    show 2 * WaveProfile.phase N k w p = WaveProfile.phase (2 * N) k w p by
      unfold WaveProfile.phase
      ring]
  ring

/-- The squared-cosine product is integrable for every integrable weight. -/
theorem integrable_weight_mul_cos_sq {μ : Measure (LocalizedStress.SpaceTime d)}
    (a : LocalizedStress.SpaceTime d → ℝ) (ha : Integrable a μ)
    (N : ℝ) (k w : SpatialVector d) :
    Integrable (fun p ↦ a p * Real.cos (WaveProfile.phase N k w p) ^ 2) μ := by
  apply ((ha.add (integrable_weight_mul_cos a ha (2 * N) k w)).const_mul
    (1 / 2 : ℝ)).congr
  filter_upwards with p
  simp only [Pi.add_apply]
  rw [cos_sq_phase]
  ring

/-- The exact squared-cosine integral is half the weight integral plus
half the cosine integral at doubled frequency. Both summands are integrable. -/
theorem integral_weight_mul_cos_sq_eq {μ : Measure (LocalizedStress.SpaceTime d)}
    (a : LocalizedStress.SpaceTime d → ℝ) (ha : Integrable a μ)
    (N : ℝ) (k w : SpatialVector d) :
    (∫ p, a p * Real.cos (WaveProfile.phase N k w p) ^ 2 ∂μ) =
      (1 / 2 : ℝ) * (∫ p, a p ∂μ) +
        (1 / 2 : ℝ) * (∫ p, a p * Real.cos (WaveProfile.phase (2 * N) k w p) ∂μ) := by
  calc
    _ = ∫ p, (1 / 2 : ℝ) * a p +
        (1 / 2 : ℝ) * (a p * Real.cos (WaveProfile.phase (2 * N) k w p)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [cos_sq_phase]
      ring
    _ = _ := by
      rw [integral_add (ha.const_mul (1 / 2 : ℝ))
        ((integrable_weight_mul_cos a ha (2 * N) k w).const_mul (1 / 2 : ℝ)),
        integral_const_mul, integral_const_mul]

/-- Squared cosine has the actual weighted average one half, for arbitrary
integrable signed weights. This follows from the proved doubled-frequency limit. -/
theorem tendsto_integral_weight_mul_cos_sq
    {μ : Measure (LocalizedStress.SpaceTime d)} [μ.IsAddHaarMeasure]
    (a : LocalizedStress.SpaceTime d → ℝ) (ha : Integrable a μ)
    (k w : SpatialVector d) (hk : k ≠ 0) :
    Tendsto (fun N : ℝ ↦ ∫ p, a p * Real.cos (WaveProfile.phase N k w p) ^ 2 ∂μ)
      atTop (𝓝 ((1 / 2 : ℝ) * (∫ p, a p ∂μ))) := by
  have htwo : Tendsto (fun N : ℝ ↦ 2 * N) atTop atTop :=
    (tendsto_id : Tendsto (fun N : ℝ ↦ N) atTop atTop).const_mul_atTop (by norm_num)
  have hosc := ((tendsto_integral_weight_mul_cos a ha k w hk).comp htwo :)
  have hsum := (tendsto_const_nhds
    (x := (1 / 2 : ℝ) * (∫ p, a p ∂μ))).add (hosc.const_mul (1 / 2 : ℝ))
  simpa only [Function.comp_def, mul_zero, add_zero,
    integral_weight_mul_cos_sq_eq a ha] using hsum

-- Product volume is the actual spacetime measure. This instance uses
-- product Haar measures, without introducing a product inner product.
local instance spaceTime_volume_isAddHaarMeasure :
    (volume : Measure (LocalizedStress.SpaceTime d)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The cosine limit for the paper's ordinary spacetime volume. -/
theorem tendsto_integral_weight_mul_cos_volume
    (a : LocalizedStress.SpaceTime d → ℝ) (ha : Integrable a)
    (k w : SpatialVector d) (hk : k ≠ 0) :
    Tendsto (fun N : ℝ ↦ ∫ p, a p * Real.cos (WaveProfile.phase N k w p))
      atTop (𝓝 0) :=
  tendsto_integral_weight_mul_cos a ha k w hk

/-- The half-average limit for the paper's ordinary spacetime volume. -/
theorem tendsto_integral_weight_mul_cos_sq_volume
    (a : LocalizedStress.SpaceTime d → ℝ) (ha : Integrable a)
    (k w : SpatialVector d) (hk : k ≠ 0) :
    Tendsto (fun N : ℝ ↦ ∫ p, a p * Real.cos (WaveProfile.phase N k w p) ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * (∫ p, a p))) :=
  tendsto_integral_weight_mul_cos_sq a ha k w hk

end AdmissibleEuler.OscillatoryAveraging

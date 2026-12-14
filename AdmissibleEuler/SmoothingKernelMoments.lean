module

public import AdmissibleEuler.SmoothingKernel
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Actual first and quadratic spatial moments of the smoothing kernel

The fixed source kernel is even in its spatial argument. Its actual
Euclidean vector first moment therefore vanishes for every time parameter,
including parameters at which the whole slice is zero. Integrability is
proved from continuity and the kernel's genuine compact support before
the change of variables under spatial reflection is used.

The same kernel is nonnegative and supported where the Euclidean spatial
norm is less than one. Its quadratic moment in every direction is bounded
by the squared norm of that direction, after integration over the full
product kernel. The slice estimate keeps the actual time-bump mass; a
slice is not incorrectly assigned mass one. No velocity, moment family,
convolution estimate, or dimension restriction is assumed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Metric
open scoped InnerProductSpace

private theorem smoothingKernel_slice_continuous (d : ℕ) (τ : ℝ) :
    Continuous (fun z : SpatialVector d => smoothingKernel d (τ, z)) :=
  (smoothingKernel_contDiff d).continuous.comp
    (continuous_const.prodMk continuous_id)

private theorem smoothingKernel_slice_hasCompactSupport (d : ℕ) (τ : ℝ) :
    HasCompactSupport (fun z : SpatialVector d => smoothingKernel d (τ, z)) := by
  apply ((smoothingSpatialBump d).hasCompactSupport_normed
    (μ := (volume : Measure (SpatialVector d)))).mono
  intro z hz
  change smoothingTimeBump.normed volume τ *
    (smoothingSpatialBump d).normed volume z ≠ 0 at hz
  exact (mul_ne_zero_iff.mp hz).2

/-- Every spatial slice of the actual kernel is genuinely integrable. -/
theorem smoothingKernel_slice_integrable (d : ℕ) (τ : ℝ) :
    Integrable (fun z : SpatialVector d => smoothingKernel d (τ, z)) volume := by
  change Integrable (fun z : SpatialVector d => smoothingTimeBump.normed volume τ *
    (smoothingSpatialBump d).normed volume z) volume
  exact (smoothingSpatialBump d).integrable_normed.const_mul
    (smoothingTimeBump.normed volume τ)

/-- A spatial slice has exactly the mass of its normalized time bump. -/
theorem smoothingKernel_slice_integral (d : ℕ) (τ : ℝ) :
    (∫ z : SpatialVector d, smoothingKernel d (τ, z)) =
      smoothingTimeBump.normed volume τ := by
  change (∫ z : SpatialVector d, smoothingTimeBump.normed volume τ *
    (smoothingSpatialBump d).normed volume z) = smoothingTimeBump.normed volume τ
  rw [integral_const_mul, (smoothingSpatialBump d).integral_normed, mul_one]

/-- The vector-valued spatial first moment is an actual Bochner integral. -/
theorem smoothingKernel_firstMoment_integrable (d : ℕ) (τ : ℝ) :
    Integrable (fun z : SpatialVector d => smoothingKernel d (τ, z) • z) volume := by
  apply ((smoothingKernel_slice_continuous d τ).smul
    continuous_id).integrable_of_hasCompactSupport
  apply (smoothingKernel_slice_hasCompactSupport d τ).mono
  intro z hz hzero
  apply hz
  change smoothingKernel d (τ, z) = 0 at hzero
  change smoothingKernel d (τ, z) • z = 0
  rw [hzero, zero_smul]

/-- Spatial reflection makes the same kernel's vector first moment zero
for every real time parameter, without an exceptional-time qualification. -/
theorem smoothingKernel_firstMoment_eq_zero (d : ℕ) (τ : ℝ) :
    (∫ z : SpatialVector d, smoothingKernel d (τ, z) • z) = 0 := by
  let f : SpatialVector d → SpatialVector d :=
    fun z => smoothingKernel d (τ, z) • z
  have hodd (z : SpatialVector d) : f (-z) = -f z := by
    change smoothingKernel d (τ, -z) • (-z) = -(smoothingKernel d (τ, z) • z)
    rw [smoothingKernel_spatial_even, smul_neg]
  letI : (volume : Measure (SpatialVector d)).IsNegInvariant := by
    constructor
    change Measure.map (fun z : SpatialVector d => -z) volume = volume
    exact (LinearIsometryEquiv.neg ℝ (E := SpatialVector d)).measurePreserving.map_eq
  have hreflect := integral_neg_eq_self f (volume : Measure (SpatialVector d))
  have heq : -(∫ z : SpatialVector d, f z) = ∫ z : SpatialVector d, f z := by
    simpa only [hodd, integral_neg] using hreflect
  letI : IsAddTorsionFree (SpatialVector d) :=
    .of_isTorsionFree ℝ (SpatialVector d)
  exact self_eq_neg.mp heq.symm

/-- The scalar quadratic moment of every spatial slice is integrable. -/
theorem smoothingKernel_quadratic_slice_integrable (d : ℕ) (τ : ℝ)
    (ξ : SpatialVector d) :
    Integrable (fun z : SpatialVector d =>
      smoothingKernel d (τ, z) * (inner ℝ ξ z) ^ 2) volume := by
  apply ((smoothingKernel_slice_continuous d τ).mul
    ((continuous_const.inner continuous_id).pow 2)).integrable_of_hasCompactSupport
  apply (smoothingKernel_slice_hasCompactSupport d τ).mono
  intro z hz
  change smoothingKernel d (τ, z) * (inner ℝ ξ z) ^ 2 ≠ 0 at hz
  exact (mul_ne_zero_iff.mp hz).1

private theorem smoothingKernel_quadratic_pointwise_le (d : ℕ) (τ : ℝ)
    (ξ z : SpatialVector d) :
    smoothingKernel d (τ, z) * (inner ℝ ξ z) ^ 2 ≤
      smoothingKernel d (τ, z) * ‖ξ‖ ^ 2 := by
  by_cases hzero : smoothingKernel d (τ, z) = 0
  · simp only [hzero, zero_mul, le_refl]
  · have hsupport : (τ, z) ∈ tsupport (smoothingKernel d) :=
      subset_tsupport _ hzero
    have hz := (smoothingKernel_tsupport_inside d hsupport).2
    change dist z 0 < 1 at hz
    rw [dist_zero_right] at hz
    have hinner : ‖inner ℝ ξ z‖ ≤ ‖ξ‖ := by
      calc
        ‖inner ℝ ξ z‖ ≤ ‖ξ‖ * ‖z‖ := norm_inner_le_norm ξ z
        _ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left hz.le (norm_nonneg ξ)
        _ = ‖ξ‖ := mul_one _
    have hsq : (inner ℝ ξ z) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        ((sq_le_sq₀ (norm_nonneg (inner ℝ ξ z)) (norm_nonneg ξ)).mpr hinner)
    exact mul_le_mul_of_nonneg_left hsq (smoothingKernel_nonneg d (τ, z))

/-- The slice quadratic bound retains its actual, possibly zero, mass. -/
theorem smoothingKernel_quadratic_slice_le (d : ℕ) (τ : ℝ)
    (ξ : SpatialVector d) :
    (∫ z : SpatialVector d, smoothingKernel d (τ, z) * (inner ℝ ξ z) ^ 2) ≤
      smoothingTimeBump.normed volume τ * ‖ξ‖ ^ 2 := by
  calc
    _ ≤ ∫ z : SpatialVector d, smoothingKernel d (τ, z) * ‖ξ‖ ^ 2 :=
      integral_mono (smoothingKernel_quadratic_slice_integrable d τ ξ)
        ((smoothingKernel_slice_integrable d τ).mul_const (‖ξ‖ ^ 2))
        (fun z => smoothingKernel_quadratic_pointwise_le d τ ξ z)
    _ = _ := by rw [integral_mul_const, smoothingKernel_slice_integral]

/-- The same directional quadratic moment is integrable for the actual
product of time and Euclidean spatial Lebesgue volumes. -/
theorem smoothingKernel_quadratic_integrable (d : ℕ) (ξ : SpatialVector d) :
    Integrable (fun p : ℝ × SpatialVector d =>
      smoothingKernel d p * (inner ℝ ξ p.2) ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := by
  apply ((smoothingKernel_contDiff d).continuous.mul
    ((continuous_const.inner continuous_snd).pow 2)).integrable_of_hasCompactSupport
  apply (smoothingKernel_hasCompactSupport d).mono
  intro p hp
  change smoothingKernel d p * (inner ℝ ξ p.2) ^ 2 ≠ 0 at hp
  exact (mul_ne_zero_iff.mp hp).1

/-- The actual normalized product kernel has directional second moment
at most the squared Euclidean norm. This is the source covariance error
bound for the `h² I` correction. -/
theorem smoothingKernel_quadratic_le (d : ℕ) (ξ : SpatialVector d) :
    (∫ p : ℝ × SpatialVector d, smoothingKernel d p * (inner ℝ ξ p.2) ^ 2
      ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d)))) ≤ ‖ξ‖ ^ 2 := by
  calc
    _ ≤ ∫ p : ℝ × SpatialVector d, smoothingKernel d p * ‖ξ‖ ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) :=
      integral_mono (smoothingKernel_quadratic_integrable d ξ)
        ((smoothingKernel_integrable d).mul_const (‖ξ‖ ^ 2))
        (fun p => smoothingKernel_quadratic_pointwise_le d p.1 ξ p.2)
    _ = ‖ξ‖ ^ 2 := by
      rw [integral_mul_const, smoothingKernel_integral, one_mul]

end AdmissibleEuler

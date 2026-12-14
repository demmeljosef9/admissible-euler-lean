module

public import AdmissibleEuler.SmoothingKernel
public import AdmissibleEuler.PeriodizationIntegral
public import AdmissibleEuler.TorusL2Translation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The actual scaled and periodized spatial smoothing kernel

The spatial factor of the fixed source mollifier is the normalized bump
`β = (smoothingSpatialBump d).normed volume`. For every positive radius
we use exactly `βᵣ(x) = (r^d)⁻¹ β(r⁻¹ • x)`. Its support lies in the
Euclidean closed ball of radius `r/2`; the Haar scaling Jacobian proves
that its Euclidean mass is one.

The actual locally finite periodization has mass one on the unit torus
for every positive radius, including radii larger than one. Its translated
two-point kernel is nonnegative, symmetric, jointly continuous in its two
torus points, and invariant under a common translation. These are actual
continuous test kernels for pairing with singular finite measures. No
pointwise representative of a time-dependent L² velocity, signed-measure
Bochner integral, or small-chart support restriction is introduced.

Continuity here is for a fixed positive radius. Joint radius continuity,
the time-dependent signed-moment construction and the identification with
the Bochner velocity average remain separate steps.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Metric Function TorusPeriodization
open scoped BigOperators ContDiff

/-- The exact spatial rescaling of the same normalized source bump. -/
def scaledSpatialKernel (d : ℕ) (r : ℝ) (x : SpatialVector d) : ℝ :=
  (r ^ d)⁻¹ * (smoothingSpatialBump d).normed volume (r⁻¹ • x)

/-- The Euclidean scaled kernel is smooth in its spatial argument. -/
theorem scaledSpatialKernel_contDiff (d : ℕ) (r : ℝ) :
    ContDiff ℝ ∞ (scaledSpatialKernel d r) := by
  have hscale : ContDiff ℝ ∞ (fun x : SpatialVector d => r⁻¹ • x) :=
    (contDiff_id : ContDiff ℝ ∞ (fun x : SpatialVector d => x)).const_smul r⁻¹
  unfold scaledSpatialKernel
  exact contDiff_const.mul ((smoothingSpatialBump d).contDiff_normed.comp hscale)

/-- Positive rescaling preserves nonnegativity at every Euclidean point. -/
theorem scaledSpatialKernel_nonneg (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : SpatialVector d) : 0 ≤ scaledSpatialKernel d r x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le d))
    ((smoothingSpatialBump d).nonneg_normed (r⁻¹ • x))

/-- The scaled kernel retains the source spatial reflection symmetry. -/
theorem scaledSpatialKernel_even (d : ℕ) (r : ℝ) (x : SpatialVector d) :
    scaledSpatialKernel d r (-x) = scaledSpatialKernel d r x := by
  unfold scaledSpatialKernel
  rw [smul_neg, (smoothingSpatialBump d).normed_neg]

/-- The actual topological support has the expected scaled radius. -/
theorem scaledSpatialKernel_tsupport_subset (d : ℕ) {r : ℝ} (hr : 0 < r) :
    tsupport (scaledSpatialKernel d r) ⊆ closedBall (0 : SpatialVector d) (r / 2) := by
  apply closure_minimal ?_ isClosed_closedBall
  intro x hx
  change (r ^ d)⁻¹ * (smoothingSpatialBump d).normed volume (r⁻¹ • x) ≠ 0 at hx
  have hb : r⁻¹ • x ∈ tsupport
      ((smoothingSpatialBump d).normed (volume : Measure (SpatialVector d))) :=
    subset_tsupport _ (mul_ne_zero_iff.mp hx).2
  rw [(smoothingSpatialBump d).tsupport_normed_eq] at hb
  change dist (r⁻¹ • x) 0 ≤ (1 / 2 : ℝ) at hb
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hb
  have hm := mul_le_mul_of_nonneg_left hb hr.le
  rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hm
  rw [mem_closedBall, dist_zero_right]
  linarith

/-- The scaled Euclidean kernel has compact support for every positive radius. -/
theorem scaledSpatialKernel_hasCompactSupport (d : ℕ) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (scaledSpatialKernel d r) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : SpatialVector d) (r / 2))
    ((subset_tsupport _).trans (scaledSpatialKernel_tsupport_subset d hr))

/-- Genuine Euclidean integrability follows from the actual smooth compact support. -/
theorem scaledSpatialKernel_integrable (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (scaledSpatialKernel d r) (volume : Measure (SpatialVector d)) :=
  (scaledSpatialKernel_contDiff d r).continuous.integrable_of_hasCompactSupport
    (scaledSpatialKernel_hasCompactSupport d hr)

/-- The actual `r^d` Haar Jacobian cancels the scaling coefficient exactly. -/
theorem scaledSpatialKernel_integral (d : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ x : SpatialVector d, scaledSpatialKernel d r x) = 1 := by
  have hd : Module.finrank ℝ (SpatialVector d) = d := finrank_euclideanSpace_fin
  unfold scaledSpatialKernel
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (SpatialVector d))
      ((smoothingSpatialBump d).normed volume) hr.le,
    hd, (smoothingSpatialBump d).integral_normed, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (pow_ne_zero d hr.ne')]

/-- The actual periodization of the scaled bump, with all lattice translates retained. -/
def periodizedSpatialKernel (d : ℕ) (r : ℝ) : Torus d → ℝ :=
  periodize (scaledSpatialKernel d r)

/-- Local finiteness of the translates gives a continuous actual torus kernel. -/
theorem periodizedSpatialKernel_continuous (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Continuous (periodizedSpatialKernel d r) := by
  unfold periodizedSpatialKernel
  exact periodize_continuous (scaledSpatialKernel_contDiff d r)
    (scaledSpatialKernel_hasCompactSupport d hr)

/-- Every contributing lattice translate is nonnegative. -/
theorem periodizedSpatialKernel_nonneg (d : ℕ) {r : ℝ} (hr : 0 < r) (y : Torus d) :
    0 ≤ periodizedSpatialKernel d r y := by
  change 0 ≤ ∑ᶠ n : Fin d → ℤ,
    scaledSpatialKernel d r (torusRepresentative y + integerShift d n)
  exact finsum_nonneg (fun n => scaledSpatialKernel_nonneg d hr _)

/-- The same periodized function is genuinely integrable for the actual torus volume. -/
theorem periodizedSpatialKernel_integrable (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (periodizedSpatialKernel d r) (torusVolume d) := by
  unfold periodizedSpatialKernel
  exact PeriodizationIntegral.integrable_periodize (scaledSpatialKernel_contDiff d r)
    (scaledSpatialKernel_hasCompactSupport d hr)

/-- The actual torus mass is one for every positive radius, allowing overlap
between arbitrarily many lattice cells. -/
theorem periodizedSpatialKernel_integral (d : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ y : Torus d, periodizedSpatialKernel d r y ∂torusVolume d) = 1 := by
  unfold periodizedSpatialKernel
  rw [PeriodizationIntegral.integral_periodize_eq (scaledSpatialKernel_contDiff d r)
    (scaledSpatialKernel_hasCompactSupport d hr), scaledSpatialKernel_integral d hr]

private theorem periodicSum_scaledSpatialKernel_even (d : ℕ) (r : ℝ)
    (x : SpatialVector d) :
    periodicSum (scaledSpatialKernel d r) (-x) = periodicSum (scaledSpatialKernel d r) x := by
  unfold periodicSum
  refine finsum_eq_of_bijective (fun n : Fin d → ℤ => -n) (Equiv.neg _).bijective ?_
  intro n
  rw [map_neg]
  have heq : -x + integerShift d n = -(x + -integerShift d n) := by abel
  rw [heq, scaledSpatialKernel_even]

/-- Reindexing the lattice by its negative preserves reflection symmetry
after descent to the actual torus. -/
theorem periodizedSpatialKernel_even (d : ℕ) (r : ℝ) (y : Torus d) :
    periodizedSpatialKernel d r (-y) = periodizedSpatialKernel d r y := by
  unfold periodizedSpatialKernel
  calc
    periodize (scaledSpatialKernel d r) (-y) =
        periodicSum (scaledSpatialKernel d r) (-(torusRepresentative y)) := by
      rw [← periodize_projection, map_neg, torusProjection_representative]
    _ = periodicSum (scaledSpatialKernel d r) (torusRepresentative y) :=
      periodicSum_scaledSpatialKernel_even d r _
    _ = periodize (scaledSpatialKernel d r) y := rfl

/-- The translated two-point kernel used to test a singular spatial moment. -/
def translatedSpatialKernel (d : ℕ) (r : ℝ) (x y : Torus d) : ℝ :=
  periodizedSpatialKernel d r (y - x)

/-- At fixed positive radius the kernel is jointly continuous in its center
and integration point on the actual torus. -/
theorem translatedSpatialKernel_continuous (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : Torus d × Torus d => translatedSpatialKernel d r p.1 p.2) :=
  (periodizedSpatialKernel_continuous d hr).comp (continuous_snd.sub continuous_fst)

/-- The translated kernel remains nonnegative at every pair of torus points. -/
theorem translatedSpatialKernel_nonneg (d : ℕ) {r : ℝ} (hr : 0 < r) (x y : Torus d) :
    0 ≤ translatedSpatialKernel d r x y :=
  periodizedSpatialKernel_nonneg d hr (y - x)

/-- Reflection symmetry gives symmetry in the center and integration point. -/
theorem translatedSpatialKernel_symmetric (d : ℕ) (r : ℝ) (x y : Torus d) :
    translatedSpatialKernel d r x y = translatedSpatialKernel d r y x := by
  unfold translatedSpatialKernel
  rw [← neg_sub x y, periodizedSpatialKernel_even]

/-- Each actual translated kernel is integrable before its mass is evaluated. -/
theorem translatedSpatialKernel_integrable (d : ℕ) {r : ℝ} (hr : 0 < r) (x : Torus d) :
    Integrable (translatedSpatialKernel d r x) (torusVolume d) := by
  have hc : Continuous (translatedSpatialKernel d r x) := by
    unfold translatedSpatialKernel
    exact (periodizedSpatialKernel_continuous d hr).comp (continuous_id.sub continuous_const)
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

/-- Haar translation preserves the normalized spatial mass at every center. -/
theorem translatedSpatialKernel_integral (d : ℕ) {r : ℝ} (hr : 0 < r) (x : Torus d) :
    (∫ y : Torus d, translatedSpatialKernel d r x y ∂torusVolume d) = 1 := by
  have hmp := measurePreserving_torusTranslate (-x)
  have hm : AEStronglyMeasurable (periodizedSpatialKernel d r)
      (Measure.map (fun y : Torus d => -x + y) (torusVolume d)) := by
    rw [hmp.map_eq]
    exact (periodizedSpatialKernel_integrable d hr).aestronglyMeasurable
  calc
    _ = ∫ y : Torus d, periodizedSpatialKernel d r (-x + y) ∂torusVolume d := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        unfold translatedSpatialKernel
        rw [sub_eq_add_neg, add_comm])
    _ = ∫ y : Torus d, periodizedSpatialKernel d r y
        ∂Measure.map (fun y : Torus d => -x + y) (torusVolume d) :=
      (integral_map hmp.measurable.aemeasurable hm).symm
    _ = ∫ y : Torus d, periodizedSpatialKernel d r y ∂torusVolume d := by rw [hmp.map_eq]
    _ = 1 := periodizedSpatialKernel_integral d hr

/-- A common translation of both torus arguments leaves the same kernel unchanged. -/
theorem translatedSpatialKernel_translate (d : ℕ) (r : ℝ) (x y z : Torus d) :
    translatedSpatialKernel d r (z + x) (z + y) = translatedSpatialKernel d r x y := by
  unfold translatedSpatialKernel
  congr 1
  abel

end AdmissibleEuler

module

public import AdmissibleEuler.TorusEnergy
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The actual smooth kernel for variable-scale smoothing

Source Lemma 3 fixes a nonnegative smooth kernel supported compactly inside
`(0,1) × ball 0 1`, invariant under spatial reflection, with integral one.
We construct it from the product of two normalized smooth bump functions.
The time bump is centered at `1/2`, with inner and outer radii `1/8` and
`1/4`; the spatial bump is centered at zero with radii `1/4` and `1/2`.

The normalization uses actual Lebesgue measures on real time and the
Euclidean spatial vector space. Both integrability and the source iterated
normalization are proved. No variable-scale convolution identity or estimate
is asserted by this construction.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Metric
open scoped ContDiff

/-- A fixed time bump strictly inside the source interval `(0,1)`. -/
def smoothingTimeBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- A fixed spatially even bump strictly inside the Euclidean unit ball. -/
def smoothingSpatialBump (d : ℕ) : ContDiffBump (0 : SpatialVector d) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The actual normalized product kernel used for the smoothing construction. -/
def smoothingKernel (d : ℕ) (p : ℝ × SpatialVector d) : ℝ :=
  smoothingTimeBump.normed volume p.1 * (smoothingSpatialBump d).normed volume p.2

/-- The kernel is jointly smooth in its time and spatial variables. -/
theorem smoothingKernel_contDiff (d : ℕ) : ContDiff ℝ ∞ (smoothingKernel d) := by
  exact (smoothingTimeBump.contDiff_normed.comp contDiff_fst).mul
    ((smoothingSpatialBump d).contDiff_normed.comp contDiff_snd)

/-- The same normalized kernel is nonnegative everywhere. -/
theorem smoothingKernel_nonneg (d : ℕ) (p : ℝ × SpatialVector d) :
    0 ≤ smoothingKernel d p :=
  mul_nonneg (smoothingTimeBump.nonneg_normed p.1)
    ((smoothingSpatialBump d).nonneg_normed p.2)

/-- Reflection in the spatial variable leaves the same kernel unchanged. -/
theorem smoothingKernel_spatial_even (d : ℕ) (t : ℝ) (x : SpatialVector d) :
    smoothingKernel d (t, -x) = smoothingKernel d (t, x) := by
  unfold smoothingKernel
  rw [(smoothingSpatialBump d).normed_neg]

/-- An explicit closed rectangle contains the entire topological support,
with a positive margin from both the time and spatial source boundaries. -/
theorem smoothingKernel_tsupport_subset (d : ℕ) :
    tsupport (smoothingKernel d) ⊆
      Icc (1 / 4 : ℝ) (3 / 4 : ℝ) ×ˢ closedBall (0 : SpatialVector d) (1 / 2) := by
  apply closure_minimal ?_ (isClosed_Icc.prod isClosed_closedBall)
  intro p hp
  change smoothingTimeBump.normed volume p.1 *
    (smoothingSpatialBump d).normed volume p.2 ≠ 0 at hp
  have hparts := mul_ne_zero_iff.mp hp
  have ht : p.1 ∈ tsupport (smoothingTimeBump.normed (volume : Measure ℝ)) :=
    subset_tsupport _ hparts.1
  have hx : p.2 ∈ tsupport
      ((smoothingSpatialBump d).normed (volume : Measure (SpatialVector d))) :=
    subset_tsupport _ hparts.2
  rw [smoothingTimeBump.tsupport_normed_eq] at ht
  rw [(smoothingSpatialBump d).tsupport_normed_eq] at hx
  change dist p.1 (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) at ht
  rw [Real.dist_eq] at ht
  have htime := abs_le.mp ht
  refine ⟨⟨?_, ?_⟩, hx⟩ <;> linarith [htime.1, htime.2]

/-- The kernel's support is compact in the actual Euclidean product topology. -/
theorem smoothingKernel_hasCompactSupport (d : ℕ) : HasCompactSupport (smoothingKernel d) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc : IsCompact (Icc (1 / 4 : ℝ) (3 / 4 : ℝ))).prod
      (isCompact_closedBall (0 : SpatialVector d) (1 / 2)))
  exact (subset_tsupport _).trans (smoothingKernel_tsupport_subset d)

/-- The topological support lies strictly within the source kernel domain. -/
theorem smoothingKernel_tsupport_inside (d : ℕ) :
    tsupport (smoothingKernel d) ⊆ Ioo (0 : ℝ) 1 ×ˢ ball (0 : SpatialVector d) 1 := by
  intro p hp
  obtain ⟨ht, hx⟩ := smoothingKernel_tsupport_subset d hp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith [ht.1]
  · linarith [ht.2]
  · exact Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by norm_num))

/-- Integrability is established for the same product Lebesgue measure
before its normalized integral is evaluated. -/
theorem smoothingKernel_integrable (d : ℕ) :
    Integrable (smoothingKernel d)
      ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) :=
  smoothingTimeBump.integrable_normed.mul_prod
    (smoothingSpatialBump d).integrable_normed

/-- The actual product Lebesgue integral of the kernel equals one. -/
theorem smoothingKernel_integral (d : ℕ) :
    (∫ p, smoothingKernel d p
      ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d)))) = 1 := by
  unfold smoothingKernel
  rw [integral_prod_mul, smoothingTimeBump.integral_normed,
    (smoothingSpatialBump d).integral_normed, one_mul]

/-- The source iterated normalization holds on `(0,1) × ball 0 1` itself,
with the same kernel and the actual unweighted time and spatial volumes. -/
theorem smoothingKernel_source_integral (d : ℕ) :
    (∫ t in Ioo (0 : ℝ) 1, ∫ x in ball (0 : SpatialVector d) 1,
      smoothingKernel d (t, x)) = 1 := by
  let s : Set ℝ := Ioo 0 1
  let b : Set (SpatialVector d) := ball 0 1
  have hI : Integrable (smoothingKernel d)
      (((volume : Measure ℝ).restrict s).prod
        ((volume : Measure (SpatialVector d)).restrict b)) := by
    rw [Measure.prod_restrict]
    exact (smoothingKernel_integrable d).integrableOn
  have hzero (p : ℝ × SpatialVector d) (hp : p ∉ s ×ˢ b) : smoothingKernel d p = 0 := by
    by_contra hne
    exact hp (smoothingKernel_tsupport_inside d (subset_tsupport _ hne))
  calc
    _ = ∫ p, smoothingKernel d p
        ∂(((volume : Measure ℝ).restrict s).prod
          ((volume : Measure (SpatialVector d)).restrict b)) :=
      (integral_prod _ hI).symm
    _ = ∫ p in s ×ˢ b, smoothingKernel d p
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := by
      rw [Measure.prod_restrict]
    _ = ∫ p, smoothingKernel d p
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    _ = 1 := smoothingKernel_integral d

end AdmissibleEuler

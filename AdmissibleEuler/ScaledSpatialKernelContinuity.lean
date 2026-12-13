module

public import AdmissibleEuler.ScaledSpatialKernel
public import AdmissibleEuler.MeasurePairing
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.Linarith

/-!
# Joint positive-radius continuity of the actual smoothing kernel

The scaled Euclidean kernel varies continuously with its positive radius
and spatial argument. Near any radius `r`, the radii are bounded above by
`r + 1`; the actual support bound therefore puts every nearby kernel in one
fixed compact spatial ball. Its lattice translates are locally finite.
Thus the parameter-dependent periodization is an actual finite sum on each
joint neighborhood.

Continuity on the torus follows through the product open quotient map. No
continuity of `torusRepresentative` is used. Currying the translated kernel
gives continuity into the continuous torus tests with their uniform norm.
Consequently, pairing with any fixed finite signed measure is continuous,
including singular measures. This module does not yet integrate a varying
moment family over time or identify a pointwise velocity representative.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Metric Function Filter TorusPeriodization
open scoped BigOperators Topology ContDiff

/-- The exact scaled bump is jointly continuous for positive radius and
arbitrary Euclidean spatial argument. -/
theorem scaledSpatialKernel_positiveRadius_continuous (d : ℕ) :
    Continuous (fun p : Ioi (0 : ℝ) × SpatialVector d =>
      scaledSpatialKernel d (p.1 : ℝ) p.2) := by
  have hr : Continuous (fun p : Ioi (0 : ℝ) × SpatialVector d => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hri : Continuous (fun p : Ioi (0 : ℝ) × SpatialVector d => (p.1 : ℝ)⁻¹) :=
    hr.inv₀ (fun p => p.1.property.ne')
  have hcoef : Continuous (fun p : Ioi (0 : ℝ) × SpatialVector d => ((p.1 : ℝ) ^ d)⁻¹) :=
    (hr.pow d).inv₀ (fun p => pow_ne_zero d p.1.property.ne')
  have hscale : Continuous (fun p : Ioi (0 : ℝ) × SpatialVector d =>
      (p.1 : ℝ)⁻¹ • p.2) :=
    continuous_smul.comp (hri.prodMk continuous_snd)
  have hb : ContDiff ℝ ∞ ((smoothingSpatialBump d).normed (volume : Measure (SpatialVector d))) :=
    (smoothingSpatialBump d).contDiff_normed
  unfold scaledSpatialKernel
  exact hcoef.mul (hb.continuous.comp hscale)

private theorem scaledSpatialKernel_translated_support_locallyFinite (d : ℕ) :
    LocallyFinite (fun n : Fin d → ℤ => Function.support
      (fun p : Ioi (0 : ℝ) × SpatialVector d =>
        scaledSpatialKernel d (p.1 : ℝ) (p.2 + integerShift d n))) := by
  classical
  intro p
  let R : ℝ := (p.1 : ℝ) + 1
  let K : Set (SpatialVector d) := closedBall 0 (R / 2)
  let g : SpatialVector d → ℝ := fun x => if x ∈ K then 1 else 0
  have hK : IsCompact K := isCompact_closedBall (0 : SpatialVector d) (R / 2)
  have hg : HasCompactSupport g := by
    apply HasCompactSupport.intro hK
    intro x hx
    simp only [g, if_neg hx]
  obtain ⟨U, hU, hfinite⟩ := (TorusPeriodization.translated_support_locallyFinite hg) p.2
  refine ⟨{q : Ioi (0 : ℝ) × SpatialVector d | (q.1 : ℝ) < R} ∩ Prod.snd ⁻¹' U, ?_, ?_⟩
  · have hradCont : Continuous (fun q : Ioi (0 : ℝ) × SpatialVector d => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hrad : {q : Ioi (0 : ℝ) × SpatialVector d | (q.1 : ℝ) < R} ∈ 𝓝 p :=
      (isOpen_lt hradCont continuous_const).mem_nhds
        (by dsimp [R]; linarith)
    have hspace : Prod.snd ⁻¹' U ∈ 𝓝 p := (continuous_snd.tendsto p).eventually hU
    exact inter_mem hrad hspace
  · apply hfinite.subset
    rintro n ⟨q, hqf, hqV⟩
    change scaledSpatialKernel d (q.1 : ℝ) (q.2 + integerShift d n) ≠ 0 at hqf
    have hqR : (q.1 : ℝ) < R := hqV.1
    have hqU : q.2 ∈ U := hqV.2
    have hb : q.2 + integerShift d n ∈ closedBall (0 : SpatialVector d) ((q.1 : ℝ) / 2) :=
      scaledSpatialKernel_tsupport_subset d q.1.property (subset_tsupport _ hqf)
    have hqK : q.2 + integerShift d n ∈ K :=
      closedBall_subset_closedBall (by linarith : (q.1 : ℝ) / 2 ≤ R / 2) hb
    refine ⟨q.2, ?_, hqU⟩
    change g (q.2 + integerShift d n) ≠ 0
    simp only [g, if_pos hqK, ne_eq, one_ne_zero, not_false_eq_true]

private theorem periodicSum_scaledSpatialKernel_positiveRadius_continuous (d : ℕ) :
    Continuous (fun p : Ioi (0 : ℝ) × SpatialVector d =>
      periodicSum (scaledSpatialKernel d (p.1 : ℝ)) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨s, heq⟩ := finsum_eventually_eq_sum
    (scaledSpatialKernel_translated_support_locallyFinite d) p
  have hsum : Continuous (fun q : Ioi (0 : ℝ) × SpatialVector d =>
      ∑ n ∈ s, scaledSpatialKernel d (q.1 : ℝ) (q.2 + integerShift d n)) :=
    continuous_finset_sum s (fun n _ =>
      (scaledSpatialKernel_positiveRadius_continuous d).comp
        (continuous_fst.prodMk (continuous_snd.add continuous_const)))
  change ContinuousAt (fun q : Ioi (0 : ℝ) × SpatialVector d =>
    ∑ᶠ n : Fin d → ℤ, scaledSpatialKernel d (q.1 : ℝ) (q.2 + integerShift d n)) p
  exact hsum.continuousAt.congr_of_eventuallyEq heq

/-- Joint radius-space continuity descends through the actual product
quotient, retaining all lattice translates at every positive radius. -/
theorem periodizedSpatialKernel_positiveRadius_continuous (d : ℕ) :
    Continuous (fun p : Ioi (0 : ℝ) × Torus d => periodizedSpatialKernel d (p.1 : ℝ) p.2) := by
  have hq : IsOpenQuotientMap
      (Prod.map (id : Ioi (0 : ℝ) → Ioi (0 : ℝ)) (torusProjection d)) :=
    IsOpenQuotientMap.id.prodMap (torusProjection_isOpenQuotientMap d)
  apply hq.continuous_comp_iff.mp
  change Continuous (fun p : Ioi (0 : ℝ) × SpatialVector d =>
    periodize (scaledSpatialKernel d (p.1 : ℝ)) (torusProjection d p.2))
  simpa only [periodize_projection] using
    periodicSum_scaledSpatialKernel_positiveRadius_continuous d

/-- The actual translated kernel is jointly continuous in positive radius,
center and integration point. -/
theorem translatedSpatialKernel_positiveRadius_continuous (d : ℕ) :
    Continuous (fun p : (Ioi (0 : ℝ) × Torus d) × Torus d =>
      translatedSpatialKernel d (p.1.1 : ℝ) p.1.2 p.2) := by
  have hargs : Continuous (fun p : (Ioi (0 : ℝ) × Torus d) × Torus d =>
      (p.1.1, p.2 - p.1.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.sub (continuous_snd.comp continuous_fst))
  unfold translatedSpatialKernel
  exact (periodizedSpatialKernel_positiveRadius_continuous d).comp hargs

/-- The same actual kernel, bundled as a continuous spatial test. -/
def translatedSpatialKernelMap (d : ℕ) (r : Ioi (0 : ℝ)) (x : Torus d) : C(Torus d, ℝ) where
  toFun := translatedSpatialKernel d (r : ℝ) x
  continuous_toFun := by
    unfold translatedSpatialKernel
    exact (periodizedSpatialKernel_continuous d r.property).comp
      (continuous_id.sub continuous_const)

/-- Bundling leaves the exact scalar test kernel unchanged. -/
theorem translatedSpatialKernelMap_apply (d : ℕ) (r : Ioi (0 : ℝ)) (x y : Torus d) :
    translatedSpatialKernelMap d r x y = translatedSpatialKernel d (r : ℝ) x y := rfl

/-- On the compact torus, joint kernel continuity gives continuity in the
uniform norm of the actual continuous test functions. -/
theorem translatedSpatialKernelMap_continuous (d : ℕ) :
    Continuous (fun p : Ioi (0 : ℝ) × Torus d => translatedSpatialKernelMap d p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Ioi (0 : ℝ) × Torus d) × Torus d =>
    translatedSpatialKernel d (p.1.1 : ℝ) p.1.2 p.2)
  exact translatedSpatialKernel_positiveRadius_continuous d

/-- Pairing the actual kernel with any fixed finite signed measure is
continuous in positive radius and center; singular measures are allowed. -/
theorem translatedSpatialKernel_signedIntegral_continuous {d : ℕ}
    (ν : SignedMeasure (Torus d)) :
    Continuous (fun p : Ioi (0 : ℝ) × Torus d =>
      ∫ᵛ y, translatedSpatialKernel d (p.1 : ℝ) p.2 y ∂•ν) := by
  have h := (signedMeasurePairing ν).continuous.comp (translatedSpatialKernelMap_continuous d)
  simpa only [Function.comp_def, signedMeasurePairing_apply, translatedSpatialKernelMap_apply] using h

end AdmissibleEuler

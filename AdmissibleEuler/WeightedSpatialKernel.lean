module

public import AdmissibleEuler.ScaledSpatialKernelContinuity
public import AdmissibleEuler.PeriodizationIntegral
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The actual vector-weighted spatial kernel

The source velocity correction contains the original Euclidean kernel
coordinate `z`. At physical spatial scale `r`, its kernel is exactly
`γ_r(q) = β_r(q) • (r⁻¹ • q)`. We periodize this entire vector-valued
function. Each lattice summand therefore retains its own `(q+n)/r`
coordinate; the factor is never replaced by a chosen torus difference.

For every positive radius, compact support gives genuine integrability
and a locally finite full lattice sum. Joint radius-space continuity
descends through the actual quotient map. Spatial oddness gives zero
Euclidean mass and hence zero torus mass without a small-radius or chart
restriction. The translated kernel is antisymmetric in its two torus
arguments and has zero integral in either argument.

The final continuous-test bundle is the actual vector kernel needed to
pair with an `L²` velocity in the corrected matrix moment. The matrix
pairing and its relation to the original Euclidean velocity average are
separate construction steps.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Metric Function Filter TorusPeriodization
open scoped BigOperators Topology ContDiff

/-- The exact spatially rescaled vector-weighted kernel, retaining the
original Euclidean coordinate before any lattice periodization. -/
def weightedSpatialKernel (d : ℕ) (r : ℝ) (q : SpatialVector d) : SpatialVector d :=
  scaledSpatialKernel d r q • (r⁻¹ • q)

/-- At fixed radius the actual Euclidean vector kernel is smooth. -/
theorem weightedSpatialKernel_contDiff (d : ℕ) (r : ℝ) :
    ContDiff ℝ ∞ (weightedSpatialKernel d r) :=
  (scaledSpatialKernel_contDiff d r).smul
    ((contDiff_id : ContDiff ℝ ∞ (fun q : SpatialVector d => q)).const_smul r⁻¹)

/-- The vector factor creates no support outside the scalar kernel. -/
theorem weightedSpatialKernel_hasCompactSupport (d : ℕ) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (weightedSpatialKernel d r) := by
  apply (scaledSpatialKernel_hasCompactSupport d hr).mono
  intro q hq hz
  apply hq
  change scaledSpatialKernel d r q = 0 at hz
  change scaledSpatialKernel d r q • (r⁻¹ • q) = 0
  rw [hz, zero_smul]

/-- The same Euclidean vector kernel is genuinely Bochner integrable. -/
theorem weightedSpatialKernel_integrable (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (weightedSpatialKernel d r) (volume : Measure (SpatialVector d)) :=
  (weightedSpatialKernel_contDiff d r).continuous.integrable_of_hasCompactSupport
    (weightedSpatialKernel_hasCompactSupport d hr)

/-- The even scalar bump and original coordinate give exact vector oddness. -/
theorem weightedSpatialKernel_odd (d : ℕ) (r : ℝ) (q : SpatialVector d) :
    weightedSpatialKernel d r (-q) = -weightedSpatialKernel d r q := by
  simp only [weightedSpatialKernel, scaledSpatialKernel_even, smul_neg]

/-- The actual vector kernel has zero Euclidean integral by reflection.
Its genuine integrability for positive radius is established separately. -/
theorem weightedSpatialKernel_integral_eq_zero (d : ℕ) (r : ℝ) :
    (∫ q : SpatialVector d, weightedSpatialKernel d r q) = 0 := by
  letI : (volume : Measure (SpatialVector d)).IsNegInvariant := by
    constructor
    change Measure.map (fun q : SpatialVector d => -q) volume = volume
    exact (LinearIsometryEquiv.neg ℝ (E := SpatialVector d)).measurePreserving.map_eq
  have hreflect := integral_neg_eq_self (weightedSpatialKernel d r)
    (volume : Measure (SpatialVector d))
  have heq : -(∫ q : SpatialVector d, weightedSpatialKernel d r q) =
      ∫ q : SpatialVector d, weightedSpatialKernel d r q := by
    simpa only [weightedSpatialKernel_odd, integral_neg] using hreflect
  letI : IsAddTorsionFree (SpatialVector d) := .of_isTorsionFree ℝ (SpatialVector d)
  exact self_eq_neg.mp heq.symm

/-- Positive radius and the actual Euclidean argument vary jointly
continuously, including the original inverse-radius vector factor. -/
theorem weightedSpatialKernel_positiveRadius_continuous (d : ℕ) :
    Continuous (fun p : Ioi (0 : ℝ) × SpatialVector d =>
      weightedSpatialKernel d (p.1 : ℝ) p.2) := by
  have hr : Continuous (fun p : Ioi (0 : ℝ) × SpatialVector d => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hri : Continuous (fun p : Ioi (0 : ℝ) × SpatialVector d => (p.1 : ℝ)⁻¹) :=
    hr.inv₀ (fun p => p.1.property.ne')
  exact (scaledSpatialKernel_positiveRadius_continuous d).smul
    (continuous_smul.comp (hri.prodMk continuous_snd))

private theorem weightedSpatialKernel_translated_support_locallyFinite (d : ℕ) :
    LocallyFinite (fun n : Fin d → ℤ => Function.support
      (fun p : Ioi (0 : ℝ) × SpatialVector d =>
        weightedSpatialKernel d (p.1 : ℝ) (p.2 + integerShift d n))) := by
  classical
  intro p
  let R : ℝ := (p.1 : ℝ) + 1
  let K : Set (SpatialVector d) := closedBall 0 (R / 2)
  let g : SpatialVector d → ℝ := fun q => if q ∈ K then 1 else 0
  have hK : IsCompact K := isCompact_closedBall (0 : SpatialVector d) (R / 2)
  have hg : HasCompactSupport g := by
    apply HasCompactSupport.intro hK
    intro q hq
    simp only [g, if_neg hq]
  obtain ⟨U, hU, hfinite⟩ := (TorusPeriodization.translated_support_locallyFinite hg) p.2
  refine ⟨{q : Ioi (0 : ℝ) × SpatialVector d | (q.1 : ℝ) < R} ∩ Prod.snd ⁻¹' U, ?_, ?_⟩
  · have hradCont : Continuous (fun q : Ioi (0 : ℝ) × SpatialVector d => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hrad : {q : Ioi (0 : ℝ) × SpatialVector d | (q.1 : ℝ) < R} ∈ 𝓝 p :=
      (isOpen_lt hradCont continuous_const).mem_nhds (by dsimp [R]; linarith)
    exact inter_mem hrad ((continuous_snd.tendsto p).eventually hU)
  · apply hfinite.subset
    rintro n ⟨q, hqf, hqV⟩
    change weightedSpatialKernel d (q.1 : ℝ) (q.2 + integerShift d n) ≠ 0 at hqf
    have hk : scaledSpatialKernel d (q.1 : ℝ) (q.2 + integerShift d n) ≠ 0 := by
      intro hz
      apply hqf
      simp only [weightedSpatialKernel, hz, zero_smul]
    have hb : q.2 + integerShift d n ∈ closedBall (0 : SpatialVector d) ((q.1 : ℝ) / 2) :=
      scaledSpatialKernel_tsupport_subset d q.1.property (subset_tsupport _ hk)
    have hqR : (q.1 : ℝ) < R := hqV.1
    have hqK : q.2 + integerShift d n ∈ K :=
      closedBall_subset_closedBall (by linarith : (q.1 : ℝ) / 2 ≤ R / 2) hb
    refine ⟨q.2, ?_, hqV.2⟩
    change g (q.2 + integerShift d n) ≠ 0
    simp only [g, if_pos hqK, ne_eq, one_ne_zero, not_false_eq_true]

private theorem periodicSum_weightedSpatialKernel_positiveRadius_continuous (d : ℕ) :
    Continuous (fun p : Ioi (0 : ℝ) × SpatialVector d =>
      periodicSum (weightedSpatialKernel d (p.1 : ℝ)) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨s, heq⟩ := finsum_eventually_eq_sum
    (weightedSpatialKernel_translated_support_locallyFinite d) p
  have hsum : Continuous (fun q : Ioi (0 : ℝ) × SpatialVector d =>
      ∑ n ∈ s, weightedSpatialKernel d (q.1 : ℝ) (q.2 + integerShift d n)) :=
    continuous_finsetSum s (fun n _ =>
      (weightedSpatialKernel_positiveRadius_continuous d).comp
        (continuous_fst.prodMk (continuous_snd.add continuous_const)))
  change ContinuousAt (fun q : Ioi (0 : ℝ) × SpatialVector d =>
    ∑ᶠ n : Fin d → ℤ, weightedSpatialKernel d (q.1 : ℝ) (q.2 + integerShift d n)) p
  exact hsum.continuousAt.congr_of_eventuallyEq heq

/-- Periodize the entire vector-weighted kernel, retaining every lattice
summand's original scaled coordinate. -/
def periodizedWeightedSpatialKernel (d : ℕ) (r : ℝ) : Torus d → SpatialVector d :=
  periodize (weightedSpatialKernel d r)

/-- The full vector periodization is jointly continuous for positive
radius and arbitrary torus position, without a chart-size restriction. -/
theorem periodizedWeightedSpatialKernel_positiveRadius_continuous (d : ℕ) :
    Continuous (fun p : Ioi (0 : ℝ) × Torus d =>
      periodizedWeightedSpatialKernel d (p.1 : ℝ) p.2) := by
  have hq : IsOpenQuotientMap
      (Prod.map (id : Ioi (0 : ℝ) → Ioi (0 : ℝ)) (torusProjection d)) :=
    IsOpenQuotientMap.id.prodMap (torusProjection_isOpenQuotientMap d)
  apply hq.continuous_comp_iff.mp
  change Continuous (fun p : Ioi (0 : ℝ) × SpatialVector d =>
    periodize (weightedSpatialKernel d (p.1 : ℝ)) (torusProjection d p.2))
  simpa only [periodize_projection] using
    periodicSum_weightedSpatialKernel_positiveRadius_continuous d

/-- The actual vector lattice sum is genuinely integrable on the torus. -/
theorem periodizedWeightedSpatialKernel_integrable (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (periodizedWeightedSpatialKernel d r) (torusVolume d) :=
  PeriodizationIntegral.integrable_periodize (weightedSpatialKernel_contDiff d r)
    (weightedSpatialKernel_hasCompactSupport d hr)

private theorem periodicSum_weightedSpatialKernel_odd (d : ℕ) (r : ℝ)
    (q : SpatialVector d) :
    periodicSum (weightedSpatialKernel d r) (-q) =
      -periodicSum (weightedSpatialKernel d r) q := by
  unfold periodicSum
  rw [← finsum_neg_distrib]
  refine finsum_eq_of_bijective (fun n : Fin d → ℤ => -n) (Equiv.neg _).bijective ?_
  intro n
  rw [map_neg]
  have heq : -q + integerShift d n = -(q + -integerShift d n) := by abel
  rw [heq, weightedSpatialKernel_odd]

/-- Negating the lattice index preserves exact oddness after descent to
the actual torus. -/
theorem periodizedWeightedSpatialKernel_odd (d : ℕ) (r : ℝ) (y : Torus d) :
    periodizedWeightedSpatialKernel d r (-y) = -periodizedWeightedSpatialKernel d r y := by
  unfold periodizedWeightedSpatialKernel
  calc
    periodize (weightedSpatialKernel d r) (-y) =
        periodicSum (weightedSpatialKernel d r) (-(torusRepresentative y)) := by
      rw [← periodize_projection, map_neg, torusProjection_representative]
    _ = -periodicSum (weightedSpatialKernel d r) (torusRepresentative y) :=
      periodicSum_weightedSpatialKernel_odd d r _
    _ = -periodize (weightedSpatialKernel d r) y := rfl

/-- Full-lattice integration transfers the genuine zero Euclidean vector
mass to the torus for every positive radius. -/
theorem periodizedWeightedSpatialKernel_integral_eq_zero (d : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ y : Torus d, periodizedWeightedSpatialKernel d r y ∂torusVolume d) = 0 := by
  unfold periodizedWeightedSpatialKernel
  rw [PeriodizationIntegral.integral_periodize_eq (weightedSpatialKernel_contDiff d r)
    (weightedSpatialKernel_hasCompactSupport d hr), weightedSpatialKernel_integral_eq_zero]

/-- The translated weighted vector kernel is evaluated at the torus
difference only after its complete Euclidean vector periodization. -/
def translatedWeightedSpatialKernel (d : ℕ) (r : ℝ) (x y : Torus d) : SpatialVector d :=
  periodizedWeightedSpatialKernel d r (y - x)

/-- Positive radius, center and integration point vary jointly
continuously for the same actual vector kernel. -/
theorem translatedWeightedSpatialKernel_positiveRadius_continuous (d : ℕ) :
    Continuous (fun p : (Ioi (0 : ℝ) × Torus d) × Torus d =>
      translatedWeightedSpatialKernel d (p.1.1 : ℝ) p.1.2 p.2) := by
  have hargs : Continuous (fun p : (Ioi (0 : ℝ) × Torus d) × Torus d =>
      (p.1.1, p.2 - p.1.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.sub (continuous_snd.comp continuous_fst))
  exact (periodizedWeightedSpatialKernel_positiveRadius_continuous d).comp hargs

/-- Exchanging center and integration point negates the actual vector
kernel; the retained lattice factors are essential to this identity. -/
theorem translatedWeightedSpatialKernel_antisymmetric (d : ℕ) (r : ℝ) (x y : Torus d) :
    translatedWeightedSpatialKernel d r x y = -translatedWeightedSpatialKernel d r y x := by
  unfold translatedWeightedSpatialKernel
  rw [← neg_sub x y, periodizedWeightedSpatialKernel_odd]

private theorem translatedWeightedSpatialKernel_continuous_right (d : ℕ)
    {r : ℝ} (hr : 0 < r) (x : Torus d) :
    Continuous (translatedWeightedSpatialKernel d r x) := by
  have hc : Continuous (periodizedWeightedSpatialKernel d r) :=
    (periodizedWeightedSpatialKernel_positiveRadius_continuous d).comp
      ((continuous_const : Continuous (fun _ : Torus d => (⟨r, hr⟩ : Ioi (0 : ℝ)))).prodMk
        continuous_id)
  exact hc.comp (continuous_id.sub continuous_const)

/-- At every center the actual translated vector field is genuinely
integrable before its zero integral is evaluated. -/
theorem translatedWeightedSpatialKernel_integrable (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : Torus d) :
    Integrable (translatedWeightedSpatialKernel d r x) (torusVolume d) :=
  integrableOn_univ.mp
    ((translatedWeightedSpatialKernel_continuous_right d hr x).continuousOn.integrableOn_compact
      isCompact_univ)

/-- Antisymmetry also supplies genuine Bochner integrability in the center
variable for every fixed integration point. -/
theorem translatedWeightedSpatialKernel_center_integrable (d : ℕ)
    {r : ℝ} (hr : 0 < r) (y : Torus d) :
    Integrable (fun x => translatedWeightedSpatialKernel d r x y) (torusVolume d) := by
  apply (translatedWeightedSpatialKernel_integrable d hr y).neg.congr
  exact Eventually.of_forall (fun x => (translatedWeightedSpatialKernel_antisymmetric d r x y).symm)

/-- Haar translation preserves the zero vector mass at every center. -/
theorem translatedWeightedSpatialKernel_integral_eq_zero (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : Torus d) :
    (∫ y : Torus d, translatedWeightedSpatialKernel d r x y ∂torusVolume d) = 0 := by
  have hmp := measurePreserving_torusTranslate (-x)
  have hm : AEStronglyMeasurable (periodizedWeightedSpatialKernel d r)
      (Measure.map (fun y : Torus d => -x + y) (torusVolume d)) := by
    rw [hmp.map_eq]
    exact (periodizedWeightedSpatialKernel_integrable d hr).aestronglyMeasurable
  calc
    _ = ∫ y : Torus d, periodizedWeightedSpatialKernel d r (-x + y) ∂torusVolume d := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by
        unfold translatedWeightedSpatialKernel
        rw [sub_eq_add_neg, add_comm])
    _ = ∫ y : Torus d, periodizedWeightedSpatialKernel d r y
        ∂Measure.map (fun y : Torus d => -x + y) (torusVolume d) :=
      (integral_map hmp.measurable.aemeasurable hm).symm
    _ = ∫ y : Torus d, periodizedWeightedSpatialKernel d r y ∂torusVolume d := by rw [hmp.map_eq]
    _ = 0 := periodizedWeightedSpatialKernel_integral_eq_zero d hr

/-- The center integral also vanishes, by genuine antisymmetry of the
same full-lattice kernel. -/
theorem translatedWeightedSpatialKernel_integral_center_eq_zero (d : ℕ)
    {r : ℝ} (hr : 0 < r) (y : Torus d) :
    (∫ x : Torus d, translatedWeightedSpatialKernel d r x y ∂torusVolume d) = 0 := by
  calc
    _ = ∫ x : Torus d, -translatedWeightedSpatialKernel d r y x ∂torusVolume d := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => translatedWeightedSpatialKernel_antisymmetric d r x y)
    _ = -(∫ x : Torus d, translatedWeightedSpatialKernel d r y x ∂torusVolume d) := integral_neg _
    _ = 0 := by rw [translatedWeightedSpatialKernel_integral_eq_zero d hr, neg_zero]

/-- A common translation of both torus arguments preserves the actual
full-lattice vector kernel. -/
theorem translatedWeightedSpatialKernel_translate (d : ℕ) (r : ℝ) (x y z : Torus d) :
    translatedWeightedSpatialKernel d r (z + x) (z + y) =
      translatedWeightedSpatialKernel d r x y := by
  unfold translatedWeightedSpatialKernel
  congr 1
  abel

/-- Bundle the same vector kernel as a continuous spatial test. -/
def translatedWeightedSpatialKernelMap (d : ℕ) (r : Ioi (0 : ℝ)) (x : Torus d) :
    C(Torus d, SpatialVector d) where
  toFun := translatedWeightedSpatialKernel d (r : ℝ) x
  continuous_toFun := by
    have hargs : Continuous (fun y : Torus d => ((r, x), y)) :=
      (continuous_const.prodMk continuous_id)
    have hc := (translatedWeightedSpatialKernel_positiveRadius_continuous d).comp hargs
    simpa only [Function.comp_def] using hc

/-- Bundling leaves every exact vector kernel value unchanged. -/
theorem translatedWeightedSpatialKernelMap_apply (d : ℕ) (r : Ioi (0 : ℝ))
    (x y : Torus d) :
    translatedWeightedSpatialKernelMap d r x y =
      translatedWeightedSpatialKernel d (r : ℝ) x y := rfl

/-- Joint continuity gives continuity in the uniform norm of the actual
continuous vector tests, ready for genuine `L²` velocity pairings. -/
theorem translatedWeightedSpatialKernelMap_continuous (d : ℕ) :
    Continuous (fun p : Ioi (0 : ℝ) × Torus d => translatedWeightedSpatialKernelMap d p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Ioi (0 : ℝ) × Torus d) × Torus d =>
    translatedWeightedSpatialKernel d (p.1.1 : ℝ) p.1.2 p.2)
  exact translatedWeightedSpatialKernel_positiveRadius_continuous d

end AdmissibleEuler

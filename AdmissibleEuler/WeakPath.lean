module

public import AdmissibleEuler.AllTimeBound
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Norm bounds and measurability of weakly continuous paths

Weak continuity into a complete real inner product space gives a uniform
norm bound on each compact set of times. The proof applies Banach-Steinhaus
to the continuous linear functionals `innerSL ℝ (u t)` and uses their exact
operator norms. It does not assume continuity in the norm topology.

For second-countable real inner product spaces, weak continuity also gives
strong measurability on the time subtype. The proof uses the lower
semicontinuity of the squared distance to each fixed vector, followed by the
description of the target Borel sigma algebra using open balls. On any
measurable set of times this yields almost-everywhere strong measurability
for the restricted measure, without constraining values outside that set.

These are abstract time-analysis lemmas for Definition 1. Completeness is
used only for the norm bound, and second countability only for the vector
measurability conclusions. Their application to the torus velocity spaces
uses the corresponding actual instances, not additional data hypotheses.
-/

public section

namespace AdmissibleEuler.WeakPath

open Set Filter MeasureTheory
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A weakly continuous path in a complete real inner product space is
uniformly norm bounded on a compact set of times. The bound is chosen
nonnegative even when the time set is empty. -/
theorem norm_bounded_of_weak_continuousOn_isCompact [CompleteSpace H]
    {u : ℝ → H} {s : Set ℝ} (hs : IsCompact s)
    (hu : ContinuousOn (fun t => toWeakSpace ℝ H (u t)) s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ s, ‖u t‖ ≤ C := by
  have hpair := AllTimeBound.pairings_continuousOn_of_weak_continuousOn hu
  obtain ⟨C, hC⟩ := banach_steinhaus
    (g := fun t : s => innerSL ℝ (u t)) (by
      intro y
      obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn (hpair y)
      refine ⟨M, fun t => ?_⟩
      simpa only [innerSL_apply_apply, real_inner_comm (u t)] using hM t t.property)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht
  have hnorm : ‖u t‖ ≤ C := by
    simpa only [innerSL_apply_norm] using hC (⟨t, ht⟩ : s)
  exact hnorm.trans (le_max_left _ _)

/-- The compact-time norm bound includes both endpoints of any closed real
interval. It remains valid for an empty interval. -/
theorem norm_bounded_on_Icc_of_weak_continuousOn [CompleteSpace H]
    {u : ℝ → H} {a b : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ H (u t)) (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ‖u t‖ ≤ C :=
  norm_bounded_of_weak_continuousOn_isCompact isCompact_Icc hu

/-- Half the squared distance to a fixed vector is measurable on the time
subtype. This step requires neither completeness nor separability. -/
theorem measurable_energy_sub_restrict_of_weak_continuousOn
    {u : ℝ → H} {s : Set ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ H (u t)) s) (y : H) :
    Measurable (fun t : s => (1 / 2 : ℝ) * ‖u t - y‖ ^ 2) := by
  have hpair : ∀ z : H, ContinuousOn (fun t => inner ℝ z (u t - y)) s := by
    intro z
    have hsub : ContinuousOn
        ((fun t : ℝ => inner ℝ z (u t)) - (fun _ : ℝ => inner ℝ z y)) s :=
      (AllTimeBound.pairings_continuousOn_of_weak_continuousOn hu z).sub
        (continuousOn_const : ContinuousOn (fun _ : ℝ => inner ℝ z y) s)
    have heq : ((fun t : ℝ => inner ℝ z (u t)) - (fun _ : ℝ => inner ℝ z y)) =
        (fun t : ℝ => inner ℝ z (u t - y)) := by
      funext t
      simp only [Pi.sub_apply, inner_sub_right]
    rw [heq] at hsub
    exact hsub
  have hlsc : LowerSemicontinuous (fun t : s => (1 / 2 : ℝ) * ‖u t - y‖ ^ 2) :=
    lowerSemicontinuous_restrict_iff.mpr
      (AllTimeBound.energy_lowerSemicontinuousOn_of_pairings hpair)
  exact hlsc.measurable

/-- Weak continuity gives Borel measurability into the actual norm topology
when the real inner product space is second countable. -/
theorem measurable_restrict_of_weak_continuousOn [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] {u : ℝ → H} {s : Set ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ H (u t)) s) :
    Measurable (fun t : s => u t) := by
  let B : Set (Set H) := {v | ∃ (y : H) (r : ℝ), 0 < r ∧ v = Metric.ball y r}
  have hB : TopologicalSpace.IsTopologicalBasis B := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨y, r, _hr, rfl⟩
      exact Metric.isOpen_ball
    · intro y v hyv hv
      obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds hyv)
      exact ⟨Metric.ball y r, ⟨y, r, hr, rfl⟩, Metric.mem_ball_self hr, hrv⟩
  have hBorel : ‹MeasurableSpace H› = MeasurableSpace.generateFrom B :=
    BorelSpace.measurable_eq.trans hB.borel_eq_generateFrom
  rw [hBorel]
  apply measurable_generateFrom
  rintro _ ⟨y, r, hr, rfl⟩
  have hpreimage : (fun t : s => u t) ⁻¹' Metric.ball y r =
      (fun t : s => (1 / 2 : ℝ) * ‖u t - y‖ ^ 2) ⁻¹' Iio ((1 / 2 : ℝ) * r ^ 2) := by
    ext t
    simp only [mem_preimage, Metric.mem_ball, mem_Iio, dist_eq_norm]
    constructor
    · intro h
      have hsq := (sq_lt_sq₀ (norm_nonneg (u t - y)) hr.le).mpr h
      linarith
    · intro h
      apply (sq_lt_sq₀ (norm_nonneg (u t - y)) hr.le).mp
      linarith
  rw [hpreimage]
  exact (measurable_energy_sub_restrict_of_weak_continuousOn hu y) measurableSet_Iio

/-- On the time subtype, a weakly continuous path into a second-countable
real inner product space is strongly measurable in the norm topology. -/
theorem stronglyMeasurable_restrict_of_weak_continuousOn
    [SecondCountableTopology H] {u : ℝ → H} {s : Set ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ H (u t)) s) :
    StronglyMeasurable (fun t : s => u t) := by
  borelize H
  exact (measurable_restrict_of_weak_continuousOn hu).stronglyMeasurable

/-- On any measurable time set, weak continuity supplies the actual
almost-everywhere strong measurability needed for integration against a
restricted measure. In particular this applies to `Ici 0` and `Icc 0 T`. -/
theorem aestronglyMeasurable_restrict_of_weak_continuousOn
    [SecondCountableTopology H] {u : ℝ → H} {s : Set ℝ} {μ : Measure ℝ}
    (hs : MeasurableSet s)
    (hu : ContinuousOn (fun t => toWeakSpace ℝ H (u t)) s) :
    AEStronglyMeasurable u (μ.restrict s) := by
  classical
  have hin : StronglyMeasurable (s.domRestrict (s.indicator u)) := by
    have heq : s.domRestrict (s.indicator u) = (fun t : s => u t) := by
      funext t
      exact indicator_of_mem t.property u
    rw [heq]
    exact stronglyMeasurable_restrict_of_weak_continuousOn hu
  have hout : StronglyMeasurable (sᶜ.domRestrict (s.indicator u)) := by
    have heq : sᶜ.domRestrict (s.indicator u) =
        (fun _ : (sᶜ : Set ℝ) => (0 : H)) := by
      funext t
      exact indicator_of_notMem t.property u
    rw [heq]
    exact stronglyMeasurable_const
  exact (aestronglyMeasurable_indicator_iff hs).mp
    (stronglyMeasurable_of_restrict_of_restrict_compl hs hin hout).aestronglyMeasurable

end AdmissibleEuler.WeakPath

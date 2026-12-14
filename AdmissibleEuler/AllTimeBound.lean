module

public import Mathlib

/-!
# From almost-everywhere energy bounds to bounds at every time

This module supplies the time-extension argument in Lemma `properties-sub`
(Lemma 2) of the reference manuscript. The measure on time is explicitly
Lebesgue measure restricted to a closed half-line, so its initial endpoint
is included in the conclusion.

For real inner product spaces, lower semicontinuity of half the squared norm
is derived from continuity of scalar pairings, and then from continuity into
mathlib's `WeakSpace`. No norm-continuity hypothesis is imposed.

These are abstract helpers. Applying them to the manuscript still requires
the actual subsolution and energy definitions and the almost-everywhere
energy estimate obtained from its positive matrix-valued defect.
-/

public section

namespace AdmissibleEuler.AllTimeBound

open Set Filter MeasureTheory
open scoped Topology

/-- A lower semicontinuous real function on a closed half-line inherits an
almost-everywhere upper bound at every point, including the initial endpoint.
The proof uses a positive-measure interval immediately to the right of any
putative violation; it does not discard the endpoint as a null set. -/
theorem le_of_ae_le_of_lowerSemicontinuousOn_Ici
    {f : ℝ → ℝ} {a C : ℝ}
    (hf : LowerSemicontinuousOn f (Ici a))
    (hae : ∀ᵐ t ∂volume.restrict (Ici a), f t ≤ C) :
    ∀ t ∈ Ici a, f t ≤ C := by
  intro t ht
  by_contra hbound
  have hCt : C < f t := lt_of_not_ge hbound
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hf t ht C hCt)
  have hsub : Ioo t (t + ε) ⊆ Ici a := by
    intro r hr
    exact le_trans ht (le_of_lt hr.1)
  have hmeasure : volume (Ioo t (t + ε)) ≠ 0 := by
    rw [Real.volume_Ioo, add_sub_cancel_left]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨r, hr, hfr⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmeasure
    (ae_restrict_of_ae_restrict_of_subset hsub hae)
  have hrball : r ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
    linarith [hr.2]
  exact (not_lt_of_ge hfr) (hball ⟨hrball, hsub hr⟩)

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Half the squared Hilbert norm is lower semicontinuous along a path whose
scalar pairings are continuous. Completeness is not needed for this argument.
The supporting affine functional at `u t` is controlled by
`0 ≤ ‖u t - u r‖²`. -/
theorem energy_lowerSemicontinuousOn_of_pairings
    {u : ℝ → H} {s : Set ℝ}
    (hu : ∀ y : H, ContinuousOn (fun t => inner ℝ y (u t)) s) :
    LowerSemicontinuousOn (fun t => (1 / 2 : ℝ) * ‖u t‖ ^ 2) s := by
  intro t ht b hb
  have hgap : b + (1 / 2 : ℝ) * ‖u t‖ ^ 2 < inner ℝ (u t) (u t) := by
    rw [real_inner_self_eq_norm_sq]
    linarith
  have hnear : ∀ᶠ r in 𝓝[s] t,
      b + (1 / 2 : ℝ) * ‖u t‖ ^ 2 < inner ℝ (u t) (u r) :=
    (hu (u t) t ht).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hgap)
  filter_upwards [hnear] with r hr
  have hsq := sq_nonneg ‖u t - u r‖
  rw [norm_sub_sq_real] at hsq
  nlinarith

/-- Continuity into the actual weak topology implies continuity of every
Hilbert pairing, by evaluation at the continuous linear functional
`innerSL ℝ y`. -/
theorem pairings_continuousOn_of_weak_continuousOn
    {u : ℝ → H} {s : Set ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ H (u t)) s) :
    ∀ y : H, ContinuousOn (fun t => inner ℝ y (u t)) s := by
  intro y
  have heval : Continuous
      (fun z : WeakSpace ℝ H => (innerSL ℝ y) ((toWeakSpace ℝ H).symm z)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ y)
  have hcomp := heval.comp_continuousOn hu
  change ContinuousOn
    (fun t => (innerSL ℝ y) ((toWeakSpace ℝ H).symm ((toWeakSpace ℝ H) (u t)))) s
    at hcomp
  simpa only [LinearEquiv.symm_apply_apply, innerSL_apply_apply] using hcomp

/-- The time-extension conclusion needed in Lemma 2: an actual weakly
continuous inner-product-space-valued path with an almost-everywhere kinetic
energy bound satisfies that bound at every nonnegative time, including zero.
The remaining subsolution-to-energy and spatial `L²` identifications are
separate obligations. -/
theorem energy_le_of_ae_le_of_weak_continuousOn_Ici
    {u : ℝ → H} {C : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ H (u t)) (Ici 0))
    (hae : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), (1 / 2 : ℝ) * ‖u t‖ ^ 2 ≤ C) :
    ∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) * ‖u t‖ ^ 2 ≤ C := by
  exact le_of_ae_le_of_lowerSemicontinuousOn_Ici
    (energy_lowerSemicontinuousOn_of_pairings
      (pairings_continuousOn_of_weak_continuousOn hu)) hae

end InnerProduct

end AdmissibleEuler.AllTimeBound

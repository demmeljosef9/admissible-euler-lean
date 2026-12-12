module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Sequences

/-!
# Sequential compactness of tight finite positive measures

This is a measure-extraction dependency for Lemma 1 (`existence-sub`). It
works with genuine `FiniteMeasure` objects and their usual weak topology:
convergence means convergence against every bounded continuous test function.

A bounded sequence of total masses has a convergent subsequence. If its
limit is zero, the finite measures converge to zero. Otherwise the masses
on a tail have a common positive lower bound. Normalization then preserves
tightness; probability-measure Prokhorov compactness gives a further
subsequence, and multiplication by the converging masses reconstructs the
finite-measure limit.

The underlying space is separable metric with its Borel measurable space.
Completeness is unnecessary for this forward implication, since tightness
is an explicit premise. The main theorem also covers an empty underlying
space. This module does not construct the Galerkin sequence, prove its
tightness, extract signed matrix moments, or disintegrate a space-time
measure into a time-dependent family.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Normalizing a tight family of finite measures preserves tightness when
their masses have a common strictly positive lower bound. -/
theorem isTightMeasureSet_normalize_of_mass_lowerBound
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [Nonempty X]
    (μ : ℕ → FiniteMeasure X)
    (hTight : IsTightMeasureSet (range (fun n => (μ n : Measure X))))
    {c : ℝ≥0} (hc : 0 < c) (hMass : ∀ n, c ≤ (μ n).mass) :
    IsTightMeasureSet (range (fun n => ((μ n).normalize : Measure X))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hεtop : ε = ∞
  · subst ε
    exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have hεnn : 0 < ε.toNNReal := ENNReal.toNNReal_pos hε.ne' hεtop
  have hδ : (0 : ℝ≥0∞) < (↑(c * ε.toNNReal) : ℝ≥0∞) :=
    ENNReal.coe_pos.mpr (mul_pos hc hεnn)
  obtain ⟨K, hK, hKmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
      (↑(c * ε.toNNReal)) hδ
  refine ⟨K, hK, ?_⟩
  rintro ν ⟨n, rfl⟩
  have hMassNe : (μ n).mass ≠ 0 := (lt_of_lt_of_le hc (hMass n)).ne'
  have hNonzero : μ n ≠ 0 := (μ n).mass_nonzero_iff.mp hMassNe
  have hSmall : μ n Kᶜ ≤ c * ε.toNNReal := by
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact hKmass _ ⟨n, rfl⟩
  have hNormalized : (μ n).normalize Kᶜ ≤ ε.toNNReal := by
    rw [(μ n).normalize_eq_of_nonzero hNonzero]
    calc
      (μ n).mass⁻¹ * μ n Kᶜ
          ≤ (μ n).mass⁻¹ * ((μ n).mass * ε.toNNReal) :=
        mul_le_mul_of_nonneg_left
          (hSmall.trans (mul_le_mul_of_nonneg_right (hMass n) zero_le)) zero_le
      _ = ε.toNNReal := by
        rw [← mul_assoc, inv_mul_cancel₀ hMassNe, one_mul]
  calc
    ((μ n).normalize : Measure X) Kᶜ = ↑((μ n).normalize Kᶜ) :=
      ((μ n).normalize.ennreal_coeFn_eq_coeFn_toMeasure Kᶜ).symm
    _ ≤ ↑ε.toNNReal := ENNReal.coe_le_coe.mpr hNormalized
    _ = ε := ENNReal.coe_toNNReal hεtop

/-- A tight sequence of genuine finite positive measures with uniformly
bounded total mass has a weakly convergent subsequence. The limiting mass
obeys the same bound, and the subsequence is indexed by a strictly
increasing map. No convergent subsequence or limiting measure is assumed.
-/
theorem exists_subsequence_tendsto_finiteMeasure
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] (μ : ℕ → FiniteMeasure X) (C : ℝ≥0)
    (hMass : ∀ n, (μ n).mass ≤ C)
    (hTight : IsTightMeasureSet (range (fun n => (μ n : Measure X)))) :
    ∃ ν : FiniteMeasure X, ν.mass ≤ C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  classical
  obtain ⟨m, hm, φ, hφ, hMassLimit⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) C)).tendsto_subseq
      (x := fun n => (μ n).mass) (fun n => ⟨zero_le, hMass n⟩)
  by_cases hmzero : m = 0
  · refine ⟨0, by simp, φ, hφ, ?_⟩
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    simpa only [Function.comp_def, hmzero] using hMassLimit
  have hmpos : 0 < m := bot_lt_iff_ne_bot.mpr hmzero
  let c : ℝ≥0 := m / 2
  have hc : 0 < c := half_pos hmpos
  have hcm : c < m := half_lt_self hmpos
  have hEventually : ∀ᶠ n in atTop, c < (μ (φ n)).mass :=
    hMassLimit.eventually (lt_mem_nhds hcm)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
  let τ : ℕ → ℕ := fun n => φ (n + N)
  have hShift : StrictMono (fun n : ℕ => n + N) :=
    fun _ _ hab => Nat.add_lt_add_right hab N
  have hτ : StrictMono τ := hφ.comp hShift
  have hLower : ∀ n, c ≤ (μ (τ n)).mass :=
    fun n => (hN (n + N) (Nat.le_add_left N n)).le
  have hTailMass : Tendsto (fun n => (μ (τ n)).mass) atTop (𝓝 m) :=
    hMassLimit.comp hShift.tendsto_atTop
  haveI : Nonempty X := by
    by_contra hX
    have hUniv : (Set.univ : Set X) = ∅ := by
      ext x
      exact (hX ⟨x⟩).elim
    have hzero : (μ (τ 0)).mass = 0 := by
      simp [FiniteMeasure.mass, FiniteMeasure.coeFn_def, hUniv]
    exact (lt_of_lt_of_le hc (hLower 0)).ne' hzero
  have hTailTight :
      IsTightMeasureSet (range (fun n => (μ (τ n) : Measure X))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hKmass⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight ε hε
    refine ⟨K, hK, ?_⟩
    rintro ν ⟨n, rfl⟩
    exact hKmass _ ⟨τ n, rfl⟩
  have hNormalizedTight :=
    isTightMeasureSet_normalize_of_mass_lowerBound
      (fun n => μ (τ n)) hTailTight hc hLower
  have hCompact :
      IsCompact (closure (range (fun n => (μ (τ n)).normalize))) := by
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hKmass⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        hNormalizedTight ε hε
    refine ⟨K, hK, ?_⟩
    rintro ν ⟨p, ⟨n, rfl⟩, rfl⟩
    exact hKmass _ ⟨n, rfl⟩
  obtain ⟨p, _, ψ, hψ, hProbabilityLimit⟩ := hCompact.tendsto_subseq
    (x := fun n => (μ (τ n)).normalize)
    (fun n => subset_closure (mem_range_self n))
  have hFiniteLimit :
      Tendsto (fun n => (μ (τ (ψ n))).normalize.toFiniteMeasure) atTop
        (𝓝 p.toFiniteMeasure) :=
    (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto p).comp hProbabilityLimit
  have hFinalMass : Tendsto (fun n => (μ (τ (ψ n))).mass) atTop (𝓝 m) :=
    hTailMass.comp hψ.tendsto_atTop
  have hReconstructedMass : (m • p.toFiniteMeasure).mass = m := by
    change (m • p.toFiniteMeasure) univ = m
    rw [FiniteMeasure.smul_apply]
    change m * p.toFiniteMeasure.mass = m
    rw [ProbabilityMeasure.mass_toFiniteMeasure, mul_one]
  refine ⟨m • p.toFiniteMeasure, ?_, τ ∘ ψ, hτ.comp hψ, ?_⟩
  · rw [hReconstructedMass]
    exact hm.2
  · have hLimit := hFinalMass.smul hFiniteLimit
    have hReconstruction :
        (fun n => (μ (τ (ψ n))).mass •
          (μ (τ (ψ n))).normalize.toFiniteMeasure) = μ ∘ (τ ∘ ψ) := by
      funext n
      exact (μ (τ (ψ n))).self_eq_mass_smul_normalize.symm
    rw [hReconstruction] at hLimit
    exact hLimit

end AdmissibleEuler

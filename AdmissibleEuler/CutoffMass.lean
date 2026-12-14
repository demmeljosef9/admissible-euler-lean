module

public import AdmissibleEuler.ChartVolume
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-!
# Smooth cutoffs retaining half of the weighted cell mass

For an open set with compact closure, a smooth function whose support is
exactly the set yields a sequence of compactly supported smooth cutoffs
inside it. A smooth scalar transition gives cutoffs equal to one eventually
at each point. Dominated convergence for the actual integrable nonnegative
weight then selects one cutoff retaining at least half the cell mass.

The second theorem specializes this construction to the exponential
space-time weight of source Lemma 4, equation `(chiest)`. No positive-volume
assumption is needed. The cutoff is selected before any wave frequency.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.CutoffMass

open Filter Function Set MeasureTheory
open scoped ContDiff Topology

/-- A relatively compact open cell admits one actual smooth cutoff whose
square retains at least half of any integrable nonnegative weight. -/
theorem exists_contDiff_cutoff_half_mass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (hs : IsOpen s) (hcompact : IsCompact (closure s))
    (μ : Measure E) (w : E → ℝ) (hw : IntegrableOn w s μ)
    (hw0 : ∀ᵐ x ∂μ.restrict s, 0 ≤ w x) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ s ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      IntegrableOn (fun x => w x * (χ x) ^ 2) s μ ∧
      (1 / 2 : ℝ) * (∫ x in s, w x ∂μ) ≤ ∫ x in s, w x * (χ x) ^ 2 ∂μ := by
  obtain ⟨f, hfsupport, hf, hfrange⟩ :=
    hs.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  let χ (n : ℕ) (x : E) := Real.smoothTransition (((n : ℝ) + 1) * f x - 1)
  have hχsmooth (n : ℕ) : ContDiff ℝ ∞ (χ n) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hf).sub contDiff_const)
  have hχrange (n : ℕ) (x : E) : 0 ≤ χ n x ∧ χ n x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχsupport (n : ℕ) : tsupport (χ n) ⊆ s := by
    have hclosed : IsClosed {x : E | (1 : ℝ) ≤ ((n : ℝ) + 1) * f x} :=
      isClosed_le continuous_const (continuous_const.mul hf.continuous)
    have hsupport : Function.support (χ n) ⊆
        {x : E | (1 : ℝ) ≤ ((n : ℝ) + 1) * f x} := by
      intro x hx
      change Real.smoothTransition (((n : ℝ) + 1) * f x - 1) ≠ 0 at hx
      by_contra hnot
      have harg : ((n : ℝ) + 1) * f x - 1 ≤ 0 := by
        change ¬ (1 : ℝ) ≤ ((n : ℝ) + 1) * f x at hnot
        linarith
      exact hx (Real.smoothTransition.zero_of_nonpos harg)
    have htsupport : tsupport (χ n) ⊆
        {x : E | (1 : ℝ) ≤ ((n : ℝ) + 1) * f x} :=
      hclosed.closure_subset_iff.mpr hsupport
    intro x hx
    have hlevel := htsupport hx
    change (1 : ℝ) ≤ ((n : ℝ) + 1) * f x at hlevel
    have hfx : f x ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hlevel
      norm_num at hlevel
    rw [← hfsupport]
    exact hfx
  have hχcompact (n : ℕ) : HasCompactSupport (χ n) :=
    hcompact.of_isClosed_subset isClosed_closure ((hχsupport n).trans subset_closure)
  have hχone (x : E) (hx : x ∈ s) : ∀ᶠ n : ℕ in atTop, χ n x = 1 := by
    have hfxne : f x ≠ 0 := by
      rw [← hfsupport] at hx
      exact hx
    have hfx : 0 < f x :=
      lt_of_le_of_ne (hfrange ⟨x, rfl⟩).1 (Ne.symm hfxne)
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / f x)
    have hMmul : 2 < (M : ℝ) * f x := (div_lt_iff₀ hfx).mp hM
    filter_upwards [eventually_ge_atTop M] with n hn
    have hcast : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_right hcast hfx.le
    apply Real.smoothTransition.one_of_one_le
    change (1 : ℝ) ≤ ((n : ℝ) + 1) * f x - 1
    nlinarith
  let F (n : ℕ) (x : E) := w x * (χ n x) ^ 2
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) (μ.restrict s) :=
    hw.aestronglyMeasurable.mul ((hχsmooth n).continuous.pow 2).aestronglyMeasurable
  have hFbound (n : ℕ) : ∀ᵐ x ∂μ.restrict s, ‖F n x‖ ≤ w x := by
    filter_upwards [hw0] with x hx
    have hsq : (χ n x) ^ 2 ≤ 1 := by
      simpa only [one_pow] using
        (sq_le_sq₀ (hχrange n x).1 zero_le_one).mpr (hχrange n x).2
    change ‖w x * (χ n x) ^ 2‖ ≤ w x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (sq_nonneg _))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq hx
  have hFint (n : ℕ) : Integrable (F n) (μ.restrict s) :=
    hw.mono' (hFmeas n) (hFbound n)
  have hpoint : ∀ᵐ x ∂μ.restrict s,
      Tendsto (fun n : ℕ => F n x) atTop (𝓝 (w x)) := by
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    have heq : (fun n : ℕ => F n x) =ᶠ[atTop] (fun _ => w x) := by
      filter_upwards [hχone x hx] with n hn
      simp only [F, hn, one_pow, mul_one]
    exact tendsto_const_nhds.congr' heq.symm
  have hlimit : Tendsto (fun n : ℕ => ∫ x in s, F n x ∂μ) atTop
      (𝓝 (∫ x in s, w x ∂μ)) :=
    tendsto_integral_of_dominated_convergence w hFmeas hw hFbound hpoint
  have hmass0 : 0 ≤ ∫ x in s, w x ∂μ := integral_nonneg_of_ae hw0
  by_cases hmass : (∫ x in s, w x ∂μ) = 0
  · refine ⟨χ 0, hχsmooth 0, hχcompact 0, hχsupport 0, hχrange 0, hFint 0, ?_⟩
    rw [hmass, mul_zero]
    apply integral_nonneg_of_ae
    filter_upwards [hw0] with x hx
    exact mul_nonneg hx (sq_nonneg _)
  · have hpos : 0 < ∫ x in s, w x ∂μ := lt_of_le_of_ne hmass0 (Ne.symm hmass)
    have hevent : ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) * (∫ x in s, w x ∂μ) < ∫ x in s, F n x ∂μ :=
      hlimit.eventually (lt_mem_nhds (by linarith))
    obtain ⟨n, hn⟩ := hevent.exists
    exact ⟨χ n, hχsmooth n, hχcompact n, hχsupport n, hχrange n, hFint n, hn.le⟩

/-- The actual smooth source cutoff for the exponentially weighted
space-time cell in equation `(chiest)`, including zero-mass cells. -/
theorem exists_exp_weighted_cutoff_half_mass {d : ℕ}
    (s : Set (LocalizedStress.SpaceTime d)) (hs : IsOpen s)
    (hcompact : IsCompact (closure s)) :
    ∃ χ : LocalizedStress.SpaceTime d → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ s ∧
      (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) ∧
      IntegrableOn (fun p => Real.exp (-p.1) * (χ p) ^ 2) s volume ∧
      (1 / 2 : ℝ) * (∫ p in s, Real.exp (-p.1)) ≤
        ∫ p in s, Real.exp (-p.1) * (χ p) ^ 2 := by
  have hweight : Continuous (fun p : LocalizedStress.SpaceTime d => Real.exp (-p.1)) := by
    fun_prop
  have hw : IntegrableOn (fun p : LocalizedStress.SpaceTime d => Real.exp (-p.1)) s volume :=
    (hweight.continuousOn.integrableOn_compact hcompact).mono_set subset_closure
  exact exists_contDiff_cutoff_half_mass s hs hcompact volume
    (fun p => Real.exp (-p.1)) hw (Eventually.of_forall fun p => (Real.exp_pos _).le)

end AdmissibleEuler.CutoffMass

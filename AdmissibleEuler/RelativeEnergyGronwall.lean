module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The scalar integral implication for relative energy

A continuous nonnegative function on `[0,T]` which is bounded above by a
nonnegative constant times its own integral from zero must vanish there.
Only its integral primitive is differentiated. The derivative follows from
the fundamental theorem of calculus, and the zero-initial-value form of
mathlib's Gronwall inequality applies to that primitive.

An internal continuous clamped extension handles the endpoints without
requiring any assumption on the function outside `[0,T]`. Its primitive
agrees with the original interval integral throughout that same interval.

This is scalar analytic groundwork for source Theorem 2. It neither proves
the relative-energy estimate for Euler solutions nor assumes a derivative
of the kinetic energy of a weak solution.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set
open scoped Interval

/-- The integral form of the zero-initial-value Gronwall argument on a
closed nonnegative time interval. No differentiability of `F` is assumed;
the proof differentiates its actual integral primitive. -/
theorem eq_zero_of_nonneg_le_const_mul_integral
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (0 : ℝ) T))
    (hFnonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ F t)
    (hFbound : ∀ t ∈ Icc (0 : ℝ) T,
      F t ≤ C * ∫ s in (0 : ℝ)..t, F s) :
    ∀ t ∈ Icc (0 : ℝ) T, F t = 0 := by
  let f : ℝ → ℝ := fun t => F (max 0 (min t T))
  have hmem (t : ℝ) : max 0 (min t T) ∈ Icc (0 : ℝ) T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hf : Continuous f :=
    hF.comp_continuous
      (continuous_const.max (continuous_id.min continuous_const)) hmem
  have hf_eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : f t = F t := by
    dsimp only [f]
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have hfnonneg (t : ℝ) : 0 ≤ f t := hFnonneg _ (hmem t)
  let G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f s
  have hG_eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      G t = ∫ s in (0 : ℝ)..t, F s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hf_eq s ⟨hs.1, hs.2.trans ht.2⟩
  have hGnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ G t :=
    intervalIntegral.integral_nonneg_of_forall ht hfnonneg
  have hGderiv (t : ℝ) : HasDerivAt G (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.aestronglyMeasurable (μ := volume)).stronglyMeasurableAtFilter
      hf.continuousAt
  have hGcont : Continuous G :=
    continuous_iff_continuousAt.mpr fun t => (hGderiv t).continuousAt
  have hGinitial : G 0 = 0 := by simp only [G, intervalIntegral.integral_same]
  have hGbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) :
      ‖f t‖ ≤ C * ‖G t‖ := by
    rw [Real.norm_of_nonneg (hfnonneg t), Real.norm_of_nonneg (hGnonneg t ht.1),
      hf_eq t ⟨ht.1, ht.2.le⟩, hG_eq t ⟨ht.1, ht.2.le⟩]
    exact hFbound t ⟨ht.1, ht.2.le⟩
  have hGzero : ∀ t ∈ Icc (0 : ℝ) T, G t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hGcont.continuousOn (fun t _ => (hGderiv t).hasDerivWithinAt)
      hGinitial hGbound
  intro t ht
  apply le_antisymm ?_ (hFnonneg t ht)
  calc
    F t ≤ C * G t := by rw [hG_eq t ht]; exact hFbound t ht
    _ ≤ C * 0 := mul_le_mul_of_nonneg_left (hGzero t ht).le hC
    _ = 0 := mul_zero C

end AdmissibleEuler

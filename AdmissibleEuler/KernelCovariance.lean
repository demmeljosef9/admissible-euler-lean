module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar covariance with an actual bounded vector-kernel component

The spatial smoothing covariance can be proved without dividing by the
nonnegative scalar kernel. A scalar component g of the weighted vector
kernel satisfies |g| ≤ k N and has zero integral. Apply the pointwise
quadratic inequality to u minus its k-weighted mean and integrate.

This module isolates that genuine integral argument. Its integrability,
normalization and vector-kernel bound inputs must be supplied by the actual
spatial regularization before it proves a source covariance assertion.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.KernelCovariance

open MeasureTheory Filter

private theorem scalar_young {k g N : ℝ} (hk : 0 ≤ k) (hN : 0 ≤ N)
    (hg : |g| ≤ k * N) (h f : ℝ) :
    2 * h * g * f ≤ k * f ^ 2 + h ^ 2 * k * N ^ 2 := by
  by_cases hk0 : k = 0
  · have hg0 : g = 0 := by
      apply abs_eq_zero.mp
      apply le_antisymm _ (abs_nonneg g)
      simpa only [hk0, zero_mul] using hg
    simp only [hk0, hg0, mul_zero, zero_mul, zero_add, le_refl]
  · have hkp : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
    have hprod : 0 ≤ (k * N - |g|) * (k * N + |g|) :=
      mul_nonneg (sub_nonneg.mpr hg) (add_nonneg (mul_nonneg hk hN) (abs_nonneg g))
    have habs : |g| ^ 2 = g ^ 2 := sq_abs g
    have hg2 : g ^ 2 ≤ k ^ 2 * N ^ 2 := by nlinarith
    have hmul := mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hg2)
    have hs := sq_nonneg (k * f - h * g)
    apply (mul_le_mul_iff_of_pos_left hkp).mp
    nlinarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem centered_sq_integrable (k u : X → ℝ)
    (hk : Integrable k μ) (hku : Integrable (fun x => k x * u x) μ)
    (hku2 : Integrable (fun x => k x * u x ^ 2) μ) (m : ℝ) :
    Integrable (fun x => k x * (u x - m) ^ 2) μ := by
  apply ((hku2.sub (hku.const_mul (2 * m))).add (hk.const_mul (m ^ 2))).congr
  apply Eventually.of_forall
  intro x
  change k x * u x ^ 2 - 2 * m * (k x * u x) + m ^ 2 * k x =
    k x * (u x - m) ^ 2
  ring

private theorem centered_sq_integral (k u : X → ℝ)
    (hk : Integrable k μ) (hku : Integrable (fun x => k x * u x) μ)
    (hku2 : Integrable (fun x => k x * u x ^ 2) μ)
    (hmass : (∫ x, k x ∂μ) = 1) :
    (∫ x, k x * (u x - ∫ y, k y * u y ∂μ) ^ 2 ∂μ) =
      (∫ x, k x * u x ^ 2 ∂μ) - (∫ x, k x * u x ∂μ) ^ 2 := by
  let m := ∫ x, k x * u x ∂μ
  calc
    _ = ∫ x, k x * u x ^ 2 - 2 * m * (k x * u x) + m ^ 2 * k x ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only [m]
      ring
    _ = _ := by
      have hsub : Integrable (fun x => k x * u x ^ 2 - 2 * m * (k x * u x)) μ :=
        hku2.sub (hku.const_mul (2 * m))
      rw [integral_add hsub (hk.const_mul (m ^ 2)),
        integral_sub hku2 (hku.const_mul (2 * m)), integral_const_mul,
        integral_const_mul, hmass]
      dsimp only [m]
      ring

/-- Normalized nonnegative k and a zero-mass component g with |g|≤kN
give the exact scalar covariance inequality. Every integral split is
preceded by the displayed genuine integrability hypotheses. -/
theorem integrated_covariance_nonneg (k g u : X → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hk0 : ∀ x, 0 ≤ k x) (hgBound : ∀ x, |g x| ≤ k x * N)
    (hk : Integrable k μ) (hg : Integrable g μ)
    (hku : Integrable (fun x => k x * u x) μ)
    (hku2 : Integrable (fun x => k x * u x ^ 2) μ)
    (hgu : Integrable (fun x => g x * u x) μ)
    (hmass : (∫ x, k x ∂μ) = 1) (hzero : (∫ x, g x ∂μ) = 0) (h : ℝ) :
    0 ≤ (∫ x, k x * u x ^ 2 ∂μ) - 2 * h * (∫ x, g x * u x ∂μ) +
      h ^ 2 * N ^ 2 - (∫ x, k x * u x ∂μ) ^ 2 := by
  let m := ∫ x, k x * u x ∂μ
  have hcenter := centered_sq_integrable k u hk hku hku2 m
  have hcross : Integrable (fun x => g x * (u x - m)) μ := by
    apply (hgu.sub (hg.const_mul m)).congr
    apply Eventually.of_forall
    intro x
    change g x * u x - m * g x = g x * (u x - m)
    ring
  have hcrossEq : (∫ x, g x * (u x - m) ∂μ) = ∫ x, g x * u x ∂μ := by
    calc
      _ = ∫ x, g x * u x - m * g x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by ring)
      _ = _ := by
        rw [integral_sub hgu (hg.const_mul m), integral_const_mul, hzero,
          mul_zero, sub_zero]
  have hpos : 0 ≤ ∫ x, k x * (u x - m) ^ 2 - 2 * h * (g x * (u x - m)) +
      (h ^ 2 * N ^ 2) * k x ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ k x * (u x - m) ^ 2 - 2 * h * (g x * (u x - m)) +
      (h ^ 2 * N ^ 2) * k x
    have hb := scalar_young (hk0 x) hN (hgBound x) h (u x - m)
    nlinarith
  have hdiff : Integrable (fun x => k x * (u x - m) ^ 2 -
      2 * h * (g x * (u x - m))) μ := hcenter.sub (hcross.const_mul (2 * h))
  rw [integral_add hdiff
      (hk.const_mul (h ^ 2 * N ^ 2)),
    integral_sub hcenter (hcross.const_mul (2 * h)), integral_const_mul,
    integral_const_mul, hmass, hcrossEq,
    centered_sq_integral k u hk hku hku2 hmass] at hpos
  dsimp only [m] at hpos
  linarith

end AdmissibleEuler.KernelCovariance

module

public import AdmissibleEuler.AffineTimeChange
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponentially weighted affine averages of bounded energy

The scalar source path is measurable on the actual closed tail and has an
every-time bound `0 ≤ q ≤ B` there. Its positive affine time changes are
genuinely integrable against the exponential weight. The actual change of
variables gives the density `c⁻¹ exp(-a-(s-a)/c)` on that same tail.

For `c ≥ 1`, the slower exponential dominates the original exponential.
Its excess mass gives the stronger estimate
`I_c ≤ c⁻¹ I_1 + B (1-c⁻¹) exp(-a)`, and hence both the reciprocal-scale
error bound and the source bound `I_c ≤ I_1 + B (c-1) exp(-a)`.

The proof applies to every real activation time, in particular the source
case `a ≥ 0`. Boundedness is essential data: no bounded dilation operator
on unrestricted exponentially weighted L² is asserted. No pointwise
spatial representative or differentiation theorem is used.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.BoundedEnergyTimeAverage

open MeasureTheory Filter Set

private theorem exp_integrable (a : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ici a) :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_Ioi a)

private theorem exp_integral (a : ℝ) :
    (∫ s : ℝ in Ici a, Real.exp (-s)) = Real.exp (-a) := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi]

private theorem weighted_bounded_integrable (a B : ℝ) (q w : ℝ → ℝ)
    (hq : AEStronglyMeasurable q (volume.restrict (Ici a)))
    (hw : IntegrableOn w (Ici a))
    (hw0 : ∀ s ∈ Ici a, 0 ≤ w s)
    (hbound : ∀ s ∈ Ici a, 0 ≤ q s ∧ q s ≤ B) :
    IntegrableOn (fun s => w s * q s) (Ici a) := by
  apply (hw.mul_const B).mono' (hw.aestronglyMeasurable.mul hq)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  change ‖w s * q s‖ ≤ w s * B
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 s hs) (hbound s hs).1)]
  exact mul_le_mul_of_nonneg_left (hbound s hs).2 (hw0 s hs)

private theorem affine_mem_tail (a c : ℝ) (hc : 0 < c) {t : ℝ} (ht : t ∈ Ici a) :
    affineTimeChange a c t ∈ Ici a := by
  change a ≤ a + c * (t - a)
  exact le_add_of_nonneg_right (mul_nonneg hc.le (sub_nonneg.mpr ht))

private theorem inverse_exp_eq (a c s : ℝ) :
    Real.exp (-affineTimeChange a c⁻¹ s) = Real.exp (-a - (s - a) / c) := by
  congr 1
  unfold affineTimeChange
  rw [div_eq_mul_inv]
  ring

private theorem slow_exp_integrable (a c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun s => Real.exp (-affineTimeChange a c⁻¹ s)) (Ici a) :=
  (integrableOn_Ici_affineTimeChange_iff (fun s : ℝ => Real.exp (-s)) a
    (inv_pos.mpr hc)).mpr (exp_integrable a)

private theorem slow_exp_integral (a c : ℝ) (hc : 0 < c) :
    (∫ s in Ici a, Real.exp (-affineTimeChange a c⁻¹ s)) = c * Real.exp (-a) := by
  have h := integral_Ici_affineTimeChange (fun s : ℝ => Real.exp (-s)) a
    (inv_pos.mpr hc) (exp_integrable a)
  simpa only [inv_inv, smul_eq_mul, exp_integral a] using h

private theorem slow_weighted_integrable (q : ℝ → ℝ) (a c B : ℝ) (hc : 0 < c)
    (hq : AEStronglyMeasurable q (volume.restrict (Ici a)))
    (hbound : ∀ s ∈ Ici a, 0 ≤ q s ∧ q s ≤ B) :
    IntegrableOn (fun s => Real.exp (-affineTimeChange a c⁻¹ s) * q s) (Ici a) :=
  weighted_bounded_integrable a B q _ hq (slow_exp_integrable a c hc)
    (fun s _ => (Real.exp_pos _).le) hbound

private theorem integral_changeVariables_aux (q : ℝ → ℝ) (a c B : ℝ) (hc : 0 < c)
    (hq : AEStronglyMeasurable q (volume.restrict (Ici a)))
    (hbound : ∀ s ∈ Ici a, 0 ≤ q s ∧ q s ≤ B) :
    (∫ t in Ici a, Real.exp (-t) * q (affineTimeChange a c t)) =
      c⁻¹ * ∫ s in Ici a, Real.exp (-affineTimeChange a c⁻¹ s) * q s := by
  have hundo (t : ℝ) : affineTimeChange a c⁻¹ (affineTimeChange a c t) = t := by
    simpa only [inv_inv] using affineTimeChange_inv a (inv_ne_zero hc.ne') t
  have h := integral_Ici_affineTimeChange
    (fun s => Real.exp (-affineTimeChange a c⁻¹ s) * q s) a hc
    (slow_weighted_integrable q a c B hc hq hbound)
  simpa only [hundo, smul_eq_mul] using h

/-- Positive affine time changes of the bounded source path have genuinely
integrable exponentially weighted values on the same closed tail. -/
theorem integrable_exp_mul_affineTimeChange (q : ℝ → ℝ) (a c B : ℝ) (hc : 0 < c)
    (hq : AEStronglyMeasurable q (volume.restrict (Ici a)))
    (hbound : ∀ s ∈ Ici a, 0 ≤ q s ∧ q s ≤ B) :
    IntegrableOn (fun t => Real.exp (-t) * q (affineTimeChange a c t)) (Ici a) := by
  have hcomp : AEStronglyMeasurable (fun t => q (affineTimeChange a c t))
      (volume.restrict (Ici a)) := by
    simpa only [Function.comp_def] using
      hq.comp_quasiMeasurePreserving (quasiMeasurePreserving_affineTimeChange_Ici a hc)
  apply weighted_bounded_integrable a B _ _ hcomp (exp_integrable a)
    (fun t _ => (Real.exp_pos _).le)
  intro t ht
  exact hbound _ (affine_mem_tail a c hc ht)

/-- The transformed density is the actual reciprocal Jacobian times the
slower exponential, with integrability proved before changing variables. -/
theorem integral_changeVariables (q : ℝ → ℝ) (a c B : ℝ) (hc : 0 < c)
    (hq : AEStronglyMeasurable q (volume.restrict (Ici a)))
    (hbound : ∀ s ∈ Ici a, 0 ≤ q s ∧ q s ≤ B) :
    (∫ t in Ici a, Real.exp (-t) * q (affineTimeChange a c t)) =
      ∫ s in Ici a, (c⁻¹ * Real.exp (-a - (s - a) / c)) * q s := by
  calc
    _ = c⁻¹ * ∫ s in Ici a, Real.exp (-affineTimeChange a c⁻¹ s) * q s :=
      integral_changeVariables_aux q a c B hc hq hbound
    _ = ∫ s in Ici a, c⁻¹ * (Real.exp (-affineTimeChange a c⁻¹ s) * q s) :=
      (integral_const_mul _ _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with s
      rw [inverse_exp_eq]
      ring

/-- The bounded path's affine average is controlled by a convex combination
of its original weighted integral and the constant energy ceiling. -/
theorem integral_le_convex_bound (q : ℝ → ℝ) (a c B : ℝ) (hc : 1 ≤ c)
    (hq : AEStronglyMeasurable q (volume.restrict (Ici a)))
    (hbound : ∀ s ∈ Ici a, 0 ≤ q s ∧ q s ≤ B) :
    (∫ t in Ici a, Real.exp (-t) * q (affineTimeChange a c t)) ≤
      c⁻¹ * (∫ s in Ici a, Real.exp (-s) * q s) +
        B * (1 - c⁻¹) * Real.exp (-a) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hinv : c⁻¹ ≤ 1 := (inv_le_one₀ hc0).mpr hc
  have hfast := exp_integrable a
  have hslow := slow_exp_integrable a c hc0
  have hfastq := weighted_bounded_integrable a B q _ hq hfast
    (fun s _ => (Real.exp_pos _).le) hbound
  have hslowq := slow_weighted_integrable q a c B hc0 hq hbound
  have hweight (s : ℝ) (hs : s ∈ Ici a) :
      Real.exp (-s) ≤ Real.exp (-affineTimeChange a c⁻¹ s) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    have hmul := mul_le_mul_of_nonneg_right hinv (sub_nonneg.mpr hs)
    change a + c⁻¹ * (s - a) ≤ s
    linarith
  have hdiff :
      (∫ s in Ici a, Real.exp (-affineTimeChange a c⁻¹ s) * q s - Real.exp (-s) * q s) ≤
        ∫ s in Ici a, (Real.exp (-affineTimeChange a c⁻¹ s) - Real.exp (-s)) * B := by
    apply integral_mono_ae (hslowq.sub hfastq) ((hslow.sub hfast).mul_const B)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    change Real.exp (-affineTimeChange a c⁻¹ s) * q s - Real.exp (-s) * q s ≤
      (Real.exp (-affineTimeChange a c⁻¹ s) - Real.exp (-s)) * B
    calc
      _ = (Real.exp (-affineTimeChange a c⁻¹ s) - Real.exp (-s)) * q s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound s hs).2 (sub_nonneg.mpr (hweight s hs))
  rw [integral_sub hslowq hfastq, integral_mul_const, integral_sub hslow hfast,
    slow_exp_integral a c hc0, exp_integral a] at hdiff
  calc
    _ = c⁻¹ * ∫ s in Ici a, Real.exp (-affineTimeChange a c⁻¹ s) * q s :=
      integral_changeVariables_aux q a c B hc0 hq hbound
    _ ≤ c⁻¹ * ((∫ s in Ici a, Real.exp (-s) * q s) +
        (c * Real.exp (-a) - Real.exp (-a)) * B) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc0.le)
      linarith
    _ = _ := by
      field_simp [hc0.ne'] <;> ring

/-- Dropping the improvement on the original integral gives the sharper
uniform error `B (1-c⁻¹) exp(-a)`. -/
theorem integral_le_sharp_error (q : ℝ → ℝ) (a c B : ℝ) (hc : 1 ≤ c)
    (hq : AEStronglyMeasurable q (volume.restrict (Ici a)))
    (hbound : ∀ s ∈ Ici a, 0 ≤ q s ∧ q s ≤ B) :
    (∫ t in Ici a, Real.exp (-t) * q (affineTimeChange a c t)) ≤
      (∫ s in Ici a, Real.exp (-s) * q s) + B * (1 - c⁻¹) * Real.exp (-a) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hinv : c⁻¹ ≤ 1 := (inv_le_one₀ hc0).mpr hc
  have hbase : 0 ≤ ∫ s in Ici a, Real.exp (-s) * q s := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact mul_nonneg (Real.exp_pos _).le (hbound s hs).1
  have hscale : c⁻¹ * (∫ s in Ici a, Real.exp (-s) * q s) ≤
      ∫ s in Ici a, Real.exp (-s) * q s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv hbase
  have hconvex := integral_le_convex_bound q a c B hc hq hbound
  linarith

/-- The source bounded-energy error estimate under positive time dilation.
It concerns the actual affine source time and actual exponential integrals. -/
theorem integral_le_error (q : ℝ → ℝ) (a c B : ℝ) (hc : 1 ≤ c)
    (hq : AEStronglyMeasurable q (volume.restrict (Ici a)))
    (hbound : ∀ s ∈ Ici a, 0 ≤ q s ∧ q s ≤ B) :
    (∫ t in Ici a, Real.exp (-t) * q (affineTimeChange a c t)) ≤
      (∫ s in Ici a, Real.exp (-s) * q s) + B * (c - 1) * Real.exp (-a) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hB : 0 ≤ B := (hbound a le_rfl).1.trans (hbound a le_rfl).2
  have hfactor : 1 - c⁻¹ ≤ c - 1 := by
    calc
      1 - c⁻¹ = (c - 1) / c := by field_simp [hc0.ne'] <;> ring
      _ ≤ c - 1 := by
        apply (div_le_iff₀ hc0).mpr
        nlinarith [sq_nonneg (c - 1)]
  have herror : B * (1 - c⁻¹) * Real.exp (-a) ≤ B * (c - 1) * Real.exp (-a) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hB) (Real.exp_pos (-a)).le
  have hsharp := integral_le_sharp_error q a c B hc hq hbound
  linarith

end AdmissibleEuler.BoundedEnergyTimeAverage

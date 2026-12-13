module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring

/-!
# The actual affine time change in variable-scale smoothing

For fixed smoothing parameters, the source time is
`a + (1 + h * τ) * (t - a)`. A positive scale fixes the activation time
and carries its closed half-line onto itself. The pushforward of the
restricted Lebesgue measure has exactly the reciprocal Jacobian.

These are identities for the actual map and restricted measures, not
assumed change-of-variables rules. They transport arbitrary a.e.
properties and genuine integrability, and give the Bochner integral
formula needed before averaging the transformed weak equations.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set

/-- Positive scales expand or contract elapsed time about the fixed
activation time. In Lemma 3 the scale is `1 + h * τ`. -/
def affineTimeChange (a c t : ℝ) : ℝ := a + c * (t - a)

private theorem measurable_affineTimeChange (a c : ℝ) :
    Measurable (affineTimeChange a c) :=
  measurable_const.add (measurable_const.mul (measurable_id.sub_const a))

private theorem hasDerivAt_affine_generic {K : Type*} [NontriviallyNormedField K]
    (a c t : K) : HasDerivAt (fun x : K => a + c * (x - a)) c t := by
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id t).sub_const a).const_mul c).const_add a

/-- The genuine derivative of the source time is the scale itself. -/
theorem hasDerivAt_affineTimeChange (a c t : ℝ) :
    HasDerivAt (affineTimeChange a c) c t := by
  simpa only [affineTimeChange] using (hasDerivAt_affine_generic a c t :)

/-- Reciprocal scales give the exact inverse, retaining the activation
endpoint rather than deleting it as a null set. -/
theorem affineTimeChange_inv (a : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    affineTimeChange a c (affineTimeChange a c⁻¹ t) = t := by
  unfold affineTimeChange
  calc
    a + c * (a + c⁻¹ * (t - a) - a) = a + (c * c⁻¹) * (t - a) := by ring
    _ = t := by rw [mul_inv_cancel₀ hc]; ring

/-- A positive affine scale preserves the actual closed source tail. -/
theorem affineTimeChange_preimage_Ici (a : ℝ) {c : ℝ} (hc : 0 < c) :
    affineTimeChange a c ⁻¹' Ici a = Ici a := by
  ext t
  simp only [mem_preimage, mem_Ici, affineTimeChange, le_add_iff_nonneg_right,
    mul_nonneg_iff_of_pos_left hc, sub_nonneg]

/-- On the full real line the affine map rescales Lebesgue measure by its
positive reciprocal Jacobian. -/
theorem map_affineTimeChange_volume (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Measure.map (affineTimeChange a c) volume =
      ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
  have haddMeas : Measurable (fun t : ℝ => t + a) := measurable_id.add_const a
  have hmulMeas : Measurable (fun t : ℝ => c * t) := measurable_const.mul measurable_id
  have hsubMeas : Measurable (fun t : ℝ => t - a) := measurable_id.sub_const a
  have hsub : Measure.map (fun t : ℝ => t - a) volume = volume := by
    simpa only [sub_eq_add_neg] using
      map_add_right_eq_self (volume : Measure ℝ) (-a)
  have hscale : Measure.map (fun t : ℝ => c * t) volume =
      ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
    simpa only [smul_eq_mul, Module.finrank_self, pow_one,
      abs_of_pos (inv_pos.mpr hc)] using
      (Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne')
  calc
    _ = Measure.map (fun t : ℝ => t + a)
        (Measure.map (fun t : ℝ => c * t)
          (Measure.map (fun t : ℝ => t - a) volume)) := by
      rw [Measure.map_map haddMeas hmulMeas,
        Measure.map_map (haddMeas.comp hmulMeas) hsubMeas]
      congr 1
      funext t
      simp only [affineTimeChange, Function.comp_apply, add_comm]
    _ = _ := by
      rw [hsub, hscale, Measure.map_smul _ haddMeas.aemeasurable,
        map_add_right_eq_self]

/-- The same Jacobian holds on the actual closed tail beginning at the
activation time, because that tail is exactly its own preimage. -/
theorem map_affineTimeChange_Ici (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Measure.map (affineTimeChange a c) (volume.restrict (Ici a)) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Ici a) := by
  have h := Measure.restrict_map (μ := (volume : Measure ℝ))
    (measurable_affineTimeChange a c) (s := Ici a) measurableSet_Ici
  rw [map_affineTimeChange_volume a hc, affineTimeChange_preimage_Ici a hc,
    Measure.restrict_smul] at h
  exact h.symm

/-- Null exceptional times remain null under the affine substitution.
This applies to singular moment families through their scalar pairings. -/
theorem quasiMeasurePreserving_affineTimeChange_Ici (a : ℝ) {c : ℝ}
    (hc : 0 < c) :
    Measure.QuasiMeasurePreserving (affineTimeChange a c)
      (volume.restrict (Ici a)) (volume.restrict (Ici a)) := by
  refine ⟨measurable_affineTimeChange a c, ?_⟩
  rw [map_affineTimeChange_Ici a hc]
  exact Measure.smul_absolutelyContinuous

/-- Arbitrary a.e. assertions, without a separate measurability premise
on the predicate, are equivalent before and after the affine change. -/
theorem ae_affineTimeChange_Ici_iff (a : ℝ) {c : ℝ} (hc : 0 < c)
    (p : ℝ → Prop) :
    (∀ᵐ t ∂volume.restrict (Ici a), p (affineTimeChange a c t)) ↔
      ∀ᵐ t ∂volume.restrict (Ici a), p t := by
  constructor
  · intro hp
    have h := (quasiMeasurePreserving_affineTimeChange_Ici a (inv_pos.mpr hc)).ae hp
    filter_upwards [h] with t ht
    simpa only [affineTimeChange_inv a hc.ne' t] using ht
  · exact (quasiMeasurePreserving_affineTimeChange_Ici a hc).ae

section Integrals

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem integrableOn_Ici_affineTimeChange_of_integrable
    (f : ℝ → F) (a : ℝ) {c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Ici a)) :
    IntegrableOn (fun t => f (affineTimeChange a c t)) (Ici a) := by
  have hmap : Integrable f
      (Measure.map (affineTimeChange a c) (volume.restrict (Ici a))) := by
    rw [map_affineTimeChange_Ici a hc]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hmap.comp_measurable (measurable_affineTimeChange a c)

/-- Genuine Bochner integrability is equivalent under every positive
affine scale on the source half-line. -/
theorem integrableOn_Ici_affineTimeChange_iff (f : ℝ → F) (a : ℝ)
    {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t => f (affineTimeChange a c t)) (Ici a) ↔
      IntegrableOn f (Ici a) := by
  constructor
  · intro hf
    have h := integrableOn_Ici_affineTimeChange_of_integrable
      (fun t => f (affineTimeChange a c t)) a (inv_pos.mpr hc) hf
    simpa only [affineTimeChange_inv a hc.ne'] using h
  · exact integrableOn_Ici_affineTimeChange_of_integrable f a hc

/-- The actual closed-tail Bochner integral changes by the reciprocal
Jacobian. The integrability premise is proved separately before use. -/
theorem integral_Ici_affineTimeChange (f : ℝ → F) (a : ℝ) {c : ℝ}
    (hc : 0 < c) (hf : IntegrableOn f (Ici a)) :
    (∫ t in Ici a, f (affineTimeChange a c t)) =
      c⁻¹ • ∫ t in Ici a, f t := by
  have hfmap : AEStronglyMeasurable f
      (Measure.map (affineTimeChange a c) (volume.restrict (Ici a))) := by
    rw [map_affineTimeChange_Ici a hc]
    exact (hf.smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable
  calc
    _ = ∫ t, f t ∂Measure.map (affineTimeChange a c) (volume.restrict (Ici a)) :=
      (integral_map (measurable_affineTimeChange a c).aemeasurable hfmap).symm
    _ = _ := by
      rw [map_affineTimeChange_Ici a hc, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le)]

end Integrals

end AdmissibleEuler

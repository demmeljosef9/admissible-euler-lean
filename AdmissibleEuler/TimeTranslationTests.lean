module

public import AdmissibleEuler.SmoothTests
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

/-!
# Translating the actual source tests and time half-lines

Restarting a subsolution at time `a` tests its elapsed-time equation against
`φ(t+a,x)`. Joint smoothness, the upper cutoff and the genuine temporal
derivative are preserved. Divergence freedom is needed only at nonnegative
source times, so its translated version uses `a ≥ 0`.

Lebesgue translation carries the actual restricted measures on `[0,∞)`
and `[a,∞)` into each other. These identities provide a.e. and measurability
transport as well as both integral formulas, with integrability established
separately. The endpoint `a` is retained; no time-null representative is changed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set
open scoped ContDiff

section Tests

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Translation in time preserves joint smoothness of the actual lifted field. -/
theorem IsSmoothSpaceTime.timeTranslate {φ : ℝ → Torus d → F}
    (hφ : IsSmoothSpaceTime φ) (a : ℝ) :
    IsSmoothSpaceTime (fun t x => φ (t + a) x) := by
  exact ContDiff.comp₂ hφ (contDiff_fst.add contDiff_const) contDiff_snd

/-- An upper time cutoff remains an upper time cutoff after any translation.
The positive new cutoff does not restrict the value at time zero. -/
theorem HasUpperTimeCutoff.timeTranslate {φ : ℝ → Torus d → F}
    (hφ : HasUpperTimeCutoff φ) (a : ℝ) :
    HasUpperTimeCutoff (fun t x => φ (t + a) x) := by
  obtain ⟨T, _hT, hzero⟩ := hφ
  refine ⟨max (T - a) 0 + 1, ?_, ?_⟩
  · linarith [le_max_right (T - a) 0]
  · intro t ht x
    exact hzero (t + a) (by linarith [le_max_left (T - a) 0]) x

/-- The descended temporal derivative translates exactly, including the
initial endpoint of the restarted equation. -/
theorem timeDerivative_timeTranslate (φ : ℝ → Torus d → F)
    (hφ : IsSmoothSpaceTime φ) (a t : ℝ) (x : Torus d) :
    timeDerivative (fun s y => φ (s + a) y) t x = timeDerivative φ (t + a) x := by
  have h := (timeDerivative_hasDerivAt φ hφ (t + a) x).scomp t
    ((hasDerivAt_id t).add_const a)
  simpa only [timeDerivative, Function.comp_def, one_smul, id_eq] using h.deriv

end Tests

/-- Translation preserves the original smooth compact-time vector-test class. -/
theorem IsSmoothVectorTest.timeTranslate {d : ℕ}
    {φ : ℝ → Torus d → SpatialVector d} (hφ : IsSmoothVectorTest φ) (a : ℝ) :
    IsSmoothVectorTest (fun t x => φ (t + a) x) :=
  ⟨hφ.1.timeTranslate a, hφ.2.timeTranslate a⟩

/-- A nonnegative restart time preserves divergence freedom on the source
half-line; no divergence condition at negative original times is imposed. -/
theorem IsDivergenceFreeTest.timeTranslate {d : ℕ}
    {φ : ℝ → Torus d → SpatialVector d} (hφ : IsDivergenceFreeTest φ)
    {a : ℝ} (ha : 0 ≤ a) :
    IsDivergenceFreeTest (fun t x => φ (t + a) x) := by
  refine ⟨hφ.1.timeTranslate a, ?_⟩
  intro t ht x
  exact hφ.2 (t + a) (add_nonneg ht ha) x

private theorem measurePreserving_translate_halfLine (b a : ℝ) :
    MeasurePreserving (fun t : ℝ => t + a)
      (volume.restrict (Ici b)) (volume.restrict (Ici (b + a))) := by
  have hpre : (fun t : ℝ => t + a) ⁻¹' Ici (b + a) = Ici b := by
    ext t
    simp only [mem_preimage, mem_Ici, add_le_add_iff_right]
  refine ⟨measurable_id.add_const a, ?_⟩
  have h := Measure.restrict_map (μ := (volume : Measure ℝ))
    (measurable_id.add_const a) (s := Ici (b + a)) measurableSet_Ici
  simp only [id_eq] at h
  rw [map_add_right_eq_self, hpre] at h
  exact h.symm

/-- Elapsed time `t` maps measure-preservingly to the source time `t+a`,
with the actual closed half-line Lebesgue measures. -/
theorem measurePreserving_timeTranslate_Ici (a : ℝ) :
    MeasurePreserving (fun t : ℝ => t + a)
      (volume.restrict (Ici (0 : ℝ))) (volume.restrict (Ici a)) := by
  simpa only [zero_add] using measurePreserving_translate_halfLine 0 a

/-- Subtracting the restart time gives the inverse measure-preserving map.
This transports whole a.e. assertions and a.e. measurable functions. -/
theorem measurePreserving_timeSubtract_Ici (a : ℝ) :
    MeasurePreserving (fun t : ℝ => t - a)
      (volume.restrict (Ici a)) (volume.restrict (Ici (0 : ℝ))) := by
  simpa only [sub_eq_add_neg, add_neg_cancel] using
    measurePreserving_translate_halfLine a (-a)

section Integrals

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Integrability on the source time tail is equivalent to integrability
of its translate on elapsed nonnegative time. -/
theorem integrableOn_Ici_timeTranslate_iff (f : ℝ → F) (a : ℝ) :
    IntegrableOn (fun t => f (t + a)) (Ici (0 : ℝ)) ↔ IntegrableOn f (Ici a) := by
  constructor
  · intro hf
    have h := (measurePreserving_timeSubtract_Ici a).integrable_comp_of_integrable hf
    simpa only [IntegrableOn, Function.comp_def, sub_add_cancel] using h
  · intro hf
    exact (measurePreserving_timeTranslate_Ici a).integrable_comp_of_integrable hf

/-- Integrability of an elapsed-time field is preserved when it is placed
on the source tail beginning at the restart time. -/
theorem integrableOn_Ici_timeSubtract_iff (f : ℝ → F) (a : ℝ) :
    IntegrableOn (fun t => f (t - a)) (Ici a) ↔ IntegrableOn f (Ici (0 : ℝ)) := by
  constructor
  · intro hf
    have h := (measurePreserving_timeTranslate_Ici a).integrable_comp_of_integrable hf
    simpa only [IntegrableOn, Function.comp_def, add_sub_cancel_right] using h
  · intro hf
    exact (measurePreserving_timeSubtract_Ici a).integrable_comp_of_integrable hf

/-- The actual integral over the original time tail equals its elapsed-time
translate. Genuine integrability is supplied before changing variables. -/
theorem integral_Ici_timeTranslate (f : ℝ → F) (a : ℝ)
    (hf : IntegrableOn f (Ici a)) :
    (∫ t in Ici (0 : ℝ), f (t + a)) = ∫ t in Ici a, f t := by
  have hmp := measurePreserving_timeTranslate_Ici a
  have hfmap : AEStronglyMeasurable f
      (Measure.map (fun t : ℝ => t + a) (volume.restrict (Ici (0 : ℝ)))) := by
    rw [hmp.map_eq]
    exact hf.aestronglyMeasurable
  calc
    _ = ∫ t, f t ∂Measure.map (fun t : ℝ => t + a)
        (volume.restrict (Ici (0 : ℝ))) :=
      (integral_map hmp.measurable.aemeasurable hfmap).symm
    _ = _ := by rw [hmp.map_eq]

/-- The integral of an elapsed-time field placed after time `a` is unchanged.
The source endpoint and the elapsed-time initial endpoint correspond exactly. -/
theorem integral_Ici_timeSubtract (f : ℝ → F) (a : ℝ)
    (hf : IntegrableOn f (Ici (0 : ℝ))) :
    (∫ t in Ici a, f (t - a)) = ∫ t in Ici (0 : ℝ), f t := by
  have hmp := measurePreserving_timeSubtract_Ici a
  have hfmap : AEStronglyMeasurable f
      (Measure.map (fun t : ℝ => t - a) (volume.restrict (Ici a))) := by
    rw [hmp.map_eq]
    exact hf.aestronglyMeasurable
  calc
    _ = ∫ t, f t ∂Measure.map (fun t : ℝ => t - a) (volume.restrict (Ici a)) :=
      (integral_map hmp.measurable.aemeasurable hfmap).symm
    _ = _ := by rw [hmp.map_eq]

end Integrals

end AdmissibleEuler

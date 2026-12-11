module

public import AdmissibleEuler.WeightedEnergy
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# The actual exponentially weighted velocity space

The source weighted norm is realized as the norm of the genuine Bochner
space `L²(exp (-t) dt; VelocityL2 d)` on nonnegative time. The weight measure
has total mass one. Its strictly positive density gives the same null sets
as Lebesgue measure restricted to `[0, ∞)`.

Weak continuity and an energy ceiling imply membership in this space;
strong time continuity is not required. The canonical embedding agrees
with the original path almost everywhere and its norm is exactly the
paper's weighted integral. The complete Hilbert-space structure comes
from mathlib's actual L² construction, rather than a new norm declaration.

The general membership and embedding interfaces also apply to differences
of paths, whose norm identity is proved at the end of the module.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped MeasureTheory

/-- Exponentially weighted Lebesgue measure on the source time half-line. -/
def weightedTimeVolume : Measure ℝ :=
  (volume.restrict (Ici (0 : ℝ))).withDensity
    (fun t => ENNReal.ofReal (timeWeight t))

/-- The source exponential time measure has exactly unit mass. -/
theorem weightedTimeVolume_univ : weightedTimeVolume Set.univ = 1 := by
  calc
    weightedTimeVolume Set.univ =
        ∫⁻ t, ENNReal.ofReal (timeWeight t) ∂volume.restrict (Ici (0 : ℝ)) := by
      rw [weightedTimeVolume, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ = ENNReal.ofReal (∫ t in Ici (0 : ℝ), timeWeight t) :=
      (ofReal_integral_eq_lintegral_ofReal timeWeight_integrable
        (Filter.Eventually.of_forall fun t => (Real.exp_pos (-t)).le)).symm
    _ = 1 := by rw [integral_timeWeight]; simp

instance weightedTimeVolume_isProbabilityMeasure : IsProbabilityMeasure weightedTimeVolume :=
  ⟨weightedTimeVolume_univ⟩

/-- The strictly positive exponential density does not change the null
sets on nonnegative time. Values at negative times remain unconstrained. -/
theorem weightedTimeVolume_ae_iff {p : ℝ → Prop} :
    (∀ᵐ t ∂weightedTimeVolume, p t) ↔
      ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), p t := by
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal (timeWeight t)) :=
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  rw [weightedTimeVolume, ae_withDensity_iff hw]
  constructor
  · intro h
    filter_upwards [h] with t ht
    exact ht (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos (-t))))
  · intro h
    filter_upwards [h] with t ht
    exact fun _ => ht

/-- The genuine complete Hilbert space of weighted square-integrable
paths with values in the actual spatial velocity space. -/
abbrev WeightedVelocityL2 (d : ℕ) := Lp (VelocityL2 d) 2 weightedTimeVolume

/-- Completeness is supplied by the existing complete L² construction. -/
instance weightedVelocityL2_completeSpace (d : ℕ) : CompleteSpace (WeightedVelocityL2 d) := by
  infer_instance

/-- For a strongly measurable path on the source half-line, weighted L²
membership is exactly integrability of its weighted squared norm. -/
theorem memLp_weightedTimeVolume_iff {d : ℕ} (u : ℝ → VelocityL2 d)
    (hu : AEStronglyMeasurable u (volume.restrict (Ici (0 : ℝ)))) :
    MemLp u 2 weightedTimeVolume ↔
      IntegrableOn (fun t => timeWeight t * ‖u t‖ ^ 2) (Ici (0 : ℝ)) := by
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal (timeWeight t)) :=
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have huw : AEStronglyMeasurable u weightedTimeVolume :=
    hu.mono_ac (withDensity_absolutelyContinuous _ _)
  have hreal (t : ℝ) : (ENNReal.ofReal (timeWeight t)).toReal = timeWeight t :=
    ENNReal.toReal_ofReal (Real.exp_pos (-t)).le
  rw [memLp_two_iff_integrable_sq_norm huw]
  simpa only [weightedTimeVolume, IntegrableOn, hreal, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' hw
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (μ := volume.restrict (Ici (0 : ℝ))) (g := fun t => ‖u t‖ ^ 2))

/-- The energy ceiling gives genuine integrability of the weighted
squared norm, by the already established weighted energy estimate. -/
theorem weightedNormSq_integrable_of_bound {d : ℕ}
    (u : ℝ → VelocityL2 d) {E : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t)) (Ici (0 : ℝ)))
    (hE : ∀ t : ℝ, 0 ≤ t → kineticEnergy (u t) ≤ E) :
    IntegrableOn (fun t => timeWeight t * ‖u t‖ ^ 2) (Ici (0 : ℝ)) := by
  apply ((weightedKineticEnergy_integrable_of_bound u hu hE).const_mul 2).congr
  filter_upwards with t
  dsimp [kineticEnergy]
  ring

/-- Weak continuity and an every-time energy ceiling place the actual
velocity path in the weighted L² space. -/
theorem memLp_weightedTimeVolume_of_bound {d : ℕ}
    (u : ℝ → VelocityL2 d) {E : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t)) (Ici (0 : ℝ)))
    (hE : ∀ t : ℝ, 0 ≤ t → kineticEnergy (u t) ≤ E) :
    MemLp u 2 weightedTimeVolume := by
  have hum := WeakPath.aestronglyMeasurable_restrict_of_weak_continuousOn
    (μ := volume) measurableSet_Ici hu
  exact (memLp_weightedTimeVolume_iff u hum).mpr
    (weightedNormSq_integrable_of_bound u hu hE)

/-- The canonical weighted L² class associated with a square-integrable
path. Membership may come from the energy theorem or any other valid proof.
-/
def weightedPathL2 {d : ℕ} (u : ℝ → VelocityL2 d)
    (hu : MemLp u 2 weightedTimeVolume) : WeightedVelocityL2 d :=
  hu.toLp u

/-- The canonical class represents the original path for weighted-a.e. time.
-/
theorem weightedPathL2_coeFn_ae {d : ℕ} (u : ℝ → VelocityL2 d)
    (hu : MemLp u 2 weightedTimeVolume) :
    (weightedPathL2 u hu : ℝ → VelocityL2 d) =ᵐ[weightedTimeVolume] u :=
  hu.coeFn_toLp

/-- The representative identity also holds for ordinary Lebesgue-a.e.
nonnegative time, since the weight is strictly positive. -/
theorem weightedPathL2_coeFn_ae_Ici {d : ℕ} (u : ℝ → VelocityL2 d)
    (hu : MemLp u 2 weightedTimeVolume) :
    (weightedPathL2 u hu : ℝ → VelocityL2 d) =ᵐ[volume.restrict (Ici (0 : ℝ))] u :=
  weightedTimeVolume_ae_iff.mp (weightedPathL2_coeFn_ae u hu)

/-- The Hilbert norm of every element of the actual weighted space is
the source's weighted integral of the squared spatial L² norm. -/
theorem weightedVelocityL2_norm_sq {d : ℕ} (v : WeightedVelocityL2 d) :
    ‖v‖ ^ 2 = weightedNormSq (v : ℝ → VelocityL2 d) := by
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal (timeWeight t)) :=
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hreal (t : ℝ) : (ENNReal.ofReal (timeWeight t)).toReal = timeWeight t :=
    ENNReal.toReal_ofReal (Real.exp_pos (-t)).le
  calc
    ‖v‖ ^ 2 = ∫ t : ℝ, ‖v t‖ ^ 2 ∂weightedTimeVolume := by
      simpa only [real_inner_self_eq_norm_sq] using
        (MeasureTheory.L2.inner_def (𝕜 := ℝ) v v)
    _ = weightedNormSq (v : ℝ → VelocityL2 d) := by
      simpa only [weightedTimeVolume, weightedNormSq, hreal, smul_eq_mul] using
        (integral_withDensity_eq_integral_toReal_smul hw
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
          (fun t : ℝ => ‖v t‖ ^ 2) (μ := volume.restrict (Ici (0 : ℝ))))

/-- The canonical path embedding preserves the exact source norm formula.
-/
theorem weightedPathL2_norm_sq {d : ℕ} (u : ℝ → VelocityL2 d)
    (hu : MemLp u 2 weightedTimeVolume) :
    ‖weightedPathL2 u hu‖ ^ 2 = weightedNormSq u := by
  rw [weightedVelocityL2_norm_sq]
  unfold weightedNormSq
  apply integral_congr_ae
  filter_upwards [weightedPathL2_coeFn_ae_Ici u hu] with t ht
  rw [ht]

/-- Subtraction of actual paths agrees with subtraction of their weighted
L² classes. This supplies the same construction for velocity increments.
-/
theorem weightedPathL2_sub {d : ℕ} (u v : ℝ → VelocityL2 d)
    (hu : MemLp u 2 weightedTimeVolume) (hv : MemLp v 2 weightedTimeVolume) :
    weightedPathL2 (u - v) (hu.sub hv) = weightedPathL2 u hu - weightedPathL2 v hv :=
  MemLp.toLp_sub hu hv

/-- The distance between embedded paths has the paper's weighted
squared-norm formula for their pointwise difference. -/
theorem weightedPathL2_sub_norm_sq {d : ℕ} (u v : ℝ → VelocityL2 d)
    (hu : MemLp u 2 weightedTimeVolume) (hv : MemLp v 2 weightedTimeVolume) :
    ‖weightedPathL2 u hu - weightedPathL2 v hv‖ ^ 2 =
      weightedNormSq (fun t => u t - v t) := by
  rw [← weightedPathL2_sub u v hu hv]
  exact weightedPathL2_norm_sq (u - v) (hu.sub hv)

end AdmissibleEuler

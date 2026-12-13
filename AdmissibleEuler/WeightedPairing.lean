module

public import AdmissibleEuler.WeightedSpace
import Mathlib.Tactic.Ring

/-!
# Actual Hilbert pairings in the source weighted velocity space

The weighted Hilbert inner product is exactly the source integral of the
actual spatial `L²` inner product against `exp(-t) dt` on nonnegative time.
The scalar cross integrand is genuinely integrable. Both facts hold for
arbitrary elements of the actual weighted space and for arbitrary source
paths with proved weighted `MemLp` membership.

The canonical path embedding preserves addition, and the squared distance
has the exact source expansion into two weighted squared norms and their
cross integral. Only the already established almost-everywhere path
representative identities are used; no pointwise spatial representative,
continuity or extra energy ceiling is assumed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set

variable {d : ℕ}

/-- Every pair of actual weighted `L²` classes has a genuinely integrable
source weighted scalar cross pairing. -/
theorem weightedVelocityL2_integrable_weighted_inner (u v : WeightedVelocityL2 d) :
    IntegrableOn (fun t => timeWeight t * inner ℝ (u t) (v t)) (Ici (0 : ℝ)) := by
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal (timeWeight t)) :=
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hreal (t : ℝ) : (ENNReal.ofReal (timeWeight t)).toReal = timeWeight t :=
    ENNReal.toReal_ofReal (Real.exp_pos (-t)).le
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u v
  have h := (integrable_withDensity_iff_integrable_smul' hw
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (μ := volume.restrict (Ici (0 : ℝ)))
    (g := fun t => inner ℝ (u t) (v t))).mp hi
  simpa only [IntegrableOn, hreal, smul_eq_mul] using h

/-- The actual weighted Hilbert inner product equals the source
exponentially weighted integral of the actual spatial Hilbert pairing. -/
theorem weightedVelocityL2_inner_eq_integral (u v : WeightedVelocityL2 d) :
    inner ℝ u v = ∫ t in Ici (0 : ℝ), timeWeight t * inner ℝ (u t) (v t) := by
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal (timeWeight t)) :=
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hreal (t : ℝ) : (ENNReal.ofReal (timeWeight t)).toReal = timeWeight t :=
    ENNReal.toReal_ofReal (Real.exp_pos (-t)).le
  calc
    inner ℝ u v = ∫ t : ℝ, inner ℝ (u t) (v t) ∂weightedTimeVolume :=
      MeasureTheory.L2.inner_def (𝕜 := ℝ) u v
    _ = _ := by
      simpa only [weightedTimeVolume, hreal, smul_eq_mul] using
        (integral_withDensity_eq_integral_toReal_smul hw
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
          (fun t : ℝ => inner ℝ (u t) (v t)) (μ := volume.restrict (Ici (0 : ℝ))))

/-- Actual weighted membership of two paths supplies genuine integrability
of their source cross pairing, with no additional regularity hypothesis. -/
theorem weighted_inner_integrable_of_memLp (u v : ℝ → VelocityL2 d)
    (hu : MemLp u 2 weightedTimeVolume) (hv : MemLp v 2 weightedTimeVolume) :
    IntegrableOn (fun t => timeWeight t * inner ℝ (u t) (v t)) (Ici (0 : ℝ)) := by
  apply (weightedVelocityL2_integrable_weighted_inner
    (weightedPathL2 u hu) (weightedPathL2 v hv)).congr
  filter_upwards [weightedPathL2_coeFn_ae_Ici u hu,
    weightedPathL2_coeFn_ae_Ici v hv] with t hut hvt
  rw [hut, hvt]

/-- Canonically embedding actual paths preserves their exact source
weighted pairing; the same path representatives occur on the right. -/
theorem weightedPathL2_inner_eq_integral (u v : ℝ → VelocityL2 d)
    (hu : MemLp u 2 weightedTimeVolume) (hv : MemLp v 2 weightedTimeVolume) :
    inner ℝ (weightedPathL2 u hu) (weightedPathL2 v hv) =
      ∫ t in Ici (0 : ℝ), timeWeight t * inner ℝ (u t) (v t) := by
  rw [weightedVelocityL2_inner_eq_integral]
  apply integral_congr_ae
  filter_upwards [weightedPathL2_coeFn_ae_Ici u hu,
    weightedPathL2_coeFn_ae_Ici v hv] with t hut hvt
  rw [hut, hvt]

/-- Addition of actual source paths agrees with addition of their
canonical elements in the complete weighted Hilbert space. -/
theorem weightedPathL2_add (u v : ℝ → VelocityL2 d)
    (hu : MemLp u 2 weightedTimeVolume) (hv : MemLp v 2 weightedTimeVolume) :
    weightedPathL2 (u + v) (hu.add hv) = weightedPathL2 u hu + weightedPathL2 v hv :=
  MemLp.toLp_add hu hv

/-- The exact source weighted squared-distance expansion for arbitrary
weighted square-integrable paths. The cross integral is genuinely
integrable by `weighted_inner_integrable_of_memLp`. -/
theorem weightedNormSq_sub_eq (u v : ℝ → VelocityL2 d)
    (hu : MemLp u 2 weightedTimeVolume) (hv : MemLp v 2 weightedTimeVolume) :
    weightedNormSq (fun t => u t - v t) =
      weightedNormSq u -
        2 * (∫ t in Ici (0 : ℝ), timeWeight t * inner ℝ (u t) (v t)) +
          weightedNormSq v := by
  rw [← weightedPathL2_sub_norm_sq u v hu hv, norm_sub_sq_real,
    weightedPathL2_norm_sq u hu, weightedPathL2_norm_sq v hv,
    weightedPathL2_inner_eq_integral u v hu hv] <;> ring

end AdmissibleEuler

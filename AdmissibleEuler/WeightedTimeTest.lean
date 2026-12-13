module

public import AdmissibleEuler.WeightedSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Order.ProjIcc

/-!
# Bounded tests for the weighted space-time moment limit

The common finite moment measures use `exp (-t) dt`. A source test that
vanishes after a finite positive time is therefore multiplied by `exp t`
when testing those measures. Clamping time to its compact interval gives
a globally bounded continuous test with exactly that value for every
nonnegative time. No condition on growth or support at negative times is
needed, and a nonzero value at time zero is retained.

The remaining two identities expose the actual change of time measure for
both integration and integrability. They will be used to pass the same
finite moments to the source's unweighted weak formulation.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped ENNReal

/-- A continuous test with an upper time cutoff has a bounded continuous
exponentially weighted extension agreeing on the whole nonnegative half-line.
Clamping the negative times preserves continuity at zero. -/
theorem exists_boundedContinuous_weighted_test {d : ℕ}
    (f : ℝ × Torus d → ℝ) (hf : Continuous f)
    (T : ℝ) (hT : 0 ≤ T) (hzero : ∀ t, T ≤ t → ∀ x, f (t, x) = 0) :
    ∃ g : BoundedContinuousFunction (ℝ × Torus d) ℝ,
      ∀ t, 0 ≤ t → ∀ x, g (t, x) = Real.exp t * f (t, x) := by
  let c : C((Icc (0 : ℝ) T) × Torus d, ℝ) :=
    ⟨fun p => Real.exp (p.1 : ℝ) * f ((p.1 : ℝ), p.2),
      (Real.continuous_exp.comp (continuous_subtype_val.comp continuous_fst)).mul
        (hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))⟩
  let r : C(ℝ × Torus d, (Icc (0 : ℝ) T) × Torus d) :=
    ⟨fun p => (projIcc 0 T hT p.1, p.2),
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨(BoundedContinuousFunction.mkOfCompact c).compContinuous r, ?_⟩
  intro t ht x
  change Real.exp (projIcc 0 T hT t : ℝ) * f ((projIcc 0 T hT t : ℝ), x) =
    Real.exp t * f (t, x)
  by_cases htT : t ≤ T
  · have hc : (projIcc 0 T hT t : ℝ) = t :=
      congrArg (fun s : Icc (0 : ℝ) T => (s : ℝ)) (projIcc_of_mem hT ⟨ht, htT⟩)
    rw [hc]
  · have hTt : T ≤ t := (lt_of_not_ge htT).le
    have hc : (projIcc 0 T hT t : ℝ) = T :=
      congrArg (fun s : Icc (0 : ℝ) T => (s : ℝ)) (projIcc_of_right_le hT hTt)
    rw [hc, hzero T le_rfl x, hzero t hTt x, mul_zero, mul_zero]

/-- Integration against the actual exponential time measure is precisely
the source's weighted integral on the nonnegative half-line. -/
theorem integral_weightedTimeVolume (g : ℝ → ℝ) :
    (∫ t, g t ∂weightedTimeVolume) =
      ∫ t in Ici (0 : ℝ), timeWeight t * g t := by
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal (timeWeight t)) :=
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hreal (t : ℝ) : (ENNReal.ofReal (timeWeight t)).toReal = timeWeight t :=
    ENNReal.toReal_ofReal (Real.exp_pos (-t)).le
  simpa only [weightedTimeVolume, hreal, smul_eq_mul] using
    (integral_withDensity_eq_integral_toReal_smul hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g
      (μ := volume.restrict (Ici (0 : ℝ))))

/-- The change of time measure also preserves the required integrability;
the integral identity is never used in place of that obligation. -/
theorem integrable_weightedTimeVolume_iff (g : ℝ → ℝ) :
    Integrable g weightedTimeVolume ↔
      IntegrableOn (fun t => timeWeight t * g t) (Ici (0 : ℝ)) := by
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal (timeWeight t)) :=
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hreal (t : ℝ) : (ENNReal.ofReal (timeWeight t)).toReal = timeWeight t :=
    ENNReal.toReal_ofReal (Real.exp_pos (-t)).le
  simpa only [weightedTimeVolume, IntegrableOn, hreal, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (g := g) (μ := volume.restrict (Ici (0 : ℝ))))

end AdmissibleEuler

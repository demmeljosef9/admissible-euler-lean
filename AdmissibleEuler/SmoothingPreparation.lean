module

public import AdmissibleEuler.SubsolutionSlack
public import AdmissibleEuler.VariableScaleWeightedConvergence
import Mathlib.Tactic.Linarith

/-!
# One actual restart, blend and smoothing scale

The activation time and continuation are constructed from the input
subsolution. A single positive blend coefficient and then a single positive
smoothing scale give the original prefix, a uniform positive trace slack,
the strict source scale restriction, and any prescribed weighted distance
to the original path. No continuation, uniform slack or approximation
family is assumed. The actual corrected weak equation is assembled in a
separate module before this preparation yields the whole source Lemma 3.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set
open scoped BigOperators

/-- Choose the actual source restart/blend and one smoothing scale at once.
The same weighted smoothing class is close to the original subsolution,
and the scale satisfies the strict covariance/trace-normalization bound. -/
theorem IsSubsolution.exists_traceSlack_smoothing_close {d : ℕ} (hd : 0 < d)
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (hD : 0 < energyDeficit E (fun t => (v t : VelocityL2 d)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℝ) (ha : 0 < a) (b : ℝ → SolenoidalL2 d)
      (B : ℝ → MatrixSignedMeasure d) (hb : IsSubsolution u₀ E b B)
      (slack : ℝ) (h : Ioi (0 : ℝ)),
      (∫ t in Icc (0 : ℝ) a, timeWeight t * (E - kineticEnergy (v t : VelocityL2 d))) ≤
        energyDeficit E (fun t => (v t : VelocityL2 d)) / 4 ∧
      (∀ t ∈ Icc (0 : ℝ) a, b t = v t ∧ B t = V t) ∧
      0 < slack ∧
      (∀ᵐ t ∂volume.restrict (Ioi a),
        (1 / 2 : ℝ) * (∑ i : Fin d, B t i i univ) ≤ E - slack) ∧
      (h : ℝ) < min 1 (slack / (2 * E + (d : ℝ))) ∧
      ‖variableScaleWeightedClass b ha.le (h : ℝ)
        hb.weakly_continuous hb.kineticEnergy_le - hV.weightedVelocity‖ < ε := by
  obtain ⟨a, ha, hgap, hprefix, hblend⟩ := hV.exists_traceSlack_blend hD
  let R : ℝ := Real.sqrt (2 * E)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hden : 0 < 8 * (R + 1) := by positivity
  let θ : ℝ := min (1 / 2) (ε / (8 * (R + 1)))
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos hε hden)
  have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hθbound : θ * (8 * (R + 1)) ≤ ε :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  obtain ⟨b, B, hb, hsame, hslack, htrace, hdist⟩ := hblend θ hθ hθ1
  let slack : ℝ := θ * (E - kineticEnergy (v a : VelocityL2 d))
  have hE : 0 ≤ E := (kineticEnergy_nonneg (v 0 : VelocityL2 d)).trans
    (hV.kineticEnergy_le 0 le_rfl)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hscale : 0 < min 1 (slack / (2 * E + (d : ℝ))) :=
    lt_min zero_lt_one (div_pos hslack (by positivity))
  obtain ⟨h, hh, hhsmall, hhclose⟩ :=
    exists_variableScaleVelocitySplice_weighted_close b ha.le
      hb.weakly_continuous hb.kineticEnergy_le (half_pos hε) hscale
  have hbclose : ‖hb.weightedVelocity - hV.weightedVelocity‖ < ε / 2 := by
    have hθR : 0 ≤ θ * R := mul_nonneg hθ.le hR
    change ‖hb.weightedVelocity - hV.weightedVelocity‖ ≤ 2 * θ * R at hdist
    nlinarith only [hdist, hθbound, hθR, hθ]
  have hhclose' :
      ‖variableScaleWeightedClass b ha.le h hb.weakly_continuous hb.kineticEnergy_le -
        hb.weightedVelocity‖ < ε / 2 := hhclose
  refine ⟨a, ha, b, B, hb, slack, ⟨h, hh⟩, hprefix, hsame, hslack, htrace, hhsmall, ?_⟩
  calc
    _ ≤ ‖variableScaleWeightedClass b ha.le h hb.weakly_continuous hb.kineticEnergy_le -
          hb.weightedVelocity‖ + ‖hb.weightedVelocity - hV.weightedVelocity‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hhclose' hbclose
    _ = ε := by ring

end AdmissibleEuler

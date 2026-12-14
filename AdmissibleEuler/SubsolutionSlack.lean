module

public import AdmissibleEuler.SubsolutionRestart
public import AdmissibleEuler.ActivationTime
public import AdmissibleEuler.WeightedConstraints
public import AdmissibleEuler.WeightedStability
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual restart and convex blend with uniform trace slack

The first part of source Lemma 3 chooses an activation time, restarts the
Galerkin subsolution construction from its actual velocity trace, and
blends that continuation with the original subsolution. The same datum,
generalized energy and original prefix are retained. The time after the
activation has the exact uniform half-trace gap `θ (E-E[v(a)])`.

The actual weighted L² classes respect the velocity blend. Their energy
ceilings give the precise distance estimate `2 θ sqrt (2 E)`. The activation
time and one continuation are chosen before the blend coefficient, which
may be any number in `(0,1)`. A restart, positive gap, or separate weighted
integrability assumption is not required in the final specialization.

This establishes the restart/blend preparation in Lemma 3. Variable-scale
smoothing, its matrix correction and all seven conclusions still require
their subsequent construction.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped BigOperators

/-- Every actual subsolution has the source weighted norm bounded by
`sqrt (2 E)`. The existing weighted-space deficit identity supplies the
integral formula and its genuine integrability. -/
theorem IsSubsolution.weightedVelocity_norm_le {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V) :
    ‖h.weightedVelocity‖ ≤ Real.sqrt (2 * E) := by
  have hD : 0 ≤ energyDeficit E (h.weightedVelocity : ℝ → VelocityL2 d) := by
    apply integral_nonneg_of_ae
    filter_upwards [h.weightedVelocity_constraints_ae] with t ht
    exact mul_nonneg (Real.exp_pos (-t)).le (sub_nonneg.mpr ht.2)
  rw [energyDeficit_weighted_eq] at hD
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- The canonical weighted L² class of the displayed actual velocity
blend is the same blend of the two original weighted classes. The three
subsolution proofs only provide their derived membership and representatives.
-/
theorem weightedVelocity_convexBlend {d : ℕ}
    {u₀ : SolenoidalL2 d} {E F G θ : ℝ}
    {v w : ℝ → SolenoidalL2 d} {V W : ℝ → MatrixSignedMeasure d}
    (hv : IsSubsolution u₀ E v V) (hw : IsSubsolution u₀ F w W)
    (hc : IsSubsolution u₀ G (fun t => (1 - θ) • v t + θ • w t)
      (fun t => (1 - θ) • V t + θ • W t)) :
    hc.weightedVelocity = (1 - θ) • hv.weightedVelocity + θ • hw.weightedVelocity := by
  apply Lp.ext
  filter_upwards
    [weightedTimeVolume_ae_iff.mpr hc.weightedVelocity_coeFn_ae_Ici,
      weightedTimeVolume_ae_iff.mpr hv.weightedVelocity_coeFn_ae_Ici,
      weightedTimeVolume_ae_iff.mpr hw.weightedVelocity_coeFn_ae_Ici,
      Lp.coeFn_add ((1 - θ) • hv.weightedVelocity) (θ • hw.weightedVelocity),
      Lp.coeFn_smul (1 - θ) hv.weightedVelocity,
      Lp.coeFn_smul θ hw.weightedVelocity] with t hct hvt hwt hadd hvs hws
  simp only [Pi.add_apply, Pi.smul_apply] at hadd hvs hws
  rw [hct, hadd, hvs, hws, hvt, hwt]
  rfl

/-- The source weighted distance estimate for a convex blend of two
actual subsolutions with the same ceiling. This is an estimate on their
genuine weighted L² classes, not an assumed norm on paths. -/
theorem weightedVelocity_convexBlend_sub_bound {d : ℕ}
    {u₀ : SolenoidalL2 d} {E G θ : ℝ}
    {v w : ℝ → SolenoidalL2 d} {V W : ℝ → MatrixSignedMeasure d}
    (hv : IsSubsolution u₀ E v V) (hw : IsSubsolution u₀ E w W)
    (hc : IsSubsolution u₀ G (fun t => (1 - θ) • v t + θ • w t)
      (fun t => (1 - θ) • V t + θ • W t)) (hθ : 0 ≤ θ) :
    ‖hc.weightedVelocity - hv.weightedVelocity‖ ≤ 2 * θ * Real.sqrt (2 * E) := by
  rw [weightedVelocity_convexBlend hv hw hc]
  have heq : (1 - θ) • hv.weightedVelocity + θ • hw.weightedVelocity -
      hv.weightedVelocity = θ • (hw.weightedVelocity - hv.weightedVelocity) := by
    simp only [sub_smul, one_smul, smul_sub]
    abel
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ]
  calc
    θ * ‖hw.weightedVelocity - hv.weightedVelocity‖ ≤
        θ * (‖hw.weightedVelocity‖ + ‖hv.weightedVelocity‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hθ
    _ ≤ θ * (Real.sqrt (2 * E) + Real.sqrt (2 * E)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hw.weightedVelocity_norm_le hv.weightedVelocity_norm_le) hθ
    _ = _ := by ring

/-- The actual first construction in source Lemma 3. A positive deficit
selects one positive activation time with the required prefix bound, and
every positive blend coefficient below one gives a source subsolution
with the same original prefix, exact positive uniform tail trace slack,
and the source weighted distance bound. The restart witnesses and their
energy gap are constructed from the input rather than assumed. -/
theorem IsSubsolution.exists_traceSlack_blend {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (hD : 0 < energyDeficit E (fun t => (v t : VelocityL2 d))) :
    ∃ a : ℝ, 0 < a ∧ 0 < E - kineticEnergy (v a : VelocityL2 d) ∧
      (∫ t in Icc (0 : ℝ) a, timeWeight t * (E - kineticEnergy (v t : VelocityL2 d))) ≤
        energyDeficit E (fun t => (v t : VelocityL2 d)) / 4 ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        ∃ (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d)
          (hw : IsSubsolution u₀ E w W),
          (∀ t ∈ Icc (0 : ℝ) a, w t = v t ∧ W t = V t) ∧
          0 < θ * (E - kineticEnergy (v a : VelocityL2 d)) ∧
          (∀ᵐ t ∂volume.restrict (Ioi a),
            (1 / 2 : ℝ) * (∑ i : Fin d, W t i i univ) ≤
              E - θ * (E - kineticEnergy (v a : VelocityL2 d))) ∧
          ‖hw.weightedVelocity - h.weightedVelocity‖ ≤ 2 * θ * Real.sqrt (2 * E) := by
  obtain ⟨a, ha, hgap, hprefix⟩ := h.exists_activationTime hD
  obtain ⟨r, R, hr, hsame, _henergy, htrace⟩ := h.exists_spliced_restart ha.le
  refine ⟨a, ha, hgap, hprefix, ?_⟩
  intro θ hθ hθ1
  let w : ℝ → SolenoidalL2 d := fun t => (1 - θ) • v t + θ • r t
  let W : ℝ → MatrixSignedMeasure d := fun t => (1 - θ) • V t + θ • R t
  have hw : IsSubsolution u₀ E w W := by
    have hblend := h.convexBlend hr hθ.le hθ1.le
    have hceiling : (1 - θ) * E + θ * E = E := by ring
    rw [hceiling] at hblend
    exact hblend
  refine ⟨w, W, hw, ?_, mul_pos hθ hgap, ?_, ?_⟩
  · intro t ht
    constructor
    · change (1 - θ) • v t + θ • r t = v t
      rw [(hsame t ht).1, ← add_smul, sub_add_cancel, one_smul]
    · change (1 - θ) • V t + θ • R t = V t
      rw [(hsame t ht).2, ← add_smul, sub_add_cancel, one_smul]
  · have hsource : ∀ᵐ t ∂volume.restrict (Ioi a),
        (1 / 2 : ℝ) * (∑ i : Fin d, V t i i univ) ≤ E :=
      ae_restrict_of_ae_restrict_of_subset (fun t ht => ha.le.trans ht.le) h.trace_bound
    filter_upwards [hsource, htrace] with t ht htr
    change (1 / 2 : ℝ) *
        (∑ i : Fin d, ((1 - θ) • V t + θ • R t) i i univ) ≤ _
    calc
      _ ≤ (1 - θ) * E + θ * kineticEnergy (v a : VelocityL2 d) :=
        halfTrace_convexBlend_le (V t) (R t) hθ.le hθ1.le ht htr
      _ = E - θ * (E - kineticEnergy (v a : VelocityL2 d)) := by ring
  · exact weightedVelocity_convexBlend_sub_bound h hr hw hθ.le

end AdmissibleEuler

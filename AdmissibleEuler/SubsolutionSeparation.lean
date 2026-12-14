module

public import AdmissibleEuler.Smoothing
public import AdmissibleEuler.LocalOscillation
public import AdmissibleEuler.LocalizedWeightedPerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two subsolutions separated by one smooth test

For the converse direction of the source nonuniqueness claim, an actual
positive-deficit subsolution gives two actual subsolutions with the same
datum and energy ceiling. Apply the proved smoothing construction and
then add one actual local oscillation. The same oscillation is a smooth
compactly supported test that strictly separates their weighted pairings.

The strict gap is the squared weighted norm of that oscillation. Its
positivity follows from the smoothing interval's positive deficit mass
and the local oscillation's exact Reynolds-trace gain. No construction
witness or analytical existence statement is assumed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set MatrixPerturbation SmoothLinearWeakEquation
open LocalizedWeightedPerturbation
open scoped BigOperators

variable {d : ℕ}

private theorem separation_continuous_slice
    {F : Type*} [TopologicalSpace F] (f : ℝ → Torus d → F) (b c : ℝ)
    (hf : ContinuousOn (fun p : ℝ × Torus d => f p.1 p.2)
      (Icc b c ×ˢ (univ : Set (Torus d)))) (t : ℝ) (ht : t ∈ Icc b c) :
    Continuous (f t) := by
  change Continuous ((fun p : ℝ × Torus d => f p.1 p.2) ∘
    (fun y : Torus d => (t, y)))
  apply hf.comp_continuous
  · exact continuous_const.prodMk continuous_id
  · intro y
    exact ⟨ht, mem_univ y⟩

/-- Positive deficit yields two genuine subsolutions, separated by the
weighted pairing against one actual smooth compactly supported field.
The conclusion preserves both the initial datum and the energy ceiling. -/
theorem IsSubsolution.exists_pairing_separated_subsolutions
    (hd : 1 < d) {u₀ : SolenoidalL2 d} {E : ℝ}
    {v : ℝ → SolenoidalL2 d} {V : ℝ → MatrixSignedMeasure d}
    (hV : IsSubsolution u₀ E v V)
    (hD : 0 < energyDeficit E (fun t => (v t : VelocityL2 d))) :
    ∃ (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d)
      (hW : IsSubsolution u₀ E w W)
      (w' : ℝ → SolenoidalL2 d) (W' : ℝ → MatrixSignedMeasure d)
      (hW' : IsSubsolution u₀ E w' W')
      (g : ℝ → Torus d → SpatialVector d)
      (hg : IsSmoothSpaceTime g)
      (hi : Integrable
        (fun p : ℝ × Torus d => Real.exp (-p.1) * ‖g p.1 p.2‖ ^ 2)
        ((volume : Measure ℝ).prod (torusVolume d))),
      HasCompactSupport (fun p : ℝ × Torus d => g p.1 p.2) ∧
      inner ℝ (weightedOscillation g hg hi) hW.weightedVelocity <
        inner ℝ (weightedOscillation g hg hi) hW'.weightedVelocity := by
  obtain ⟨a, b, c, w, W, hW, f, A, ha, hab, hbc, _hprefix, hf, hA,
      hwf, hWA, hsym, hR, htrace, _hdist, _hdeficit, hlocal⟩ :=
    hV.exists_smoothing hd hD
  have hsubset : Icc b c ×ˢ (univ : Set (Torus d)) ⊆
      Ioi a ×ˢ (univ : Set (Torus d)) := by
    intro p hp
    exact ⟨hab.trans_le hp.1.1, hp.2⟩
  have hf' := hf.mono hsubset
  have hA' := hA.mono hsubset
  obtain ⟨z, Z, hz, hZ, hzcompact, _hZcompact, hzt, hZt, hZsym, hdiv,
      heq, hZtrace, hpositive, hi, hgain, _hcross⟩ :=
    exists_local_oscillation hd b c (ha.trans hab) hbc
      (fun p => f p.1 p.2) hf' (fun p => A p.1 p.2) hA'
      (fun p hp => hsym p.1 (hab.trans_le hp.1.1) p.2)
      (fun p hp => hR p.1 (hab.trans_le hp.1.1) p.2)
  let w' : ℝ → SolenoidalL2 d := fun t => w t + velocityPath z hz hdiv t
  let W' : ℝ → MatrixSignedMeasure d := fun t => W t + matrixDensity (Z t)
  have hW' : IsSubsolution u₀ E w' W' :=
    SmoothSubsolutionPerturbation.isSubsolution_add hW z hz Z hZ b c
      (ha.trans hab) hbc hzt hZt hdiv heq hZsym hZtrace f hf' A hA'
      (fun t ht => hwf t (hab.trans_le ht.1))
      (fun t ht => hWA t (hab.trans_le ht.1))
      (fun t ht x => (hpositive (t, x) ⟨ht, mem_univ x⟩).posSemidef)
  let G : WeightedVelocityL2 d := weightedOscillation z hz hi
  have hclass : hW'.weightedVelocity = hW.weightedVelocity + G :=
    weightedVelocity_add hW z hz hi hdiv W' hW'
  have hnorm : ‖G‖ ^ 2 = weightedNormSq (smoothTestL2 z hz) :=
    weightedOscillation_norm_sq z hz hi
  have htraceIntegral :
      (∫ t in Icc b c, ∫ x : Torus d,
        Real.exp (-t) * Matrix.trace (reynoldsStress (fun i => f t x i) (A t x))
          ∂torusVolume d) =
        2 * ∫ t in Icc b c, timeWeight t * (E - kineticEnergy (w t : VelocityL2 d)) := by
    calc
      _ = ∫ t in Icc b c, 2 * (timeWeight t * (E - kineticEnergy (w t : VelocityL2 d))) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [integral_const_mul, reynolds_trace_integral_eq_deficit
          (w t : VelocityL2 d) (f t) (separation_continuous_slice f b c hf' t ht)
          (hwf t (hab.trans_le ht.1)) (A t)
          (separation_continuous_slice A b c hA' t ht) E
          (htrace t (hab.trans_le ht.1))]
        change Real.exp (-t) * (2 * (E - kineticEnergy (w t : VelocityL2 d))) =
          2 * (Real.exp (-t) * (E - kineticEnergy (w t : VelocityL2 d)))
        ring
      _ = _ := integral_const_mul _ _
  have hmass : energyDeficit E (fun t => (v t : VelocityL2 d)) ≤
      ∫ t in Icc b c, ∫ x : Torus d,
        Real.exp (-t) * Matrix.trace (reynoldsStress (fun i => f t x i) (A t x))
          ∂torusVolume d := by
    rw [htraceIntegral]
    linarith only [hlocal]
  have hdR : (0 : ℝ) < d := by exact_mod_cast lt_trans Nat.zero_lt_one hd
  have hgainActual : energyDeficit E (fun t => (v t : VelocityL2 d)) / (32 * (d : ℝ)) ≤
      ‖G‖ ^ 2 := by
    rw [hnorm]
    calc
      _ = (1 / (32 * (d : ℝ))) * energyDeficit E (fun t => (v t : VelocityL2 d)) := by ring
      _ ≤ (1 / (32 * (d : ℝ))) *
          (∫ t in Icc b c, ∫ x : Torus d,
            Real.exp (-t) * Matrix.trace (reynoldsStress (fun i => f t x i) (A t x))
              ∂torusVolume d) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ _ := hgain
  have hnorm_pos : 0 < ‖G‖ ^ 2 :=
    (div_pos hD (by positivity : 0 < 32 * (d : ℝ))).trans_le hgainActual
  refine ⟨w, W, hW, w', W', hW', z, hz, hi, hzcompact, ?_⟩
  change inner ℝ G hW.weightedVelocity < inner ℝ G hW'.weightedVelocity
  rw [hclass, inner_add_right, real_inner_self_eq_norm_sq]
  linarith only [hnorm_pos]

end AdmissibleEuler

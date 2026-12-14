module

public import AdmissibleEuler.WeakLocalOscillation
public import AdmissibleEuler.WeakSmoothing
public import AdmissibleEuler.LocalizedWeightedPerturbation
public import AdmissibleEuler.PerturbationStep
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative successors preserving one weak pairing

The actual local oscillation can have arbitrarily small pairing against a
prescribed smooth field with finite weighted energy. The same oscillation
retains all local support, equation, positivity, and energy conclusions.
Cauchy–Schwarz bounds the smoothing contribution by its weighted distance.
Choosing that distance and the oscillation pairing with half of the desired
budget gives one actual successor with the original contraction and norm
increment constants, and the prescribed additional pairing bound.

The unconditional step invokes the actual smoothing construction with the
required smaller tolerance. Its zero-deficit branch retains the original
subsolution and hence has exactly zero pairing increment.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.PairingPerturbation

open MeasureTheory Filter Set MatrixPerturbation SmoothLinearWeakEquation
open LocalizedWeightedPerturbation
open scoped BigOperators

variable {d : ℕ}

private theorem continuous_slice_of_continuousOn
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

private theorem weightedVelocity_deficit_eq
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V) :
    energyDeficit E (hV.weightedVelocity : ℝ → VelocityL2 d) =
      energyDeficit E (fun t => (v t : VelocityL2 d)) :=
  energyDeficit_weightedPathL2 E (fun t => (v t : VelocityL2 d))
    (memLp_weightedTimeVolume_of_bound _
      (solenoidal_weak_continuousOn_inclusion hV.weakly_continuous) hV.kineticEnergy_le)

private theorem weighted_reynolds_trace_integral
    (w : ℝ → SolenoidalL2 d) (E b c : ℝ)
    (f : ℝ → Torus d → SpatialVector d)
    (hf : ContinuousOn (fun p : ℝ × Torus d => f p.1 p.2)
      (Icc b c ×ˢ (univ : Set (Torus d))))
    (A : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : ContinuousOn (fun p : ℝ × Torus d => A p.1 p.2)
      (Icc b c ×ˢ (univ : Set (Torus d))))
    (hwf : ∀ t ∈ Icc b c,
      ((w t : VelocityL2 d) : Torus d → SpatialVector d) =ᵐ[torusVolume d] f t)
    (htrace : ∀ t ∈ Icc b c,
      (1 / 2 : ℝ) * (∫ x : Torus d, Matrix.trace (A t x) ∂torusVolume d) = E) :
    (∫ t in Icc b c, ∫ x : Torus d,
      Real.exp (-t) * Matrix.trace (reynoldsStress (fun i => f t x i) (A t x))
        ∂torusVolume d) =
      2 * ∫ t in Icc b c, timeWeight t * (E - kineticEnergy (w t : VelocityL2 d)) := by
  calc
    _ = ∫ t in Icc b c, 2 * (timeWeight t * (E - kineticEnergy (w t : VelocityL2 d))) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [integral_const_mul, reynolds_trace_integral_eq_deficit
        (w t : VelocityL2 d) (f t) (continuous_slice_of_continuousOn f b c hf t ht)
        (hwf t ht) (A t) (continuous_slice_of_continuousOn A b c hA t ht) E (htrace t ht)]
      change Real.exp (-t) * (2 * (E - kineticEnergy (w t : VelocityL2 d))) =
        2 * (Real.exp (-t) * (E - kineticEnergy (w t : VelocityL2 d)))
      ring
    _ = _ := integral_const_mul _ _

/-- The actual successor from smoothing data with an additional distance
bound. The same successor has both original source estimates and a small
pairing increment against the specified smooth finite-energy field. -/
theorem exists_successor_of_smoothing_pairing
    (hd : 1 < d) {u₀ : SolenoidalL2 d} {E : ℝ}
    {v : ℝ → SolenoidalL2 d} {V : ℝ → MatrixSignedMeasure d}
    (hV : IsSubsolution u₀ E v V)
    (hD : 0 < energyDeficit E (fun t => (v t : VelocityL2 d)))
    (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d)
    (hW : IsSubsolution u₀ E w W)
    (b c : ℝ) (hb : 0 < b) (hbc : b < c)
    (f : ℝ → Torus d → SpatialVector d)
    (hf : ContinuousOn (fun p : ℝ × Torus d => f p.1 p.2)
      (Icc b c ×ˢ (univ : Set (Torus d))))
    (A : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : ContinuousOn (fun p : ℝ × Torus d => A p.1 p.2)
      (Icc b c ×ˢ (univ : Set (Torus d))))
    (hwf : ∀ t ∈ Icc b c,
      ((w t : VelocityL2 d) : Torus d → SpatialVector d) =ᵐ[torusVolume d] f t)
    (hWA : ∀ t ∈ Icc b c, W t = matrixDensity (A t))
    (hsym : ∀ t ∈ Icc b c, ∀ x : Torus d, (A t x).transpose = A t x)
    (hR : ∀ t ∈ Icc b c, ∀ x : Torus d,
      (reynoldsStress (fun i => f t x i) (A t x)).PosDef)
    (htrace : ∀ t ∈ Icc b c,
      (1 / 2 : ℝ) * (∫ x : Torus d, Matrix.trace (A t x) ∂torusVolume d) = E)
    (hlocal : energyDeficit E (fun t => (v t : VelocityL2 d)) / 2 ≤
      ∫ t in Icc b c, timeWeight t * (E - kineticEnergy (w t : VelocityL2 d)))
    (hsmooth : ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
      Real.sqrt (energyDeficit E (fun t => (v t : VelocityL2 d))))
    (hdeficit : |energyDeficit E (fun t => (w t : VelocityL2 d)) -
        energyDeficit E (fun t => (v t : VelocityL2 d))| ≤
      energyDeficit E (fun t => (v t : VelocityL2 d)) / (256 * (d : ℝ)))
    (g : ℝ → Torus d → SpatialVector d) (hg : IsSmoothSpaceTime g)
    (hgi : Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) * ‖g p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d)))
    {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
      δ / (2 * (‖weightedOscillation g hg hgi‖ + 1))) :
    ∃ (vNext : ℝ → SolenoidalL2 d) (VNext : ℝ → MatrixSignedMeasure d)
      (hNext : IsSubsolution u₀ E vNext VNext),
      energyDeficit E (fun t => (vNext t : VelocityL2 d)) ≤
          (1 - 1 / (128 * (d : ℝ))) * energyDeficit E (fun t => (v t : VelocityL2 d)) ∧
        ‖hNext.weightedVelocity - hV.weightedVelocity‖ ≤
          3 * Real.sqrt (energyDeficit E (fun t => (v t : VelocityL2 d))) ∧
        |inner ℝ (weightedOscillation g hg hgi)
          (hNext.weightedVelocity - hV.weightedVelocity)| ≤ δ := by
  obtain ⟨z, Z, hz, hZ, _hzcompact, _hZcompact, hzt, hZt, hZsym, hdiv,
      heq, hZtrace, hpositive, hi, hgain, hcross, htest⟩ :=
    exists_local_oscillation_pairing_small hd b c hb hbc
      (fun p => f p.1 p.2) hf (fun p => A p.1 p.2) hA
      (fun p hp => hsym p.1 hp.1 p.2) (fun p hp => hR p.1 hp.1 p.2)
      (fun p => g p.1 p.2) hg.continuous.continuousOn (by positivity : 0 < δ / 2)
  let vNext : ℝ → SolenoidalL2 d := fun t => w t + velocityPath z hz hdiv t
  let VNext : ℝ → MatrixSignedMeasure d := fun t => W t + matrixDensity (Z t)
  have hNext : IsSubsolution u₀ E vNext VNext :=
    SmoothSubsolutionPerturbation.isSubsolution_add hW z hz Z hZ b c hb hbc
      hzt hZt hdiv heq hZsym hZtrace f hf A hA hwf hWA
      (fun t ht x => (hpositive (t, x) ⟨ht, mem_univ x⟩).posSemidef)
  let zWeighted : WeightedVelocityL2 d := weightedOscillation z hz hi
  have hNextClass : hNext.weightedVelocity = hW.weightedVelocity + zWeighted :=
    weightedVelocity_add hW z hz hi hdiv VNext hNext
  have hnorm : ‖zWeighted‖ ^ 2 = weightedNormSq (smoothTestL2 z hz) :=
    weightedOscillation_norm_sq z hz hi
  have htraceIntegral := weighted_reynolds_trace_integral w E b c f hf A hA hwf htrace
  have hmass : energyDeficit E (fun t => (v t : VelocityL2 d)) ≤
      ∫ t in Icc b c, ∫ x : Torus d,
        Real.exp (-t) * Matrix.trace (reynoldsStress (fun i => f t x i) (A t x))
          ∂torusVolume d := by
    rw [htraceIntegral]
    linarith only [hlocal]
  have hdR : (0 : ℝ) < d := by exact_mod_cast lt_trans Nat.zero_lt_one hd
  have hgainActual : energyDeficit E (fun t => (v t : VelocityL2 d)) / (32 * (d : ℝ)) ≤
      ‖zWeighted‖ ^ 2 := by
    rw [hnorm]
    calc
      _ = (1 / (32 * (d : ℝ))) * energyDeficit E (fun t => (v t : VelocityL2 d)) := by ring
      _ ≤ (1 / (32 * (d : ℝ))) *
          (∫ t in Icc b c, ∫ x : Torus d,
            Real.exp (-t) * Matrix.trace (reynoldsStress (fun i => f t x i) (A t x))
              ∂torusVolume d) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ _ := hgain
  have hpair : inner ℝ hW.weightedVelocity zWeighted =
      ∫ t in Icc b c, ∫ x : Torus d,
        Real.exp (-t) * inner ℝ (f t x) (z t x) ∂torusVolume d :=
    weightedOscillation_inner (fun t => (w t : VelocityL2 d))
      (memLp_weightedTimeVolume_of_bound _
        (solenoidal_weak_continuousOn_inclusion hW.weakly_continuous) hW.kineticEnergy_le)
      z hz hi b c hb hzt f hwf
  have hcrossActual : |inner ℝ hW.weightedVelocity zWeighted| ≤ ‖zWeighted‖ ^ 2 / 8 := by
    calc
      _ = |∫ t in Icc b c, ∫ x : Torus d,
          Real.exp (-t) * inner ℝ (f t x) (z t x) ∂torusVolume d| := congrArg abs hpair
      _ ≤ (1 / 8 : ℝ) * weightedNormSq (smoothTestL2 z hz) := hcross
      _ = _ := by rw [hnorm]; ring
  have hvDeficit := weightedVelocity_deficit_eq hV
  have hwDeficit := weightedVelocity_deficit_eq hW
  have hNextDeficit : energyDeficit E (hW.weightedVelocity + zWeighted : WeightedVelocityL2 d) =
      energyDeficit E (fun t => (vNext t : VelocityL2 d)) := by
    rw [← hNextClass]
    exact weightedVelocity_deficit_eq hNext
  have hNextNonneg : 0 ≤ energyDeficit E (hW.weightedVelocity + zWeighted : WeightedVelocityL2 d) := by
    rw [hNextDeficit]
    exact energyDeficit_nonneg_of_bound _ hNext.kineticEnergy_le
  have hDv : 0 ≤ energyDeficit E hV.weightedVelocity := by
    rw [hvDeficit]
    exact hD.le
  have hsmoothClass : ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
      Real.sqrt (energyDeficit E hV.weightedVelocity) := by
    rwa [hvDeficit]
  have hdeficitClass : |energyDeficit E hW.weightedVelocity - energyDeficit E hV.weightedVelocity| ≤
      energyDeficit E hV.weightedVelocity / (256 * (d : ℝ)) := by
    rwa [hwDeficit, hvDeficit]
  have hgainClass : energyDeficit E hV.weightedVelocity / (32 * (d : ℝ)) ≤
      ‖zWeighted‖ ^ 2 := by
    rwa [hvDeficit]
  have hbounds := weighted_perturbation_step_bounds hd E hV.weightedVelocity hW.weightedVelocity
    zWeighted hDv hsmoothClass hdeficitClass hgainClass hcrossActual hNextNonneg
  let G : WeightedVelocityL2 d := weightedOscillation g hg hgi
  have htestPair : inner ℝ G zWeighted =
      ∫ t in Icc b c, ∫ x : Torus d,
        Real.exp (-t) * inner ℝ (g t x) (z t x) ∂torusVolume d :=
    weightedOscillation_inner (smoothTestL2 g hg) (smoothTestL2_memLp g hg hgi)
      z hz hi b c hb hzt g (fun t _ =>
        continuousFieldL2_coeFn_ae (g t) (timeVectorField g hg.continuous t).continuous)
  have htestSmall : |inner ℝ G zWeighted| ≤ δ / 2 := by
    rw [htestPair]
    exact htest
  have hsmoothingSmall :
      |inner ℝ G (hW.weightedVelocity - hV.weightedVelocity)| ≤ δ / 2 := by
    have hden : 0 < 2 * (‖G‖ + 1) := by positivity
    have hmul : ‖hW.weightedVelocity - hV.weightedVelocity‖ * (2 * (‖G‖ + 1)) ≤ δ :=
      (le_div_iff₀ hden).mp hsmall
    calc
      _ ≤ ‖G‖ * ‖hW.weightedVelocity - hV.weightedVelocity‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖G‖ + 1) * ‖hW.weightedVelocity - hV.weightedVelocity‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ δ / 2 := by nlinarith only [hmul]
  have hsplit : hNext.weightedVelocity - hV.weightedVelocity =
      (hW.weightedVelocity - hV.weightedVelocity) + zWeighted := by
    rw [hNextClass]
    abel
  refine ⟨vNext, VNext, hNext, ?_, ?_, ?_⟩
  · have hbound := hbounds.1
    rw [hNextDeficit, hvDeficit] at hbound
    simpa only [iterationRate] using hbound
  · rw [hNextClass]
    simpa only [hvDeficit] using hbounds.2
  · change |inner ℝ G (hNext.weightedVelocity - hV.weightedVelocity)| ≤ δ
    rw [hsplit, inner_add_right]
    calc
      _ ≤ |inner ℝ G (hW.weightedVelocity - hV.weightedVelocity)| +
          |inner ℝ G zWeighted| := by
            simpa only [Real.norm_eq_abs] using
              norm_add_le (inner ℝ G (hW.weightedVelocity - hV.weightedVelocity))
                (inner ℝ G zWeighted)
      _ ≤ δ / 2 + δ / 2 := add_le_add hsmoothingSmall htestSmall
      _ = δ := by ring

end AdmissibleEuler.PairingPerturbation

namespace AdmissibleEuler

open MeasureTheory Set LocalizedWeightedPerturbation

/-- The actual quantitative perturbation step with an arbitrarily small
pairing increment against one smooth field of finite weighted energy.
The original contraction rate and norm increment bound hold for the same
successor, including the zero-deficit case. -/
theorem IsSubsolution.exists_perturbation_step_pairing {d : ℕ} (hd : 1 < d)
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (g : ℝ → Torus d → SpatialVector d) (hg : IsSmoothSpaceTime g)
    (hgi : Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) * ‖g p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d)
      (hW : IsSubsolution u₀ E w W),
      energyDeficit E (fun t => (w t : VelocityL2 d)) ≤
          iterationRate d * energyDeficit E (fun t => (v t : VelocityL2 d)) ∧
        ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
          3 * Real.sqrt (energyDeficit E (fun t => (v t : VelocityL2 d))) ∧
        |inner ℝ (weightedOscillation g hg hgi)
          (hW.weightedVelocity - hV.weightedVelocity)| ≤ δ := by
  by_cases hzero : energyDeficit E (fun t => (v t : VelocityL2 d)) = 0
  · refine ⟨v, V, hV, ?_, ?_, ?_⟩
    · simp only [hzero, mul_zero, le_refl]
    · simp only [hzero, sub_self, norm_zero, Real.sqrt_zero, mul_zero, le_refl]
    · simpa only [sub_self, inner_zero_right, abs_zero] using hδ.le
  · have hpos : 0 < energyDeficit E (fun t => (v t : VelocityL2 d)) :=
      lt_of_le_of_ne (energyDeficit_nonneg_of_bound _ hV.kineticEnergy_le) (Ne.symm hzero)
    have htol : 0 < δ / (2 * (‖weightedOscillation g hg hgi‖ + 1)) := by
      exact div_pos hδ (by positivity)
    obtain ⟨a, b, c, w, W, hW, f, A, ha, hab, hbc, _hprefix, hf, hA,
        hwf, hWA, hsym, hR, htrace, hdist, hdeficit, hmass, hsmall⟩ :=
      hV.exists_smoothing_close hd hpos htol
    have hsubset : Icc b c ×ˢ (univ : Set (Torus d)) ⊆
        Ioi a ×ˢ (univ : Set (Torus d)) := by
      intro p hp
      exact ⟨hab.trans_le hp.1.1, hp.2⟩
    obtain ⟨vNext, VNext, hNext, hdrop, hinc, hpair⟩ :=
      PairingPerturbation.exists_successor_of_smoothing_pairing hd hV hpos w W hW
        b c (ha.trans hab) hbc f (hf.mono hsubset) A (hA.mono hsubset)
        (fun t ht => hwf t (hab.trans_le ht.1))
        (fun t ht => hWA t (hab.trans_le ht.1))
        (fun t ht => hsym t (hab.trans_le ht.1))
        (fun t ht => hR t (hab.trans_le ht.1))
        (fun t ht => htrace t (hab.trans_le ht.1)) hmass hdist hdeficit
        g hg hgi hδ hsmall
    exact ⟨vNext, VNext, hNext, hdrop, hinc, hpair⟩

end AdmissibleEuler

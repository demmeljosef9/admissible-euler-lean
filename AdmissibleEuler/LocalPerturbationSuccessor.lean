module

public import AdmissibleEuler.LocalOscillation
public import AdmissibleEuler.LocalizedWeightedPerturbation
public import AdmissibleEuler.PerturbationStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The actual perturbation successor from supplied smoothing data

Given the actual original and smoothed subsolutions and the specified
outputs of source Lemma 3 on one closed positive-time cylinder, this module
constructs the localized wave internally using the proved source Lemma 4.
It adds that same smooth velocity and signed stress density to the smoothed
pair and proves every field of the existing subsolution predicate.

The exact local Reynolds trace converts the wave gain into the original
deficit lower bound. The actual weighted class of the constructed successor
is the sum used by the proved perturbation arithmetic. Its nonnegative
deficit is derived from its subsolution energy bound. This yields exactly
the source contraction and increment constants for that same successor.

This is conditional on the displayed actual smoothing outputs. It does
not assert the full smoothing lemma or the zero-deficit branch of Lemma 5.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.LocalPerturbationSuccessor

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

/-- Construct the actual source perturbation successor from the displayed
actual smoothing outputs. The same internally constructed localized wave
gives a genuine successor subsolution and both exact Lemma 5 estimates. -/
theorem exists_successor_of_smoothing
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
      energyDeficit E (fun t => (v t : VelocityL2 d)) / (256 * (d : ℝ))) :
    ∃ (vNext : ℝ → SolenoidalL2 d) (VNext : ℝ → MatrixSignedMeasure d)
      (hNext : IsSubsolution u₀ E vNext VNext),
      energyDeficit E (fun t => (vNext t : VelocityL2 d)) ≤
          (1 - 1 / (128 * (d : ℝ))) * energyDeficit E (fun t => (v t : VelocityL2 d)) ∧
        ‖hNext.weightedVelocity - hV.weightedVelocity‖ ≤
          3 * Real.sqrt (energyDeficit E (fun t => (v t : VelocityL2 d))) := by
  obtain ⟨z, Z, hz, hZ, _hzcompact, _hZcompact, hzt, hZt, hZsym, hdiv,
      heq, hZtrace, hpositive, hi, hgain, hcross⟩ :=
    exists_local_oscillation hd b c hb hbc
      (fun p => f p.1 p.2) hf (fun p => A p.1 p.2) hA
      (fun p hp => hsym p.1 hp.1 p.2) (fun p hp => hR p.1 hp.1 p.2)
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
  refine ⟨vNext, VNext, hNext, ?_, ?_⟩
  · have hbound := hbounds.1
    rw [hNextDeficit, hvDeficit] at hbound
    simpa only [iterationRate] using hbound
  · rw [hNextClass]
    simpa only [hvDeficit] using hbounds.2

end AdmissibleEuler.LocalPerturbationSuccessor

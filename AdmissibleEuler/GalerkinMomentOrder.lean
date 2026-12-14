module

public import AdmissibleEuler.GalerkinMomentLowerBound
public import AdmissibleEuler.PolarizationCombination
public import AdmissibleEuler.KernelOrder
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Domination of the actual velocity product measure

The positive-defect argument in source Lemma 1 compares the directional
velocity density with the same common finite polarization limits. The
localized lower bound and the exact positive/negative Galerkin balance
give this comparison as an order of genuine positive space-time measures.

The negative combination is first shown to be bounded by the positive
combination in the limit. Its bounded-continuous test integrals are finite,
so extended-nonnegative-real subtraction can then be cancelled without
losing that order condition. No weak limit for an arbitrary directional
measure, extra subsequence, or joint representative of the limiting
velocity is assumed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory

/-- The actual directional velocity product measure is dominated by the
same limiting polarization combination, with its negative part moved to
the left. Every direction uses precisely the supplied common witnesses. -/
theorem galerkin_velocityDirectional_compProd_add_negative_le_positive
    {d : ℕ} (u₀ : SolenoidalL2 d)
    (v : ℝ → SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hv : Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)))
    (hE : ∀ t, kineticEnergy (v t : VelocityL2 d) ≤
      kineticEnergy (u₀ : VelocityL2 d))
    (hweak : ∀ t, Tendsto (fun n =>
      toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d (η n) u₀ t)) atTop
        (𝓝 (toWeakSpace ℝ (SolenoidalL2 d) (v t))))
    (hlim : ∀ k, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection k)) atTop (𝓝 (ν k)))
    (a : SpatialVector d) :
    weightedTimeVolume ⊗ₘ velocityDirectionalKernel v hv a +
        (polarizationNegativeCombination a ν : Measure (ℝ × Torus d)) ≤
      (polarizationPositiveCombination a ν : Measure (ℝ × Torus d)) := by
  let M : ℕ → FiniteMeasure (ℝ × Torus d) := fun n =>
    galerkinDirectionalMoment d (η n) u₀ a
  let ρ : ℕ → MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d) :=
    fun n k => galerkinDirectionalMoment d (η n) u₀ (spatialPolarizationDirection k)
  let Ps : ℕ → FiniteMeasure (ℝ × Torus d) := fun n =>
    polarizationPositiveCombination a (ρ n)
  let Ns : ℕ → FiniteMeasure (ℝ × Torus d) := fun n =>
    polarizationNegativeCombination a (ρ n)
  let P : FiniteMeasure (ℝ × Torus d) := polarizationPositiveCombination a ν
  let N : FiniteMeasure (ℝ × Torus d) := polarizationNegativeCombination a ν
  have hP : Tendsto Ps atTop (𝓝 P) :=
    (galerkinPolarizationCombinations_tendsto u₀ η ν hlim a).1
  have hN : Tendsto Ns atTop (𝓝 N) :=
    (galerkinPolarizationCombinations_tendsto u₀ η ν hlim a).2
  have hbalance (n : ℕ) : M n + Ns n = Ps n :=
    galerkinDirectionalMoment_polarization_balance d (η n) u₀ a
  have hpre (n : ℕ) : (Ns n : Measure (ℝ × Torus d)) ≤
      (Ps n : Measure (ℝ × Torus d)) := by
    calc
      (Ns n : Measure (ℝ × Torus d)) ≤
          (M n : Measure (ℝ × Torus d)) + (Ns n : Measure (ℝ × Torus d)) := by
        apply Measure.le_iff.mpr
        intro s hs
        rw [Measure.add_apply]
        exact le_add_of_nonneg_left
          (show (0 : ℝ≥0∞) ≤ (M n : Measure (ℝ × Torus d)) s from bot_le)
      _ = (Ps n : Measure (ℝ × Torus d)) := by
        simpa only [FiniteMeasure.toMeasure_add] using
          congrArg (fun μ : FiniteMeasure (ℝ × Torus d) =>
            (μ : Measure (ℝ × Torus d))) (hbalance n)
  have hNP : (N : Measure (ℝ × Torus d)) ≤ (P : Measure (ℝ × Torus d)) :=
    finiteMeasure_le_of_weak_limits Ns Ps N P hN hP hpre
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  letI : IsFiniteKernel (velocityDirectionalKernel v hv a) :=
    velocityDirectionalKernel_isFinite v hv a E hE
  let K : FiniteMeasure (ℝ × Torus d) :=
    ⟨weightedTimeVolume ⊗ₘ velocityDirectionalKernel v hv a, inferInstance⟩
  suffices h : ((K + N : FiniteMeasure (ℝ × Torus d)) :
      Measure (ℝ × Torus d)) ≤ (P : Measure (ℝ × Torus d)) by
    change (K : Measure (ℝ × Torus d)) + (N : Measure (ℝ × Torus d)) ≤
      (P : Measure (ℝ × Torus d)) at h
    exact h
  apply finiteMeasure_le_of_forall_lintegral_le (K + N) P
  intro g
  let I : FiniteMeasure (ℝ × Torus d) → ℝ≥0∞ := fun μ =>
    ∫⁻ p, (g p : ℝ≥0∞) ∂(μ : Measure (ℝ × Torus d))
  have hfinite (μ : FiniteMeasure (ℝ × Torus d)) : I μ ≠ ∞ :=
    (BoundedContinuousFunction.lintegral_lt_top_of_nnreal
      (μ : Measure (ℝ × Torus d)) g).ne
  have hPlim : Tendsto (fun n => I (Ps n)) atTop (𝓝 (I P)) :=
    FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hP g
  have hNlim : Tendsto (fun n => I (Ns n)) atTop (𝓝 (I N)) :=
    FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hN g
  have hscalar (n : ℕ) : I (M n) + I (Ns n) = I (Ps n) := by
    simpa only [I, FiniteMeasure.toMeasure_add, lintegral_add_measure] using
      congrArg I (hbalance n)
  have hsub (n : ℕ) : I (M n) = I (Ps n) - I (Ns n) :=
    ENNReal.eq_sub_of_add_eq (hfinite (Ns n)) (hscalar n)
  have hMlim : Tendsto (fun n => I (M n)) atTop (𝓝 (I P - I N)) := by
    simp_rw [hsub]
    exact ENNReal.Tendsto.sub hPlim hNlim (Or.inr (hfinite N))
  have hK : I K ≤ Filter.liminf (fun n => I (M n)) atTop :=
    galerkin_velocityDirectional_lintegral_le_liminf u₀ v η hv hE hweak a g
  have hKsub : I K ≤ I P - I N := by
    simpa only [hMlim.liminf_eq] using hK
  have htestNP : I N ≤ I P := lintegral_mono' hNP le_rfl
  have hadd : I K + I N ≤ I P :=
    (ENNReal.le_sub_iff_add_le_right (hfinite N) htestNP).mp hKsub
  simpa only [I, FiniteMeasure.toMeasure_add, lintegral_add_measure] using hadd

end AdmissibleEuler

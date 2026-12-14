module

public import AdmissibleEuler.WeightedMomentMarginal
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Disintegration of the common positive moment limits

We disintegrate one genuine finite trace measure. Its time marginal is
rebased to the actual exponential time measure by a bounded version of
its Radon--Nikodym derivative. Every positive directional measure is then
obtained from this same conditional kernel by its bounded trace-relative
Radon--Nikodym derivative. There is no density assumption in space.

Clipping changes the Radon--Nikodym derivatives only on the appropriate
null sets. It gives finite kernels at every time, including exceptional
times, while preserving the original space-time measures exactly. The
diagonal sum equals the trace kernel almost everywhere as a measure,
by uniqueness of finite-kernel disintegration. Hence the exact joint
trace budget survives, with no dimension factor.

This is the positive-measure disintegration step in Lemma 1. Reconstruction
of a symmetric signed matrix field, its positivity and the limiting weak
equation are separate obligations.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory MeasureTheory

/-- A bounded representative of a Radon--Nikodym derivative. Correctness
under domination is proved below; it is not assumed by this definition. -/
def cappedRnDeriv {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) (C : ℝ≥0) : α → ℝ≥0∞ :=
  fun x => min (ν.rnDeriv μ x) (C : ℝ≥0∞)

private theorem cappedRnDeriv_measurable {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) (C : ℝ≥0) : Measurable (cappedRnDeriv ν μ C) :=
  (Measure.measurable_rnDeriv ν μ).min measurable_const

/-- Measure domination supplies the bound on the actual RN derivative.
Consequently clipping preserves it almost everywhere. -/
theorem cappedRnDeriv_eq_ae {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) [IsFiniteMeasure μ] (C : ℝ≥0)
    (hle : ν ≤ C • μ) : cappedRnDeriv ν μ C =ᵐ[μ] ν.rnDeriv μ := by
  have hRN : ν.rnDeriv μ ≤ᵐ[μ] fun _ => (C : ℝ≥0∞) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measure.measurable_rnDeriv ν μ) fun s _hs _hfin => ?_
    calc
      (∫⁻ x in s, ν.rnDeriv μ x ∂μ) ≤ ν s :=
        Measure.setLIntegral_rnDeriv_le s
      _ ≤ (C • μ) s := hle s
      _ = ∫⁻ _x in s, (C : ℝ≥0∞) ∂μ := by simp
  filter_upwards [hRN] with x hx
  exact min_eq_left hx

/-- The clipped density reconstructs the full dominated measure,
including any parts singular with respect to unrelated spatial measures. -/
theorem withDensity_cappedRnDeriv {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) [IsFiniteMeasure ν] [IsFiniteMeasure μ] (C : ℝ≥0)
    (hle : ν ≤ C • μ) : μ.withDensity (cappedRnDeriv ν μ C) = ν := by
  have hac : ν ≪ μ := hle.absolutelyContinuous.trans
    (Measure.AbsolutelyContinuous.rfl.smul_left C)
  rw [withDensity_congr_ae (cappedRnDeriv_eq_ae ν μ C hle),
    Measure.withDensity_rnDeriv_eq ν μ hac]

section Generic

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β]
    (μ : Measure α) (ρ : Measure (α × β)) [IsFiniteMeasure ρ]
    (C : ℝ≥0)

/-- The trace conditional kernel, rebased from its own time marginal
to the specified base measure. The time density is uniformly bounded. -/
def rebasedTraceKernel : Kernel α β :=
  ρ.condKernel.withDensity (fun t _ => cappedRnDeriv ρ.fst μ C t)

instance rebasedTraceKernel_isFinite : IsFiniteKernel (rebasedTraceKernel μ ρ C) :=
  Kernel.isFiniteKernel_withDensity_of_bounded ρ.condKernel
    (B := (C : ℝ≥0∞)) ENNReal.coe_ne_top (fun _ _ => min_le_right _ _)

/-- Rebasing is an exact measure identity, justified by actual marginal
domination. It requires no pointwise choice of conditional measures. -/
theorem rebasedTraceKernel_disintegrates [IsFiniteMeasure μ]
    (hρ : ρ.fst ≤ C • μ) : μ ⊗ₘ rebasedTraceKernel μ ρ C = ρ := by
  have hg := cappedRnDeriv_measurable ρ.fst μ C
  letI : IsFiniteKernel
      (ρ.condKernel.withDensity (fun t _ => cappedRnDeriv ρ.fst μ C t)) :=
    rebasedTraceKernel_isFinite μ ρ C
  calc
    μ ⊗ₘ rebasedTraceKernel μ ρ C =
        (μ ⊗ₘ ρ.condKernel).withDensity
          (fun p => cappedRnDeriv ρ.fst μ C p.1) :=
      Measure.compProd_withDensity (hg.comp measurable_fst)
    _ = (μ.withDensity (cappedRnDeriv ρ.fst μ C)) ⊗ₘ ρ.condKernel :=
      (Measure.withDensity_compProd hg).symm
    _ = ρ.fst ⊗ₘ ρ.condKernel := by
      rw [withDensity_cappedRnDeriv ρ.fst μ C hρ]
    _ = ρ := ρ.disintegrate ρ.condKernel

/-- The exact trace budget holds at every time for this version of the
kernel; the clipping also controls exceptional times. -/
theorem rebasedTraceKernel_mass_le (t : α) :
    rebasedTraceKernel μ ρ C t Set.univ ≤ (C : ℝ≥0∞) := by
  change (ρ.condKernel.withDensity
    (fun s _ => cappedRnDeriv ρ.fst μ C s)) t Set.univ ≤ (C : ℝ≥0∞)
  rw [Kernel.withDensity_apply' (f := fun s _ => cappedRnDeriv ρ.fst μ C s)
    ρ.condKernel ((cappedRnDeriv_measurable ρ.fst μ C).comp measurable_fst)]
  simpa only [cappedRnDeriv, Measure.restrict_univ, lintegral_const, measure_univ, mul_one] using
    (min_le_right (ρ.fst.rnDeriv μ t) (C : ℝ≥0∞))

variable (ν : Measure (α × β)) (B : ℝ≥0)

/-- A directional measure is disintegrated using the same trace kernel,
with its bounded trace-relative RN density. -/
def rebasedDirectionalKernel : Kernel α β :=
  (rebasedTraceKernel μ ρ C).withDensity
    (fun t x => cappedRnDeriv ν ρ B (t, x))

instance rebasedDirectionalKernel_isFinite :
    IsFiniteKernel (rebasedDirectionalKernel μ ρ C ν B) :=
  Kernel.isFiniteKernel_withDensity_of_bounded (rebasedTraceKernel μ ρ C)
    (B := (B : ℝ≥0∞)) ENNReal.coe_ne_top (fun _ _ => min_le_right _ _)

/-- The full directional space-time measure is reconstructed over the
chosen time measure, using only the two actual domination inequalities. -/
theorem rebasedDirectionalKernel_disintegrates [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hρ : ρ.fst ≤ C • μ) (hν : ν ≤ B • ρ) :
    μ ⊗ₘ rebasedDirectionalKernel μ ρ C ν B = ν := by
  letI : IsFiniteKernel ((rebasedTraceKernel μ ρ C).withDensity
      (fun t x => cappedRnDeriv ν ρ B (t, x))) :=
    rebasedDirectionalKernel_isFinite μ ρ C ν B
  calc
    μ ⊗ₘ rebasedDirectionalKernel μ ρ C ν B =
        (μ ⊗ₘ rebasedTraceKernel μ ρ C).withDensity (cappedRnDeriv ν ρ B) :=
      Measure.compProd_withDensity (cappedRnDeriv_measurable ν ρ B)
    _ = ρ.withDensity (cappedRnDeriv ν ρ B) := by
      rw [rebasedTraceKernel_disintegrates μ ρ C hρ]
    _ = ν := withDensity_cappedRnDeriv ν ρ B hν

/-- The directional kernel is dominated by the same trace kernel at
every time, as an inequality of measures rather than merely total masses. -/
theorem rebasedDirectionalKernel_le (t : α) :
    rebasedDirectionalKernel μ ρ C ν B t ≤ B • rebasedTraceKernel μ ρ C t := by
  change ((rebasedTraceKernel μ ρ C).withDensity
    (fun s x => cappedRnDeriv ν ρ B (s, x))) t ≤ _
  rw [Kernel.withDensity_apply (f := fun s x => cappedRnDeriv ν ρ B (s, x))
    _ (cappedRnDeriv_measurable ν ρ B)]
  calc
    (rebasedTraceKernel μ ρ C t).withDensity
        (fun x => cappedRnDeriv ν ρ B (t, x)) ≤
        (rebasedTraceKernel μ ρ C t).withDensity (fun _ => (B : ℝ≥0∞)) :=
      withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)
    _ = B • rebasedTraceKernel μ ρ C t := by
      rw [withDensity_const, Measure.coe_nnreal_smul]

private theorem finiteKernel_finsetSum {ι : Type*} (s : Finset ι)
    (κ : ι → Kernel α β) [∀ i, IsFiniteKernel (κ i)] :
    IsFiniteKernel (∑ i ∈ s, κ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (inferInstance : IsFiniteKernel (0 : Kernel α β))
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      letI := ih
      infer_instance

/-- A finite family whose sum is the trace measure has the same sum
after disintegration, outside one time-null set. The equality is of full
measures, so it controls all spatial measurable sets simultaneously. -/
theorem rebasedDirectionalKernel_sum_ae [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] (νs : ι → Measure (α × β))
    [∀ i, IsFiniteMeasure (νs i)] (hρ : ρ.fst ≤ C • μ)
    (hνs : ∀ i, νs i ≤ B • ρ) (hsum : ρ = ∑ i, νs i) :
    (fun t => ∑ i, rebasedDirectionalKernel μ ρ C (νs i) B t) =ᵐ[μ]
      rebasedTraceKernel μ ρ C := by
  classical
  let κ : ι → Kernel α β := fun i => rebasedDirectionalKernel μ ρ C (νs i) B
  letI : ∀ i, IsFiniteKernel (κ i) := fun i => rebasedDirectionalKernel_isFinite μ ρ C (νs i) B
  letI : IsFiniteKernel (∑ i, κ i) := finiteKernel_finsetSum Finset.univ κ
  have hκ (i : ι) : μ ⊗ₘ κ i = νs i :=
    rebasedDirectionalKernel_disintegrates μ ρ C (νs i) B hρ (hνs i)
  have hprod : μ ⊗ₘ (∑ i, κ i) = μ ⊗ₘ rebasedTraceKernel μ ρ C := by
    rw [rebasedTraceKernel_disintegrates μ ρ C hρ]
    calc
      μ ⊗ₘ (∑ i, κ i) = Measure.sum (fun i => μ ⊗ₘ κ i) := by
        rw [← Kernel.sum_fintype, Measure.compProd_sum_right]
      _ = ∑ i, νs i := by simp_rw [hκ]; rw [Measure.sum_fintype]
      _ = ρ := hsum.symm
  have hae := Kernel.ae_eq_of_compProd_eq hprod
  filter_upwards [hae] with t ht
  simpa only [_root_.sum_apply] using ht

end Generic

/-- The rebased trace kernel of the actual common polarization limits. -/
abbrev limitTraceKernel {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0) :
    Kernel ℝ (Torus d) :=
  rebasedTraceKernel weightedTimeVolume (polarizationTraceMoment ν : Measure (ℝ × Torus d)) (2 * E)

/-- All limiting positive directional kernels use this one trace kernel. -/
abbrev limitPolarizationKernel {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0)
    (i : MatrixPolarizationIndex d) : Kernel ℝ (Torus d) :=
  rebasedDirectionalKernel weightedTimeVolume
    (polarizationTraceMoment ν : Measure (ℝ × Torus d)) (2 * E) (ν i : Measure (ℝ × Torus d)) 4

/-- Actual disintegration of the same common Galerkin moment limits.
All reconstruction identities use the source exponential time measure;
the diagonal sum retains its exact twice-energy trace budget almost
everywhere. No additional moment or representative hypothesis is added. -/
theorem polarizationLimit_disintegration {d : ℕ}
    (u₀ : SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hlim : ∀ i, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection i)) atTop (𝓝 (ν i))) :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    (weightedTimeVolume ⊗ₘ limitTraceKernel ν E =
      (polarizationTraceMoment ν : Measure (ℝ × Torus d))) ∧
    (∀ t, limitTraceKernel ν E t Set.univ ≤ ((2 * E : ℝ≥0) : ℝ≥0∞)) ∧
    (∀ i, weightedTimeVolume ⊗ₘ limitPolarizationKernel ν E i =
      (ν i : Measure (ℝ × Torus d))) ∧
    (∀ i t, limitPolarizationKernel ν E i t ≤ (4 : ℝ≥0) • limitTraceKernel ν E t) ∧
    (∀ᵐ t ∂weightedTimeVolume,
      (∑ i : Fin d, limitPolarizationKernel ν E (Sum.inl i) t) = limitTraceKernel ν E t) := by
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  let ρ : Measure (ℝ × Torus d) := (polarizationTraceMoment ν : Measure (ℝ × Torus d))
  have hρ : ρ.fst ≤ (2 * E) • weightedTimeVolume :=
    polarizationLimit_trace_marginal_le u₀ η ν hlim
  have hν (i : MatrixPolarizationIndex d) : (ν i : Measure (ℝ × Torus d)) ≤ (4 : ℝ≥0) • ρ :=
    polarizationLimit_le_four_trace u₀ η ν hlim i
  refine ⟨rebasedTraceKernel_disintegrates weightedTimeVolume ρ (2 * E) hρ,
    rebasedTraceKernel_mass_le weightedTimeVolume ρ (2 * E),
    fun i => rebasedDirectionalKernel_disintegrates weightedTimeVolume ρ (2 * E)
      (ν i : Measure (ℝ × Torus d)) 4 hρ (hν i),
    fun i => rebasedDirectionalKernel_le weightedTimeVolume ρ (2 * E)
      (ν i : Measure (ℝ × Torus d)) 4, ?_⟩
  have hsum : ρ = ∑ i : Fin d, (ν (Sum.inl i) : Measure (ℝ × Torus d)) := by
    change (↑(∑ i : Fin d, ν (Sum.inl i)) : Measure (ℝ × Torus d)) = _
    rw [FiniteMeasure.toMeasure_sum]
  exact rebasedDirectionalKernel_sum_ae weightedTimeVolume ρ (2 * E) 4
    (fun i : Fin d => (ν (Sum.inl i) : Measure (ℝ × Torus d))) hρ
    (fun i => hν (Sum.inl i)) hsum

end AdmissibleEuler

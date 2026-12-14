module

public import AdmissibleEuler.MomentDisintegration

/-!
# Order of finite measures and their conditional spatial kernels

The positive-defect argument in source Lemma 1 first compares actual
space-time measures using nonnegative continuous tests. It then needs one
time-null set on which the full spatial measures are ordered, simultaneously
for every measurable spatial set.

The second step is proved using a bounded Radon--Nikodym density of the
smaller product measure with respect to the larger one. Reweighting the
larger kernel by this density gives a kernel bounded above pointwise by
the original kernel. Exact reconstruction and finite-kernel uniqueness
identify it almost everywhere with the smaller kernel. No spatial density
or set-dependent choice of exceptional times is introduced.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory

/-- Nonnegative bounded continuous tests determine order of actual finite
Borel measures on a metric space. Closed-set approximation and regularity
extend the test inequalities to every measurable set. -/
theorem finiteMeasure_le_of_forall_lintegral_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : FiniteMeasure X)
    (htest : ∀ g : BoundedContinuousFunction X ℝ≥0,
      (∫⁻ x, (g x : ℝ≥0∞) ∂(μ : Measure X)) ≤
        ∫⁻ x, (g x : ℝ≥0∞) ∂(ν : Measure X)) :
    (μ : Measure X) ≤ (ν : Measure X) := by
  have hclosed (K : Set X) (hK : IsClosed K) :
      (μ : Measure X) K ≤ (ν : Measure X) K :=
    le_of_tendsto_of_tendsto
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK (μ : Measure X))
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK (ν : Measure X))
      (Eventually.of_forall fun n => htest (hK.apprSeq n))
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top (μ : Measure X) s)]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => ?_
  exact (hclosed K hK).trans (measure_mono hKs)

/-- Order of finite composition-product measures gives order of their
finite kernels outside one common base-measure null set. The conclusion
is an inequality of full measures, not a separate null set for each test
or measurable set. -/
theorem finiteKernel_ae_le_of_compProd_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsFiniteMeasure μ]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η]
    (hle : μ ⊗ₘ κ ≤ μ ⊗ₘ η) :
    ∀ᵐ t ∂μ, κ t ≤ η t := by
  let f : α × β → ℝ≥0∞ :=
    cappedRnDeriv (μ ⊗ₘ κ) (μ ⊗ₘ η) 1
  have hf : Measurable f :=
    (Measure.measurable_rnDeriv (μ ⊗ₘ κ) (μ ⊗ₘ η)).min measurable_const
  let ξ : Kernel α β := η.withDensity (fun t x => f (t, x))
  letI : IsFiniteKernel ξ := Kernel.isFiniteKernel_withDensity_of_bounded η
    (B := (1 : ℝ≥0∞)) (by simp) (fun _ _ => min_le_right _ _)
  have hdom : μ ⊗ₘ κ ≤ (1 : ℝ≥0) • (μ ⊗ₘ η) := by
    simpa only [one_smul] using hle
  have hprod : μ ⊗ₘ ξ = μ ⊗ₘ κ := by
    calc
      μ ⊗ₘ ξ = (μ ⊗ₘ η).withDensity f :=
        Measure.compProd_withDensity hf
      _ = μ ⊗ₘ κ := withDensity_cappedRnDeriv (μ ⊗ₘ κ) (μ ⊗ₘ η) 1 hdom
  have heq : κ =ᵐ[μ] ξ := Kernel.ae_eq_of_compProd_eq hprod.symm
  filter_upwards [heq] with t ht
  rw [ht]
  change (η.withDensity (fun s x => f (s, x))) t ≤ η t
  rw [Kernel.withDensity_apply (f := fun s x => f (s, x)) η hf]
  calc
    (η t).withDensity (fun x => f (t, x)) ≤
        (η t).withDensity (fun _ => (1 : ℝ≥0∞)) :=
      withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)
    _ = η t := by rw [withDensity_const, one_smul]

end AdmissibleEuler

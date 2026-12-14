module

public import AdmissibleEuler.PolarizationCombination
public import AdmissibleEuler.MatrixMomentLimit
import Mathlib.Tactic.Ring

/-!
# Kernel reconstruction of the finite polarization combinations

The positive and negative coefficient combinations use the same conditional
polarization kernels as the actual limiting matrix moment. Constant
nonnegative densities make both combinations genuine finite kernels, at
every time. Their composition-products reconstruct the corresponding
finite positive combinations of the common space-time limits exactly.

The difference of their signed measures is the quadratic signed measure
of the existing symmetric one-quarter matrix reconstruction. The algebra
uses both ordered pair indices and reindexes one finite sum; it does not
identify the two ordered-pair kernels. The signed identity holds at every
time, while product reconstruction uses the original common convergence
hypothesis and the original kinetic energy.

This expands the polarization and disintegration in the lower-semicontinuity
step of source Lemma 1. It does not assert the velocity comparison or the
positivity of the Reynolds defect.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory MeasureTheory

private theorem polarizationKernel_finset_isFinite
    {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (κ : ι → Kernel α β) [∀ i, IsFiniteKernel (κ i)] :
    IsFiniteKernel (∑ i ∈ s, κ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using (inferInstance : IsFiniteKernel (0 : Kernel α β))
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      letI := ih
      infer_instance

private theorem weightedKernelCombination_isFinite
    {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype ι]
    (κ : ι → Kernel α β) [∀ i, IsFiniteKernel (κ i)] (w : ι → ℝ≥0) :
    IsFiniteKernel (∑ i, (κ i).withDensity (fun _ _ => (w i : ℝ≥0∞))) := by
  letI : ∀ i, IsFiniteKernel ((κ i).withDensity (fun _ _ => (w i : ℝ≥0∞))) :=
    fun i => Kernel.isFiniteKernel_withDensity_of_bounded (κ i)
      (f := fun _ _ => (w i : ℝ≥0∞)) (B := (w i : ℝ≥0∞))
      ENNReal.coe_ne_top (fun _ _ => le_rfl)
  exact polarizationKernel_finset_isFinite Finset.univ _

private theorem weightedKernelCombination_apply
    {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype ι]
    (κ : ι → Kernel α β) [∀ i, IsFiniteKernel (κ i)] (w : ι → ℝ≥0) (t : α) :
    (∑ i, (κ i).withDensity (fun _ _ => (w i : ℝ≥0∞))) t =
      ∑ i, w i • κ i t := by
  rw [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Kernel.withDensity_apply (f := fun _ _ => (w i : ℝ≥0∞)) (κ i) measurable_const,
    withDensity_const, Measure.coe_nnreal_smul]

private theorem weightedKernelCombination_compProd
    {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype ι]
    (μ : Measure α) [SFinite μ] (κ : ι → Kernel α β)
    [∀ i, IsFiniteKernel (κ i)] (w : ι → ℝ≥0) :
    μ ⊗ₘ (∑ i, (κ i).withDensity (fun _ _ => (w i : ℝ≥0∞))) =
      ∑ i, w i • (μ ⊗ₘ κ i) := by
  let ξ : ι → Kernel α β := fun i =>
    (κ i).withDensity (fun _ _ => (w i : ℝ≥0∞))
  letI : ∀ i, IsFiniteKernel (ξ i) := fun i =>
    Kernel.isFiniteKernel_withDensity_of_bounded (κ i)
      (f := fun _ _ => (w i : ℝ≥0∞)) (B := (w i : ℝ≥0∞))
      ENNReal.coe_ne_top (fun _ _ => le_rfl)
  change μ ⊗ₘ (∑ i, ξ i) = _
  calc
    _ = Measure.sum (fun i => μ ⊗ₘ ξ i) := by
      rw [← Kernel.sum_fintype, Measure.compProd_sum_right]
    _ = ∑ i, w i • (μ ⊗ₘ κ i) := by
      rw [Measure.sum_fintype]
      apply Finset.sum_congr rfl
      intro i _
      change μ ⊗ₘ ((κ i).withDensity (fun _ _ => (w i : ℝ≥0∞))) = _
      rw [Measure.compProd_withDensity (g := fun _ _ => (w i : ℝ≥0∞)) measurable_const,
        withDensity_const, Measure.coe_nnreal_smul]

private theorem weightedKernelCombination_disintegrates
    {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype ι]
    (μ : Measure α) [SFinite μ] (κ : ι → Kernel α β)
    [∀ i, IsFiniteKernel (κ i)] (ν : ι → FiniteMeasure (α × β))
    (hκ : ∀ i, μ ⊗ₘ κ i = (ν i : Measure (α × β))) (w : ι → ℝ≥0) :
    μ ⊗ₘ (∑ i, (κ i).withDensity (fun _ _ => (w i : ℝ≥0∞))) =
      (↑(∑ i, w i • ν i) : Measure (α × β)) := by
  calc
    _ = ∑ i, w i • (μ ⊗ₘ κ i) := weightedKernelCombination_compProd μ κ w
    _ = ∑ i, w i • (ν i : Measure (α × β)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun m : Measure (α × β) => w i • m) (hκ i)
    _ = (↑(∑ i, w i • ν i) : Measure (α × β)) := by
      symm
      calc
        _ = ∑ i, (↑(w i • ν i) : Measure (α × β)) := FiniteMeasure.toMeasure_sum
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          exact FiniteMeasure.toMeasure_smul (w i) (ν i)

/-- The positive coefficient combination of the same conditional moment
kernels, using a constant nonnegative density in every summand. -/
def limitPolarizationPositiveKernel {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0)
    (a : SpatialVector d) : Kernel ℝ (Torus d) :=
  ∑ k, (limitPolarizationKernel ν E k).withDensity
    (fun _ _ => (Real.toNNReal (polarizationCoefficient a k) : ℝ≥0∞))

/-- The negative coefficient combination is also a genuine positive
kernel; subtraction is used only after conversion to signed measures. -/
def limitPolarizationNegativeKernel {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0)
    (a : SpatialVector d) : Kernel ℝ (Torus d) :=
  ∑ k, (limitPolarizationKernel ν E k).withDensity
    (fun _ _ => (Real.toNNReal (-polarizationCoefficient a k) : ℝ≥0∞))

instance limitPolarizationPositiveKernel_isFinite {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0)
    (a : SpatialVector d) : IsFiniteKernel (limitPolarizationPositiveKernel ν E a) :=
  weightedKernelCombination_isFinite (limitPolarizationKernel ν E)
    (fun k => Real.toNNReal (polarizationCoefficient a k))

instance limitPolarizationNegativeKernel_isFinite {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0)
    (a : SpatialVector d) : IsFiniteKernel (limitPolarizationNegativeKernel ν E a) :=
  weightedKernelCombination_isFinite (limitPolarizationKernel ν E)
    (fun k => Real.toNNReal (-polarizationCoefficient a k))

/-- Every positive-combination slice is the literal finite sum of the
same spatial conditional measures with the positive coefficient weights. -/
theorem limitPolarizationPositiveKernel_apply {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0)
    (a : SpatialVector d) (t : ℝ) :
    limitPolarizationPositiveKernel ν E a t =
      ∑ k, Real.toNNReal (polarizationCoefficient a k) • limitPolarizationKernel ν E k t :=
  weightedKernelCombination_apply (limitPolarizationKernel ν E)
    (fun k => Real.toNNReal (polarizationCoefficient a k)) t

/-- Every negative-combination slice has the corresponding exact
positive-measure sum, including exceptional disintegration times. -/
theorem limitPolarizationNegativeKernel_apply {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0)
    (a : SpatialVector d) (t : ℝ) :
    limitPolarizationNegativeKernel ν E a t =
      ∑ k, Real.toNNReal (-polarizationCoefficient a k) • limitPolarizationKernel ν E k t :=
  weightedKernelCombination_apply (limitPolarizationKernel ν E)
    (fun k => Real.toNNReal (-polarizationCoefficient a k)) t

/-- Both products reconstruct the actual positive and negative finite
combinations of the common limits. The energy and convergence hypothesis
are exactly those of the existing polarization disintegration. -/
theorem limitPolarizationCombinations_disintegrate {d : ℕ}
    (u₀ : SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hlim : ∀ k, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection k)) atTop (𝓝 (ν k))) (a : SpatialVector d) :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    (weightedTimeVolume ⊗ₘ limitPolarizationPositiveKernel ν E a =
      (polarizationPositiveCombination a ν : Measure (ℝ × Torus d))) ∧
    (weightedTimeVolume ⊗ₘ limitPolarizationNegativeKernel ν E a =
      (polarizationNegativeCombination a ν : Measure (ℝ × Torus d))) := by
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  have hκ : ∀ k, weightedTimeVolume ⊗ₘ limitPolarizationKernel ν E k =
      (ν k : Measure (ℝ × Torus d)) :=
    (polarizationLimit_disintegration u₀ η ν hlim).2.2.1
  constructor
  · exact weightedKernelCombination_disintegrates weightedTimeVolume
      (limitPolarizationKernel ν E) ν hκ
      (fun k => Real.toNNReal (polarizationCoefficient a k))
  · exact weightedKernelCombination_disintegrates weightedTimeVolume
      (limitPolarizationKernel ν E) ν hκ
      (fun k => Real.toNNReal (-polarizationCoefficient a k))

private theorem finiteMeasureCombination_real
    {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)] (w : ι → ℝ≥0) (s : Set X) :
    (∑ i, w i • μ i).real s = ∑ i, (w i : ℝ) * (μ i).real s := by
  change ((∑ i, w i • μ i) s).toReal = _
  rw [Measure.finsetSum_apply]
  calc
    _ = ∑ i, ((w i • μ i) s).toReal :=
      ENNReal.toReal_sum (fun i _ => measure_ne_top (w i • μ i) s)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact measureReal_nnreal_smul_apply (w i)

private theorem real_toNNReal_sub (c : ℝ) :
    (Real.toNNReal c : ℝ) - (Real.toNNReal (-c) : ℝ) = c := by
  by_cases hc : 0 ≤ c
  · rw [Real.coe_toNNReal c hc, Real.toNNReal_of_nonpos (neg_nonpos.mpr hc)]
    simp
  · have hc' : c ≤ 0 := (lt_of_not_ge hc).le
    rw [Real.toNNReal_of_nonpos hc', Real.coe_toNNReal (-c) (neg_nonneg.mpr hc')]
    simp

private theorem polarizationCoefficient_quarter_sum {d : ℕ}
    (a : SpatialVector d) (r : MatrixPolarizationIndex d → ℝ) :
    (∑ k, polarizationCoefficient a k * r k) =
      ∑ i : Fin d, ∑ j : Fin d, (a i * a j) *
        ((1 / 4 : ℝ) * (r (Sum.inr (i, j)) + r (Sum.inr (j, i)) -
          2 * r (Sum.inl i) - 2 * r (Sum.inl j))) := by
  have htranspose :
      (∑ i : Fin d, ∑ j : Fin d, (a i * a j) * r (Sum.inr (j, i))) =
        ∑ i : Fin d, ∑ j : Fin d, (a i * a j) * r (Sum.inr (i, j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdiag :
      (∑ i : Fin d, ∑ j : Fin d, (a i * a j) * r (Sum.inl i)) =
        ∑ i : Fin d, (a i * ∑ j : Fin d, a j) * r (Sum.inl i) := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ j : Fin d, (a i * r (Sum.inl i)) * a j := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [← Finset.mul_sum]
        ring
  have hdiag' :
      (∑ i : Fin d, ∑ j : Fin d, (a i * a j) * r (Sum.inl j)) =
        ∑ i : Fin d, (a i * ∑ j : Fin d, a j) * r (Sum.inl i) := by
    calc
      _ = ∑ i : Fin d, ∑ j : Fin d, (a j * a i) * r (Sum.inl i) :=
        Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin d, (a i * a j) * r (Sum.inl i) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := hdiag
  have hcoeff : (∑ k, polarizationCoefficient a k * r k) =
      -(∑ i : Fin d, (a i * ∑ j : Fin d, a j) * r (Sum.inl i)) +
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          (a i * a j) * r (Sum.inr (i, j))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [polarizationCoefficient, neg_mul, Finset.sum_neg_distrib]
    congr 1
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hquarter :
      (∑ i : Fin d, ∑ j : Fin d, (a i * a j) *
        ((1 / 4 : ℝ) * (r (Sum.inr (i, j)) + r (Sum.inr (j, i)) -
          2 * r (Sum.inl i) - 2 * r (Sum.inl j)))) =
      -(∑ i : Fin d, (a i * ∑ j : Fin d, a j) * r (Sum.inl i)) +
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          (a i * a j) * r (Sum.inr (i, j))) := by
    calc
      _ = ∑ i : Fin d, ∑ j : Fin d,
          ((1 / 4 : ℝ) * ((a i * a j) * r (Sum.inr (i, j))) +
            (1 / 4 : ℝ) * ((a i * a j) * r (Sum.inr (j, i))) -
            (1 / 2 : ℝ) * ((a i * a j) * r (Sum.inl i)) -
            (1 / 2 : ℝ) * ((a i * a j) * r (Sum.inl j))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (1 / 4 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
            (a i * a j) * r (Sum.inr (i, j))) +
          (1 / 4 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
            (a i * a j) * r (Sum.inr (j, i))) -
          (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
            (a i * a j) * r (Sum.inl i)) -
          (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
            (a i * a j) * r (Sum.inl j)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = _ := by
        rw [htranspose, hdiag, hdiag']
        ring
  exact hcoeff.trans hquarter.symm

/-- The signed difference of the two actual finite kernel combinations
is precisely the quadratic signed measure of the same limiting matrix.
The identity uses the symmetric one-quarter formula and is valid at every
time without equating the two ordered-pair kernels. -/
theorem limitPolarizationKernel_quadratic_difference {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0)
    (a : SpatialVector d) (t : ℝ) :
    (limitPolarizationPositiveKernel ν E a t).toSignedMeasure -
        (limitPolarizationNegativeKernel ν E a t).toSignedMeasure =
      matrixQuadraticSignedMeasure (limitMatrixMoment ν E t) (fun i => a i) := by
  ext s hs
  rw [_root_.sub_apply, Measure.toSignedMeasure_apply_measurable hs,
    Measure.toSignedMeasure_apply_measurable hs]
  calc
    _ = (∑ k, (Real.toNNReal (polarizationCoefficient a k) : ℝ) *
          (limitPolarizationKernel ν E k t).real s) -
        (∑ k, (Real.toNNReal (-polarizationCoefficient a k) : ℝ) *
          (limitPolarizationKernel ν E k t).real s) := by
      rw [limitPolarizationPositiveKernel_apply ν E a t,
        limitPolarizationNegativeKernel_apply ν E a t]
      exact congrArg₂ (fun x y : ℝ => x - y)
        (finiteMeasureCombination_real (fun k => limitPolarizationKernel ν E k t)
          (fun k => Real.toNNReal (polarizationCoefficient a k)) s)
        (finiteMeasureCombination_real (fun k => limitPolarizationKernel ν E k t)
          (fun k => Real.toNNReal (-polarizationCoefficient a k)) s)
    _ = ∑ k, polarizationCoefficient a k * (limitPolarizationKernel ν E k t).real s := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [← sub_mul, real_toNNReal_sub (polarizationCoefficient a k)]
    _ = ∑ i : Fin d, ∑ j : Fin d, (a i * a j) *
        ((1 / 4 : ℝ) * ((limitPolarizationKernel ν E (Sum.inr (i, j)) t).real s +
          (limitPolarizationKernel ν E (Sum.inr (j, i)) t).real s -
          2 * (limitPolarizationKernel ν E (Sum.inl i) t).real s -
          2 * (limitPolarizationKernel ν E (Sum.inl j) t).real s)) :=
      polarizationCoefficient_quarter_sum a (fun k => (limitPolarizationKernel ν E k t).real s)
    _ = matrixQuadraticSignedMeasure (limitMatrixMoment ν E t) (fun i => a i) s := by
      simp only [matrixQuadraticSignedMeasure, limitMatrixMoment, _root_.sum_apply,
        _root_.smul_apply, _root_.add_apply, _root_.sub_apply, smul_eq_mul,
        Measure.toSignedMeasure_apply_measurable hs]

end AdmissibleEuler

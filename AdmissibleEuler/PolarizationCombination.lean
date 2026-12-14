module

public import AdmissibleEuler.WeightedMomentTightness
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Finite positive combinations for an arbitrary quadratic direction

The positive-defect argument in source Lemma 1 tests every real direction,
whereas the common moment extraction uses only coordinate and ordered
pair-sum directions. The coefficients below express an arbitrary square
in that same finite family. Splitting each coefficient into its positive
and negative parts gives an equality of genuine positive measures.

The ordered pair coefficient is `a_i * a_j / 2`, and the coordinate
coefficient is `-a_i * sum_j a_j`. These are the coefficients obtained by
collecting the terms of the symmetric one-quarter matrix polarization.
No additional subsequence or weak limit in an arbitrary direction is
postulated. Both finite positive combinations converge along the existing
common moment sequence. The lower-semicontinuity inequality and the kernel
comparison remain separate steps.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

/-- Coefficients of an arbitrary quadratic direction in the existing
coordinate and ordered pair-sum family. -/
def polarizationCoefficient {d : ℕ} (a : SpatialVector d) :
    MatrixPolarizationIndex d → ℝ
  | Sum.inl i => -(a i * ∑ j : Fin d, a j)
  | Sum.inr p => a p.1 * a p.2 / 2

/-- The positive part of the finite polarization combination, formed
with nonnegative scalars and genuine finite positive measures. -/
def polarizationPositiveCombination {X : Type*} [MeasurableSpace X] {d : ℕ}
    (a : SpatialVector d) (ρ : MatrixPolarizationIndex d → FiniteMeasure X) :
    FiniteMeasure X :=
  ∑ k, Real.toNNReal (polarizationCoefficient a k) • ρ k

/-- The negative part is also a finite positive measure; it is moved to
the other side of the polarization identity without subtracting measures. -/
def polarizationNegativeCombination {X : Type*} [MeasurableSpace X] {d : ℕ}
    (a : SpatialVector d) (ρ : MatrixPolarizationIndex d → FiniteMeasure X) :
    FiniteMeasure X :=
  ∑ k, Real.toNNReal (-polarizationCoefficient a k) • ρ k

private theorem coordinate_polarization_sum {ι : Type*} [Fintype ι]
    (a z : ι → ℝ) :
    (∑ i, -(a i * ∑ j, a j) * z i ^ 2) +
      (∑ i, ∑ j, a i * a j / 2 * (z i + z j) ^ 2) =
      (∑ i, a i * z i) ^ 2 := by
  have hdiag : (∑ i, -(a i * ∑ j, a j) * z i ^ 2) =
      -((∑ j, a j) * ∑ i, a i * z i ^ 2) := by
    calc
      _ = ∑ i, -((∑ j, a j) * (a i * z i ^ 2)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_neg_distrib, Finset.mul_sum]
  have hrow (i : ι) : (∑ j, a i * a j / 2 * (z i + z j) ^ 2) =
      (a i * z i) * (∑ j, a j * z j) +
        ((1 / 2 : ℝ) * (a i * z i ^ 2)) * (∑ j, a j) +
        ((1 / 2 : ℝ) * a i) * (∑ j, a j * z j ^ 2) := by
    calc
      _ = ∑ j, ((a i * z i) * (a j * z j) +
          ((1 / 2 : ℝ) * (a i * z i ^ 2)) * a j +
          ((1 / 2 : ℝ) * a i) * (a j * z j ^ 2)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hpair : (∑ i, ∑ j, a i * a j / 2 * (z i + z j) ^ 2) =
      (∑ i, a i * z i) ^ 2 + (∑ j, a j) * (∑ i, a i * z i ^ 2) := by
    simp_rw [hrow]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hdiag, hpair]
  ring

/-- The actual Euclidean directional square is the signed polynomial in
the fixed finite polarization family, with ordered pair indices. -/
theorem polarizationCoefficient_quadratic {d : ℕ} (a z : SpatialVector d) :
    (∑ k : MatrixPolarizationIndex d, polarizationCoefficient a k *
      (inner ℝ (spatialPolarizationDirection k) z) ^ 2) = (inner ℝ a z) ^ 2 := by
  have hsingle (i : Fin d) : inner ℝ (EuclideanSpace.single i 1) z = z i := by
    simp [EuclideanSpace.inner_single_left]
  have hinner : inner ℝ a z = ∑ i : Fin d, a i * z i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hinner]
  simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type, polarizationCoefficient,
    spatialPolarizationDirection, inner_add_left, hsingle] using
    coordinate_polarization_sum (fun i : Fin d => a i) (fun i : Fin d => z i)

private theorem real_toNNReal_balance (c : ℝ) :
    (Real.toNNReal c : ℝ) = c + (Real.toNNReal (-c) : ℝ) := by
  by_cases hc : 0 ≤ c
  · rw [Real.coe_toNNReal c hc, Real.toNNReal_of_nonpos (neg_nonpos.mpr hc)]
    simp
  · have hc' : c ≤ 0 := (lt_of_not_ge hc).le
    rw [Real.toNNReal_of_nonpos hc', Real.coe_toNNReal (-c) (neg_nonneg.mpr hc')]
    simp

/-- Moving the negative coefficient terms to the left gives an exact
identity between nonnegative quadratic polynomials. -/
theorem polarization_square_balance {d : ℕ} (a z : SpatialVector d) :
    (inner ℝ a z) ^ 2 +
      (∑ k : MatrixPolarizationIndex d,
        (Real.toNNReal (-polarizationCoefficient a k) : ℝ) *
          (inner ℝ (spatialPolarizationDirection k) z) ^ 2) =
      ∑ k : MatrixPolarizationIndex d,
        (Real.toNNReal (polarizationCoefficient a k) : ℝ) *
          (inner ℝ (spatialPolarizationDirection k) z) ^ 2 := by
  rw [← polarizationCoefficient_quadratic a z, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_toNNReal_balance (polarizationCoefficient a k)]
  ring

private theorem polarization_density_balance {d : ℕ} (a z : SpatialVector d) :
    ENNReal.ofReal ((inner ℝ a z) ^ 2) +
      (∑ k : MatrixPolarizationIndex d,
        (Real.toNNReal (-polarizationCoefficient a k) : ℝ≥0∞) *
          ENNReal.ofReal ((inner ℝ (spatialPolarizationDirection k) z) ^ 2)) =
      ∑ k : MatrixPolarizationIndex d,
        (Real.toNNReal (polarizationCoefficient a k) : ℝ≥0∞) *
          ENNReal.ofReal ((inner ℝ (spatialPolarizationDirection k) z) ^ 2) := by
  have hmul (c : ℝ≥0) (r : ℝ) :
      ENNReal.ofReal ((c : ℝ) * r) = (c : ℝ≥0∞) * ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (ENNReal.ofReal_mul (p := (c : ℝ)) (q := r) c.property)
  have hconvert (w : MatrixPolarizationIndex d → ℝ≥0) :
      ENNReal.ofReal (∑ k, (w k : ℝ) *
        (inner ℝ (spatialPolarizationDirection k) z) ^ 2) =
        ∑ k, (w k : ℝ≥0∞) *
          ENNReal.ofReal ((inner ℝ (spatialPolarizationDirection k) z) ^ 2) := by
    calc
      _ = ∑ k : MatrixPolarizationIndex d, ENNReal.ofReal ((w k : ℝ) *
          (inner ℝ (spatialPolarizationDirection k) z) ^ 2) :=
        ENNReal.ofReal_sum_of_nonneg (fun k _ =>
          mul_nonneg (w k).property (sq_nonneg (inner ℝ (spatialPolarizationDirection k) z)))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        exact hmul (w k) _
  have hnonneg : 0 ≤ ∑ k : MatrixPolarizationIndex d,
      (Real.toNNReal (-polarizationCoefficient a k) : ℝ) *
        (inner ℝ (spatialPolarizationDirection k) z) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
  have h := congrArg ENNReal.ofReal (polarization_square_balance a z)
  rw [ENNReal.ofReal_add (sq_nonneg _) hnonneg,
    hconvert (fun k => Real.toNNReal (-polarizationCoefficient a k)),
    hconvert (fun k => Real.toNNReal (polarizationCoefficient a k))] at h
  exact h

private theorem withDensity_finite_combination {X ι : Type*}
    [MeasurableSpace X] [Fintype ι] (μ : Measure X) (w : ι → ℝ≥0)
    (g : ι → X → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    μ.withDensity (fun x => ∑ i, (w i : ℝ≥0∞) * g i x) =
      ∑ i, w i • μ.withDensity (g i) := by
  have hweighted (i : ι) : Measurable (fun x => (w i : ℝ≥0∞) * g i x) :=
    measurable_const.mul (hg i)
  apply Measure.ext
  intro s hs
  rw [withDensity_apply _ hs, Measure.finsetSum_apply]
  rw [lintegral_finsetSum' Finset.univ (fun i _ => (hweighted i).aemeasurable)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.coe_nnreal_smul_apply, withDensity_apply _ hs]
  exact lintegral_const_mul' _ _ ENNReal.coe_ne_top

/-- The scalar identity holds for the actual weighted product-density
measures. Measurability is explicit; actual Galerkin fields supply it. -/
theorem weightedDirectionalMeasure_polarization_balance {d : ℕ}
    (f : ℝ × Torus d → SpatialVector d) (hf : Measurable f) (a : SpatialVector d) :
    weightedDirectionalMeasure f a +
      (∑ k : MatrixPolarizationIndex d,
        Real.toNNReal (-polarizationCoefficient a k) •
          weightedDirectionalMeasure f (spatialPolarizationDirection k)) =
      ∑ k : MatrixPolarizationIndex d,
        Real.toNNReal (polarizationCoefficient a k) •
          weightedDirectionalMeasure f (spatialPolarizationDirection k) := by
  let μ := weightedTimeVolume.prod (torusVolume d)
  let q : SpatialVector d → ℝ × Torus d → ℝ≥0∞ :=
    fun b p => ENNReal.ofReal ((inner ℝ b (f p)) ^ 2)
  have hq (b : SpatialVector d) : Measurable (q b) := by
    have hi : Measurable (fun p => inner ℝ b (f p)) := measurable_const.inner hf
    simpa only [q, Pi.mul_def, pow_two] using (hi.mul hi).ennreal_ofReal
  change μ.withDensity (q a) +
    (∑ k : MatrixPolarizationIndex d, Real.toNNReal (-polarizationCoefficient a k) •
      μ.withDensity (q (spatialPolarizationDirection k))) =
    ∑ k : MatrixPolarizationIndex d, Real.toNNReal (polarizationCoefficient a k) •
      μ.withDensity (q (spatialPolarizationDirection k))
  rw [← withDensity_finite_combination μ
    (fun k => Real.toNNReal (-polarizationCoefficient a k))
    (fun k => q (spatialPolarizationDirection k)) (fun k => hq _)]
  rw [← withDensity_finite_combination μ
    (fun k => Real.toNNReal (polarizationCoefficient a k))
    (fun k => q (spatialPolarizationDirection k)) (fun k => hq _)]
  rw [← withDensity_add_left (hq a)]
  congr 1
  funext p
  exact polarization_density_balance a (f p)

/-- The exact identity for the actual Galerkin finite moments. It uses
the same trajectory and finite polarization family in every term. -/
theorem galerkinDirectionalMoment_polarization_balance (d N : ℕ)
    (u₀ : SolenoidalL2 d) (a : SpatialVector d) :
    galerkinDirectionalMoment d N u₀ a +
      polarizationNegativeCombination a (fun k =>
        galerkinDirectionalMoment d N u₀ (spatialPolarizationDirection k)) =
      polarizationPositiveCombination a (fun k =>
        galerkinDirectionalMoment d N u₀ (spatialPolarizationDirection k)) := by
  let f : ℝ × Torus d → SpatialVector d := fun p => galerkinField d N u₀ p.1 p.2
  let ρ : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d) := fun k =>
    galerkinDirectionalMoment d N u₀ (spatialPolarizationDirection k)
  have hto (b : SpatialVector d) :
      (galerkinDirectionalMoment d N u₀ b : Measure (ℝ × Torus d)) =
        weightedDirectionalMeasure f b := by
    rfl
  have hcomb (w : MatrixPolarizationIndex d → ℝ≥0) :
      (↑(∑ k, w k • ρ k) : Measure (ℝ × Torus d)) =
        ∑ k, w k • weightedDirectionalMeasure f (spatialPolarizationDirection k) := by
    calc
      _ = ∑ k, (↑(w k • ρ k) : Measure (ℝ × Torus d)) :=
        FiniteMeasure.toMeasure_sum
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        exact (FiniteMeasure.toMeasure_smul (w k) (ρ k)).trans
          (congrArg (fun m : Measure (ℝ × Torus d) => w k • m)
            (hto (spatialPolarizationDirection k)))
  apply FiniteMeasure.toMeasure_injective
  change (↑(galerkinDirectionalMoment d N u₀ a +
      ∑ k, Real.toNNReal (-polarizationCoefficient a k) • ρ k) : Measure (ℝ × Torus d)) =
    (↑(∑ k, Real.toNNReal (polarizationCoefficient a k) • ρ k) : Measure (ℝ × Torus d))
  calc
    _ = (galerkinDirectionalMoment d N u₀ a : Measure (ℝ × Torus d)) +
        (↑(∑ k, Real.toNNReal (-polarizationCoefficient a k) • ρ k) :
          Measure (ℝ × Torus d)) := FiniteMeasure.toMeasure_add _ _
    _ = weightedDirectionalMeasure f a +
        ∑ k, Real.toNNReal (-polarizationCoefficient a k) •
          weightedDirectionalMeasure f (spatialPolarizationDirection k) :=
      congrArg₂ (fun m n : Measure (ℝ × Torus d) => m + n) (hto a)
        (hcomb (fun k => Real.toNNReal (-polarizationCoefficient a k)))
    _ = ∑ k, Real.toNNReal (polarizationCoefficient a k) •
        weightedDirectionalMeasure f (spatialPolarizationDirection k) :=
      weightedDirectionalMeasure_polarization_balance f
        (galerkinField_joint_continuous d N u₀).measurable a
    _ = _ := (hcomb (fun k => Real.toNNReal (polarizationCoefficient a k))).symm

/-- A fixed positive combination converges along the supplied common
weakly convergent finite family. No further subsequence is selected. -/
theorem polarizationPositiveCombination_tendsto
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {d : ℕ}
    (a : SpatialVector d) (ρ : ℕ → MatrixPolarizationIndex d → FiniteMeasure X)
    (ν : MatrixPolarizationIndex d → FiniteMeasure X)
    (hlim : ∀ k, Tendsto (fun n => ρ n k) atTop (𝓝 (ν k))) :
    Tendsto (fun n => polarizationPositiveCombination a (ρ n)) atTop
      (𝓝 (polarizationPositiveCombination a ν)) := by
  exact tendsto_finsetSum Finset.univ
    (fun k _ => (hlim k).const_smul (Real.toNNReal (polarizationCoefficient a k)))

/-- The negative-coefficient combination is itself a positive finite
combination and converges along precisely the same supplied sequence. -/
theorem polarizationNegativeCombination_tendsto
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {d : ℕ}
    (a : SpatialVector d) (ρ : ℕ → MatrixPolarizationIndex d → FiniteMeasure X)
    (ν : MatrixPolarizationIndex d → FiniteMeasure X)
    (hlim : ∀ k, Tendsto (fun n => ρ n k) atTop (𝓝 (ν k))) :
    Tendsto (fun n => polarizationNegativeCombination a (ρ n)) atTop
      (𝓝 (polarizationNegativeCombination a ν)) := by
  exact tendsto_finsetSum Finset.univ
    (fun k _ => (hlim k).const_smul (Real.toNNReal (-polarizationCoefficient a k)))

/-- Both actual Galerkin combinations converge under the existing common
moment-limit hypothesis, for each real direction on that same sequence. -/
theorem galerkinPolarizationCombinations_tendsto {d : ℕ}
    (u₀ : SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hlim : ∀ k, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection k)) atTop (𝓝 (ν k))) (a : SpatialVector d) :
    Tendsto (fun n => polarizationPositiveCombination a (fun k =>
      galerkinDirectionalMoment d (η n) u₀ (spatialPolarizationDirection k))) atTop
      (𝓝 (polarizationPositiveCombination a ν)) ∧
    Tendsto (fun n => polarizationNegativeCombination a (fun k =>
      galerkinDirectionalMoment d (η n) u₀ (spatialPolarizationDirection k))) atTop
      (𝓝 (polarizationNegativeCombination a ν)) := by
  exact ⟨polarizationPositiveCombination_tendsto a _ ν hlim,
    polarizationNegativeCombination_tendsto a _ ν hlim⟩

end AdmissibleEuler

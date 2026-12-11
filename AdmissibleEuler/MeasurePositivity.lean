module

public import AdmissibleEuler.MeasurePairing
public import AdmissibleEuler.MatrixPerturbation

/-!
# Positivity and variation of matrix-valued moments

Definition 2 uses genuine signed matrix measures, and permits singular
moments. The velocity tensor is positive as a measure: its quadratic mass
on a measurable set is the integral of a square. All coordinate products
are proved integrable before finite sums are moved through the integral.

A positive Reynolds defect therefore implies positivity of the full
moment. Testing a finite positive matrix on `e_i + e_j` and `e_i - e_j`
bounds each coordinate mass by its trace. This is the finite-dimensional
input for controlling the variation of each signed coordinate measure.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped BigOperators MeasureTheory ENNReal

/-- The quadratic mass of the actual velocity tensor on a measurable set
is the integral of the square of the corresponding scalar component.
The products and all finite sums used in this identity are integrable. -/
theorem velocityMoment_quadratic_apply {d : ℕ} (u : VelocityL2 d)
    (a : Fin d → ℝ) {s : Set (Torus d)} (hs : MeasurableSet s) :
    dotProduct a (Matrix.mulVec (fun i j => velocityMoment u i j s) a) =
      ∫ x in s, (dotProduct (fun i => u x i) a) ^ 2 ∂torusVolume d := by
  have hterm (i j : Fin d) :
      Integrable (fun x : Torus d => a i * ((u x i * u x j) * a j))
        ((torusVolume d).restrict s) :=
    (((velocity_component_mul_integrable u i j).mul_const (a j)).const_mul
      (a i)).integrableOn
  calc
    dotProduct a (Matrix.mulVec (fun i j => velocityMoment u i j s) a) =
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ x in s, a i * ((u x i * u x j) * a j) ∂torusVolume d := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [velocityMoment_apply u i j hs, integral_const_mul, integral_mul_const]
    _ = ∫ x in s, ∑ i : Fin d, ∑ j : Fin d,
          a i * ((u x i * u x j) * a j) ∂torusVolume d := by
      symm
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hterm i j)
    _ = ∫ x in s, (dotProduct (fun i => u x i) a) ^ 2 ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with x
      simpa only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Finset.mul_sum] using
        MatrixPerturbation.quadratic_outer_self (fun i => u x i) a

/-- The genuine measure `u ⊗ u dx` is symmetric and positive semidefinite
on every measurable set, for every actual `L²` velocity. -/
theorem velocityMoment_isPosSemidefMeasure {d : ℕ} (u : VelocityL2 d) :
    IsPosSemidefMeasure (velocityMoment u) := by
  intro s hs
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    rw [velocityMoment_apply u j i hs, velocityMoment_apply u i j hs]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm _ _
  · intro a
    simp only [star_trivial]
    change 0 ≤ dotProduct a (Matrix.mulVec (fun i j => velocityMoment u i j s) a)
    rw [velocityMoment_quadratic_apply u a hs]
    exact integral_nonneg fun x => sq_nonneg _

/-- A positive Reynolds defect implies positivity of the full matrix
moment, without an absolute-continuity assumption on that moment. -/
theorem isPosSemidefMeasure_of_defect {d : ℕ} (u : VelocityL2 d)
    (V : MatrixSignedMeasure d)
    (hdefect : IsPosSemidefMeasure (V - velocityMoment u)) :
    IsPosSemidefMeasure V := by
  intro s hs
  have hadd := (hdefect s hs).add (velocityMoment_isPosSemidefMeasure u s hs)
  have heq : (fun i j => (V - velocityMoment u) i j s) +
      (fun i j => velocityMoment u i j s) = (fun i j => V i j s) := by
    funext i j
    exact sub_add_cancel (V i j s) (velocityMoment u i j s)
  exact Eq.mp
    (congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => Matrix.PosSemidef M) heq)
    hadd

/-- Each entry of a real positive semidefinite matrix is bounded in
absolute value by its trace. The proof uses the two vectors `e_i ± e_j`
and applies also when `i = j`. -/
theorem posSemidef_entry_abs_le_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Matrix.PosSemidef A) (i j : Fin d) :
    |A i j| ≤ ∑ k : Fin d, A k k := by
  have hsym : A j i = A i j := by
    simpa only [star_trivial] using hA.isHermitian.apply i j
  have hquad (x : Fin d → ℝ) : 0 ≤ dotProduct x (Matrix.mulVec A x) := by
    have hx := hA.dotProduct_mulVec_nonneg x
    change 0 ≤ dotProduct (star x) (Matrix.mulVec A x) at hx
    simpa only [star_trivial] using hx
  have hp : 0 ≤ A i i + A i j + (A j i + A j j) := by
    have hx := hquad (Pi.single i 1 + Pi.single j 1)
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add] at hx
    simpa only [single_dotProduct, one_mul, Matrix.mulVec,
      dotProduct_single, mul_one] using hx
  have hm : 0 ≤ A i i - A i j - (A j i - A j j) := by
    have hx := hquad (Pi.single i 1 - Pi.single j 1)
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub] at hx
    simpa only [single_dotProduct, one_mul, Matrix.mulVec,
      dotProduct_single, mul_one] using hx
  have habs : |A i j| ≤ (A i i + A j j) / 2 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hdiag (k : Fin d) : 0 ≤ A k k := by
    have hk := hA.diag_nonneg (i := k)
    change 0 ≤ A k k at hk
    exact hk
  have hi : A i i ≤ ∑ k : Fin d, A k k :=
    Finset.single_le_sum (fun k _ => hdiag k) (Finset.mem_univ i)
  have hj : A j j ≤ ∑ k : Fin d, A k k :=
    Finset.single_le_sum (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith

/-- On every measurable set, a positive matrix measure has each signed
coordinate mass bounded by the trace mass. -/
theorem posSemidefMeasure_entry_abs_le_trace {d : ℕ}
    {V : MatrixSignedMeasure d} (hV : IsPosSemidefMeasure V)
    (i j : Fin d) {s : Set (Torus d)} (hs : MeasurableSet s) :
    |V i j s| ≤ ∑ k : Fin d, V k k s := by
  exact posSemidef_entry_abs_le_trace (hV s hs) i j

/-- The literal signed trace of a positive matrix measure is a positive
signed measure, in mathlib's measurable-set order. -/
theorem posSemidefMeasure_trace_nonneg {d : ℕ}
    {V : MatrixSignedMeasure d} (hV : IsPosSemidefMeasure V) :
    (0 : SignedMeasure (Torus d)) ≤ Matrix.trace V := by
  apply VectorMeasure.le_iff.mpr
  intro s hs
  change 0 ≤ (Matrix.trace V) s
  have hnonneg := (hV s hs).trace_nonneg
  change 0 ≤ ∑ i : Fin d, V i i s at hnonneg
  simpa only [Matrix.trace, Matrix.diag_apply, _root_.sum_apply] using
    hnonneg

/-- Since the signed trace is positive, its total variation on a
measurable set is precisely the source's finite-sum trace mass.
The proof uses the genuine positive measure attached to a nonnegative
signed measure, whose finiteness is provided by mathlib. -/
theorem posSemidefMeasure_trace_variation_real {d : ℕ}
    {V : MatrixSignedMeasure d} (hV : IsPosSemidefMeasure V)
    {s : Set (Torus d)} (hs : MeasurableSet s) :
    (Matrix.trace V).variation.real s = ∑ k : Fin d, V k k s := by
  let σ : SignedMeasure (Torus d) := Matrix.trace V
  have hσ : 0 ≤[Set.univ] σ :=
    (VectorMeasure.le_restrict_univ_iff_le _ _).mpr
      (posSemidefMeasure_trace_nonneg hV)
  let μ : Measure (Torus d) :=
    σ.toMeasureOfZeroLE Set.univ MeasurableSet.univ hσ
  have hconvert : μ.toSignedMeasure = σ :=
    σ.toMeasureOfZeroLE_toSignedMeasure hσ
  have hvar : σ.variation = μ := by
    rw [← hconvert, Measure.variation_toSignedMeasure]
  change σ.variation.real s = _
  rw [hvar]
  calc
    μ.real s = σ s := by
      simpa only [Set.univ_inter] using
        σ.toMeasureOfZeroLE_real_apply hσ MeasurableSet.univ hs
    _ = ∑ k : Fin d, V k k s := by
      simp only [σ, Matrix.trace, Matrix.diag_apply, _root_.sum_apply]

/-- The total variation of every coordinate of a positive matrix measure
is dominated, as a measure, by the positive trace measure. Singular
coordinates are included. -/
theorem posSemidefMeasure_entry_variation_le_trace {d : ℕ}
    {V : MatrixSignedMeasure d} (hV : IsPosSemidefMeasure V) (i j : Fin d) :
    (V i j).variation ≤ (Matrix.trace V).variation := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro s hs
  calc
    ‖V i j s‖ₑ = ENNReal.ofReal |V i j s| := Real.enorm_eq_ofReal_abs _
    _ ≤ ENNReal.ofReal (∑ k : Fin d, V k k s) :=
      ENNReal.ofReal_le_ofReal (posSemidefMeasure_entry_abs_le_trace hV i j hs)
    _ = (Matrix.trace V).variation s := by
      rw [← posSemidefMeasure_trace_variation_real hV hs]
      exact ofReal_measureReal

/-- In particular, each coordinate's total variation mass is bounded by
the literal finite trace mass. This is the bound needed for integrating
moment test pairings in time under Definition 2(iii). -/
theorem posSemidefMeasure_entry_variation_real_le_trace {d : ℕ}
    {V : MatrixSignedMeasure d} (hV : IsPosSemidefMeasure V)
    (i j : Fin d) {s : Set (Torus d)} (hs : MeasurableSet s) :
    (V i j).variation.real s ≤ ∑ k : Fin d, V k k s := by
  rw [← posSemidefMeasure_trace_variation_real hV hs]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((Measure.le_iff.mp (posSemidefMeasure_entry_variation_le_trace hV i j)) s hs)

/-- A positive matrix measure with zero total trace vanishes as an actual
matrix of signed measures. This does not require a density or pointwise
matrix representative. -/
theorem posSemidefMeasure_eq_zero_of_trace_eq_zero {d : ℕ}
    {V : MatrixSignedMeasure d} (hV : IsPosSemidefMeasure V)
    (htrace : (∑ k : Fin d, V k k Set.univ) = 0) : V = 0 := by
  funext i j
  have hreal : (V i j).variation.real Set.univ = 0 := by
    apply le_antisymm
    · simpa only [htrace] using
        posSemidefMeasure_entry_variation_real_le_trace hV i j MeasurableSet.univ
    · exact measureReal_nonneg
  have hzero : (V i j).variation Set.univ = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal
  ext s hs
  change V i j s = 0
  exact (VectorMeasure.variation_apply_eq_zero MeasurableSet.univ).mp hzero
    s (Set.subset_univ s) hs

end AdmissibleEuler

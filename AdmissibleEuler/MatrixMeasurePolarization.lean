module

public import AdmissibleEuler.MeasurePositivity
public import AdmissibleEuler.FiniteMeasureCompactness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive directional measures and exact matrix polarization

Lemma 1 extracts the nonlinear moments as genuine matrix-valued measures.
This module supplies positive scalar measures suitable for that extraction:
for every real direction `a`, the signed quadratic measure `aᵀ V a` of a
setwise positive matrix measure is converted to an actual finite positive
measure. Its evaluation is proved, and conversion back to a signed measure
recovers the original quadratic measure exactly.

The directions `e_i` and `e_i + e_j` recover every signed entry by
polarization, including singular entries. Their masses are controlled by
the literal trace mass, with bounds `trace` and `4 * trace` respectively.
The factor four also covers `i = j`; a sharper constant is unnecessary for
compactness. On a compact separable metric Borel space, the proved finite
measure compactness theorem gives a weakly convergent subsequence for each
fixed pair direction.

The measurable space is arbitrary in the algebraic and order statements,
so these constructions apply to the torus and to space-time measures. The
positivity premise is the same measurable-set matrix condition used by
`IsPosSemidefMeasure` on the torus. This module does not claim simultaneous
extraction for all directions, construct weighted space-time tightness, or
disintegrate the limiting measure into a time-dependent family.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped BigOperators MeasureTheory ENNReal NNReal Topology

/-- The genuine signed quadratic measure in a fixed real direction. -/
def matrixQuadraticSignedMeasure {X : Type*} [MeasurableSpace X] {d : ℕ}
    (V : Matrix (Fin d) (Fin d) (SignedMeasure X)) (a : Fin d → ℝ) :
    SignedMeasure X :=
  ∑ i : Fin d, ∑ j : Fin d, (a i * a j) • V i j

/-- Evaluation commutes with the finite quadratic combination of signed
measures. This identity does not require positivity. -/
theorem matrixQuadraticSignedMeasure_apply
    {X : Type*} [MeasurableSpace X] {d : ℕ}
    (V : Matrix (Fin d) (Fin d) (SignedMeasure X)) (a : Fin d → ℝ)
    (s : Set X) :
    matrixQuadraticSignedMeasure V a s =
      dotProduct a (Matrix.mulVec (fun i j => V i j s) a) := by
  simp only [matrixQuadraticSignedMeasure, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Setwise matrix positivity gives a nonnegative signed measure in every
real direction, in mathlib's actual measurable-set order. -/
theorem matrixQuadraticSignedMeasure_nonneg
    {X : Type*} [MeasurableSpace X] {d : ℕ}
    (V : Matrix (Fin d) (Fin d) (SignedMeasure X))
    (hV : ∀ s : Set X, MeasurableSet s →
      Matrix.PosSemidef (fun i j => V i j s)) (a : Fin d → ℝ) :
    0 ≤ matrixQuadraticSignedMeasure V a := by
  apply VectorMeasure.le_iff.mpr
  intro s hs
  change 0 ≤ matrixQuadraticSignedMeasure V a s
  rw [matrixQuadraticSignedMeasure_apply]
  have hquad := (hV s hs).dotProduct_mulVec_nonneg a
  change 0 ≤ dotProduct (star a) (Matrix.mulVec (fun i j => V i j s) a) at hquad
  simpa only [star_trivial] using hquad

/-- The actual finite positive measure represented by `aᵀ V a`. The
finiteness follows from mathlib's positive-part conversion for signed
measures; it is not an additional hypothesis. -/
def matrixQuadraticFiniteMeasure
    {X : Type*} [MeasurableSpace X] {d : ℕ}
    (V : Matrix (Fin d) (Fin d) (SignedMeasure X))
    (hV : ∀ s : Set X, MeasurableSet s →
      Matrix.PosSemidef (fun i j => V i j s)) (a : Fin d → ℝ) : FiniteMeasure X :=
  let σ := matrixQuadraticSignedMeasure V a
  let hσ : 0 ≤[Set.univ] σ :=
    (VectorMeasure.le_restrict_univ_iff_le _ _).mpr
      (matrixQuadraticSignedMeasure_nonneg V hV a)
  ⟨σ.toMeasureOfZeroLE Set.univ MeasurableSet.univ hσ, inferInstance⟩

/-- The positive conversion preserves the whole signed measure, rather
than only its total mass or its absolutely continuous part. -/
theorem matrixQuadraticFiniteMeasure_toSignedMeasure
    {X : Type*} [MeasurableSpace X] {d : ℕ}
    (V : Matrix (Fin d) (Fin d) (SignedMeasure X))
    (hV : ∀ s : Set X, MeasurableSet s →
      Matrix.PosSemidef (fun i j => V i j s)) (a : Fin d → ℝ) :
    (matrixQuadraticFiniteMeasure V hV a : Measure X).toSignedMeasure =
      matrixQuadraticSignedMeasure V a := by
  exact (matrixQuadraticSignedMeasure V a).toMeasureOfZeroLE_toSignedMeasure
    ((VectorMeasure.le_restrict_univ_iff_le _ _).mpr
      (matrixQuadraticSignedMeasure_nonneg V hV a))

/-- On every measurable set, the real mass of the positive directional
measure is exactly the quadratic form of the original matrix mass. -/
theorem matrixQuadraticFiniteMeasure_real_apply
    {X : Type*} [MeasurableSpace X] {d : ℕ}
    (V : Matrix (Fin d) (Fin d) (SignedMeasure X))
    (hV : ∀ s : Set X, MeasurableSet s →
      Matrix.PosSemidef (fun i j => V i j s)) (a : Fin d → ℝ)
    {s : Set X} (hs : MeasurableSet s) :
    (matrixQuadraticFiniteMeasure V hV a : Measure X).real s =
      dotProduct a (Matrix.mulVec (fun i j => V i j s) a) := by
  let σ := matrixQuadraticSignedMeasure V a
  have hσ : 0 ≤[Set.univ] σ :=
    (VectorMeasure.le_restrict_univ_iff_le _ _).mpr
      (matrixQuadraticSignedMeasure_nonneg V hV a)
  change (σ.toMeasureOfZeroLE Set.univ MeasurableSet.univ hσ).real s = _
  calc
    (σ.toMeasureOfZeroLE Set.univ MeasurableSet.univ hσ).real s = σ s := by
      simpa only [Set.univ_inter] using
        σ.toMeasureOfZeroLE_real_apply hσ MeasurableSet.univ hs
    _ = dotProduct a (Matrix.mulVec (fun i j => V i j s) a) :=
      matrixQuadraticSignedMeasure_apply V a s

/-- Every signed entry is recovered from three actual positive finite
directional measures. Symmetry is derived from the same positivity
premise; no separate symmetry or density assumption is inserted. -/
theorem matrixMeasure_polarization
    {X : Type*} [MeasurableSpace X] {d : ℕ}
    (V : Matrix (Fin d) (Fin d) (SignedMeasure X))
    (hV : ∀ s : Set X, MeasurableSet s →
      Matrix.PosSemidef (fun i j => V i j s)) (i j : Fin d) :
    V i j = (1 / 2 : ℝ) •
      ((matrixQuadraticFiniteMeasure V hV (Pi.single i 1 + Pi.single j 1) :
          Measure X).toSignedMeasure -
        (matrixQuadraticFiniteMeasure V hV (Pi.single i 1) : Measure X).toSignedMeasure -
        (matrixQuadraticFiniteMeasure V hV (Pi.single j 1) : Measure X).toSignedMeasure) := by
  simp only [matrixQuadraticFiniteMeasure_toSignedMeasure]
  ext s hs
  let A : Matrix (Fin d) (Fin d) ℝ := fun k l => V k l s
  change A i j = (1 / 2 : ℝ) *
    (matrixQuadraticSignedMeasure V (Pi.single i 1 + Pi.single j 1) s -
      matrixQuadraticSignedMeasure V (Pi.single i 1) s -
      matrixQuadraticSignedMeasure V (Pi.single j 1) s)
  have hquad (a : Fin d → ℝ) :
      matrixQuadraticSignedMeasure V a s = dotProduct a (Matrix.mulVec A a) :=
    matrixQuadraticSignedMeasure_apply V a s
  rw [hquad, hquad, hquad]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [single_dotProduct, one_mul, Matrix.mulVec, dotProduct_single, mul_one]
  have hsym : A j i = A i j := by
    simpa only [star_trivial] using (hV s hs).isHermitian.apply i j
  rw [hsym]
  ring

/-- A coordinate-direction positive measure has total mass bounded by
the literal trace mass. -/
theorem matrixQuadraticFiniteMeasure_basis_mass_le_trace
    {X : Type*} [MeasurableSpace X] {d : ℕ}
    (V : Matrix (Fin d) (Fin d) (SignedMeasure X))
    (hV : ∀ s : Set X, MeasurableSet s →
      Matrix.PosSemidef (fun i j => V i j s)) (i : Fin d) :
    ((matrixQuadraticFiniteMeasure V hV (Pi.single i 1)).mass : ℝ) ≤
      ∑ k : Fin d, V k k Set.univ := by
  change (matrixQuadraticFiniteMeasure V hV (Pi.single i 1) : Measure X).real
    Set.univ ≤ _
  rw [matrixQuadraticFiniteMeasure_real_apply V hV _ MeasurableSet.univ]
  simp only [single_dotProduct, one_mul, Matrix.mulVec, dotProduct_single, mul_one]
  exact (le_abs_self _).trans
    (posSemidef_entry_abs_le_trace (hV Set.univ MeasurableSet.univ) i i)

/-- The pair-direction mass is bounded by four times the trace, also
when the two indices coincide. This finite constant suffices for measure
compactness and makes no claim to a sharp quadratic-form bound. -/
theorem matrixQuadraticFiniteMeasure_pair_mass_le_trace
    {X : Type*} [MeasurableSpace X] {d : ℕ}
    (V : Matrix (Fin d) (Fin d) (SignedMeasure X))
    (hV : ∀ s : Set X, MeasurableSet s →
      Matrix.PosSemidef (fun i j => V i j s)) (i j : Fin d) :
    ((matrixQuadraticFiniteMeasure V hV
      (Pi.single i 1 + Pi.single j 1)).mass : ℝ) ≤
        4 * ∑ k : Fin d, V k k Set.univ := by
  let A : Matrix (Fin d) (Fin d) ℝ := fun k l => V k l Set.univ
  change (matrixQuadraticFiniteMeasure V hV
    (Pi.single i 1 + Pi.single j 1) : Measure X).real Set.univ ≤
      4 * ∑ k : Fin d, A k k
  have hquad : (matrixQuadraticFiniteMeasure V hV
      (Pi.single i 1 + Pi.single j 1) : Measure X).real Set.univ =
      dotProduct (Pi.single i 1 + Pi.single j 1)
        (Matrix.mulVec A (Pi.single i 1 + Pi.single j 1)) :=
    matrixQuadraticFiniteMeasure_real_apply V hV _ MeasurableSet.univ
  rw [hquad, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [single_dotProduct, one_mul, Matrix.mulVec, dotProduct_single, mul_one]
  have hEntry (k l : Fin d) : A k l ≤ ∑ r : Fin d, A r r :=
    (le_abs_self _).trans
      (posSemidef_entry_abs_le_trace (hV Set.univ MeasurableSet.univ) k l)
  linarith [hEntry i i, hEntry i j, hEntry j i, hEntry j j]

/-- On a compact separable metric Borel space, the actual positive
pair-direction measures of a sequence of positive matrix measures have
a weakly convergent subsequence under the source trace bound. This is
extraction for one fixed direction, not a simultaneous matrix limit. -/
theorem exists_subsequence_pairDirection_of_compact
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] [CompactSpace X] {d : ℕ}
    (V : ℕ → Matrix (Fin d) (Fin d) (SignedMeasure X))
    (hV : ∀ n, ∀ s : Set X, MeasurableSet s →
      Matrix.PosSemidef (fun i j => V n i j s))
    (C : ℝ≥0) (hTrace : ∀ n, (∑ k : Fin d, V n k k Set.univ) ≤ C)
    (i j : Fin d) :
    ∃ ν : FiniteMeasure X, ν.mass ≤ 4 * C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => matrixQuadraticFiniteMeasure (V (φ n)) (hV (φ n))
          (Pi.single i 1 + Pi.single j 1)) atTop (𝓝 ν) := by
  let μ : ℕ → FiniteMeasure X := fun n =>
    matrixQuadraticFiniteMeasure (V n) (hV n) (Pi.single i 1 + Pi.single j 1)
  have hMass : ∀ n, (μ n).mass ≤ 4 * C := by
    intro n
    have hreal : ((matrixQuadraticFiniteMeasure (V n) (hV n)
        (Pi.single i 1 + Pi.single j 1)).mass : ℝ) ≤ 4 * (C : ℝ) :=
      (matrixQuadraticFiniteMeasure_pair_mass_le_trace (V n) (hV n) i j).trans
        (mul_le_mul_of_nonneg_left (hTrace n) (by norm_num))
    exact_mod_cast hreal
  have hTight : IsTightMeasureSet (range (fun n => (μ n : Measure X))) :=
    IsTightMeasureSet.of_compactSpace
  obtain ⟨ν, hν, φ, hφ, hlim⟩ :=
    exists_subsequence_tendsto_finiteMeasure μ (4 * C) hMass hTight
  refine ⟨ν, hν, φ, hφ, ?_⟩
  change Tendsto (μ ∘ φ) atTop (𝓝 ν)
  exact hlim

end AdmissibleEuler

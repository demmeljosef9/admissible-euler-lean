module

public import AdmissibleEuler.MatrixMeasurePolarization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A common subsequence for the positive matrix-measure directions

The positive measures used to reconstruct a matrix moment must converge
along one common subsequence. The first theorem derives that common
subsequence for an arbitrary finite family of tight, uniformly bounded
finite positive measure sequences. At each step it takes a subsequence of
the previously chosen sequence, so all earlier convergence statements are
preserved.

The matrix specialization uses all directions `e_i` and `e_i + e_j` at
once. For a trace-bounded sequence of actual positive matrix measures on
a compact separable metric Borel space, positivity and the trace bounds
are supplied by `MatrixMeasurePolarization`; tightness follows from
compactness. Thus the same strictly increasing sequence works for every
positive measure needed in the exact polarization identities.

This is a common-witness extraction step for source Lemma 1. It does not
yet prove positivity of a reconstructed signed matrix limit, construct
weighted space-time tightness, or disintegrate that limit into a family.
The general finite-family theorem also applies to noncompact spaces once
actual tightness has been proved there.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped BigOperators NNReal Topology

/-- Finitely many tight finite-measure sequences admit one common weakly
convergent subsequence. Every limiting mass retains its own original bound.
-/
theorem exists_common_subsequence_tendsto_finiteMeasures
    {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] [Fintype ι]
    (μ : ι → ℕ → FiniteMeasure X) (C : ι → ℝ≥0)
    (hMass : ∀ i n, (μ i n).mass ≤ C i)
    (hTight : ∀ i, IsTightMeasureSet (range (fun n => (μ i n : Measure X)))) :
    ∃ ν : ι → FiniteMeasure X, (∀ i, (ν i).mass ≤ C i) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ i, Tendsto (μ i ∘ φ) atTop (𝓝 (ν i)) := by
  classical
  have hex (s : Finset ι) :
      ∃ ν : ι → FiniteMeasure X, (∀ i ∈ s, (ν i).mass ≤ C i) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ i ∈ s, Tendsto (μ i ∘ φ) atTop (𝓝 (ν i)) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, ?_, id, strictMono_id, ?_⟩ <;> simp
    | @insert i s hi ih =>
      obtain ⟨ν, hνMass, φ, hφ, hνLimit⟩ := ih
      have hTightSub :
          IsTightMeasureSet (range (fun n => (μ i (φ n) : Measure X))) := by
        rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
        intro ε hε
        obtain ⟨K, hK, hKmass⟩ :=
          isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hTight i) ε hε
        refine ⟨K, hK, ?_⟩
        rintro ρ ⟨n, rfl⟩
        exact hKmass _ ⟨φ n, rfl⟩
      obtain ⟨p, hpMass, ψ, hψ, hpLimit⟩ :=
        exists_subsequence_tendsto_finiteMeasure (μ i ∘ φ) (C i)
          (fun n => hMass i (φ n)) hTightSub
      let ν' : ι → FiniteMeasure X := fun j => if j = i then p else ν j
      refine ⟨ν', ?_, φ ∘ ψ, hφ.comp hψ, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst j
          simpa only [ν', if_pos rfl] using hpMass
        · have hjs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hji
          simpa only [ν', if_neg hji] using hνMass j hjs
      · intro j hj
        by_cases hji : j = i
        · subst j
          simpa only [ν', if_pos rfl, Function.comp_def] using hpLimit
        · have hjs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hji
          simpa only [ν', if_neg hji, Function.comp_def] using
            (hνLimit j hjs).comp hψ.tendsto_atTop
  obtain ⟨ν, hνMass, φ, hφ, hνLimit⟩ := hex Finset.univ
  exact ⟨ν, fun i => hνMass i (Finset.mem_univ i), φ, hφ,
    fun i => hνLimit i (Finset.mem_univ i)⟩

/-- The finite list of directions used by the exact entrywise polarization
formula: coordinate directions and pair sums. -/
abbrev MatrixPolarizationIndex (d : ℕ) := Fin d ⊕ (Fin d × Fin d)

/-- The actual positive finite measures attached to the polarization
directions of one genuine positive matrix measure. -/
def matrixPolarizationMeasures
    {X : Type*} [MeasurableSpace X] {d : ℕ}
    (V : Matrix (Fin d) (Fin d) (SignedMeasure X))
    (hV : ∀ s : Set X, MeasurableSet s →
      Matrix.PosSemidef (fun i j => V i j s)) : MatrixPolarizationIndex d → FiniteMeasure X
  | Sum.inl i => matrixQuadraticFiniteMeasure V hV (Pi.single i 1)
  | Sum.inr p => matrixQuadraticFiniteMeasure V hV (Pi.single p.1 1 + Pi.single p.2 1)

/-- The literal source trace ceiling controls the whole finite family of
positive directional measures by one uniform mass bound. -/
theorem matrixPolarizationMeasures_mass_le
    {X : Type*} [MeasurableSpace X] {d : ℕ}
    (V : Matrix (Fin d) (Fin d) (SignedMeasure X))
    (hV : ∀ s : Set X, MeasurableSet s →
      Matrix.PosSemidef (fun i j => V i j s)) (C : ℝ≥0)
    (hTrace : (∑ k : Fin d, V k k Set.univ) ≤ C)
    (a : MatrixPolarizationIndex d) :
    (matrixPolarizationMeasures V hV a).mass ≤ 4 * C := by
  cases a with
  | inl i =>
    change (matrixQuadraticFiniteMeasure V hV (Pi.single i 1)).mass ≤ 4 * C
    have hbound := matrixQuadraticFiniteMeasure_basis_mass_le_trace V hV i
    have hreal : ((matrixQuadraticFiniteMeasure V hV (Pi.single i 1)).mass : ℝ) ≤
        4 * (C : ℝ) := by linarith [C.property]
    exact_mod_cast hreal
  | inr p =>
    change (matrixQuadraticFiniteMeasure V hV (Pi.single p.1 1 + Pi.single p.2 1)).mass ≤
      4 * C
    have hreal : ((matrixQuadraticFiniteMeasure V hV
        (Pi.single p.1 1 + Pi.single p.2 1)).mass : ℝ) ≤ 4 * (C : ℝ) :=
      (matrixQuadraticFiniteMeasure_pair_mass_le_trace V hV p.1 p.2).trans
        (mul_le_mul_of_nonneg_left hTrace (by norm_num))
    exact_mod_cast hreal

/-- A trace-bounded sequence of positive matrix measures on a compact
space supplies one strictly increasing subsequence along which every
positive measure used for polarization converges weakly. -/
theorem exists_common_subsequence_matrixPolarization_of_compact
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] [CompactSpace X] {d : ℕ}
    (V : ℕ → Matrix (Fin d) (Fin d) (SignedMeasure X))
    (hV : ∀ n, ∀ s : Set X, MeasurableSet s →
      Matrix.PosSemidef (fun i j => V n i j s))
    (C : ℝ≥0) (hTrace : ∀ n, (∑ k : Fin d, V n k k Set.univ) ≤ C) :
    ∃ ν : MatrixPolarizationIndex d → FiniteMeasure X,
      (∀ a, (ν a).mass ≤ 4 * C) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ a, Tendsto (fun n => matrixPolarizationMeasures (V (φ n)) (hV (φ n)) a)
          atTop (𝓝 (ν a)) := by
  exact exists_common_subsequence_tendsto_finiteMeasures
    (fun a n => matrixPolarizationMeasures (V n) (hV n) a) (fun _ => 4 * C)
    (fun a n => matrixPolarizationMeasures_mass_le (V n) (hV n) C (hTrace n) a)
    (fun _ => IsTightMeasureSet.of_compactSpace)

end AdmissibleEuler

module

public import AdmissibleEuler.WeightedSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The geometric convergence step in the main proof

The source one-step contraction is `1 - 1 / (128 d)` and the weighted
increment bound is `3 sqrt D`. These imply a geometric deficit bound and
summable velocity increments in the actual complete weighted L² space.
The limit estimate below retains the same constants and supplies an
explicit tail bound.

This module proves the convergence implication. It does not construct the
subsolution sequence or assume that the still-open oscillation and smoothing
lemmas have been proved. Its final interface takes an actual sequence of
subsolutions and the two source one-step estimates as explicit hypotheses.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped Topology

/-- The exact dimension-dependent contraction in Lemma 5. -/
def iterationRate (d : ℕ) : ℝ := 1 - 1 / (128 * (d : ℝ))

/-- For every source dimension the contraction factor is strictly between
zero and one. -/
theorem iterationRate_mem_Ioo {d : ℕ} (hd : 1 < d) :
    iterationRate d ∈ Ioo (0 : ℝ) 1 := by
  have hdR : (1 : ℝ) < d := by exact_mod_cast hd
  have hden : (0 : ℝ) < 128 * (d : ℝ) := by positivity
  have hpos : (0 : ℝ) < 1 / (128 * (d : ℝ)) := div_pos zero_lt_one hden
  have hlt : (1 : ℝ) / (128 * (d : ℝ)) < 1 := by
    apply (div_lt_iff₀ hden).2
    nlinarith
  constructor <;> dsimp [iterationRate] <;> linarith

/-- Iteration of the source one-step deficit inequality. -/
theorem deficit_le_geometric {D : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ q : ℕ, D (q + 1) ≤ r * D q) (q : ℕ) :
    D q ≤ r ^ q * D 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      D (q + 1) ≤ r * D q := hstep q
      _ ≤ r * (r ^ q * D 0) := mul_le_mul_of_nonneg_left ih hr
      _ = r ^ (q + 1) * D 0 := by rw [pow_succ]; ring

/-- The square-root deficit has the geometric rate `sqrt r`, including
the zero initial-deficit case. -/
theorem sqrt_deficit_le_geometric {D : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hD : 0 ≤ D 0) (hstep : ∀ q : ℕ, D (q + 1) ≤ r * D q) (q : ℕ) :
    Real.sqrt (D q) ≤ Real.sqrt r ^ q * Real.sqrt (D 0) := by
  apply (Real.sqrt_le_left (mul_nonneg (pow_nonneg (Real.sqrt_nonneg r) q)
    (Real.sqrt_nonneg (D 0)))).2
  calc
    D q ≤ r ^ q * D 0 := deficit_le_geometric hr hstep q
    _ = (Real.sqrt r ^ q * Real.sqrt (D 0)) ^ 2 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm q 2, pow_mul,
        Real.sq_sqrt hr, Real.sq_sqrt hD]

/-- A nonnegative deficit obeying a strict geometric contraction tends to
zero. No conclusion about the PDE is included in this scalar implication. -/
theorem deficit_tendsto_zero {D : ℕ → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hD : ∀ q : ℕ, 0 ≤ D q)
    (hstep : ∀ q : ℕ, D (q + 1) ≤ r * D q) :
    Tendsto D atTop (𝓝 0) := by
  apply squeeze_zero hD (deficit_le_geometric hr0 hstep)
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (D 0)

/-- Geometric deficit decay and the source square-root increment bound
produce a limit in any complete metric space, with an explicit tail bound.
The ambient weighted velocity space is the later application. -/
theorem exists_limit_of_deficit_contraction
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (v : ℕ → X) (D : ℕ → ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hD : ∀ q : ℕ, 0 ≤ D q)
    (hstep : ∀ q : ℕ, D (q + 1) ≤ r * D q)
    (hinc : ∀ q : ℕ, dist (v q) (v (q + 1)) ≤ 3 * Real.sqrt (D q)) :
    ∃ u : X, Tendsto v atTop (𝓝 u) ∧
      (∀ q : ℕ, dist (v q) u ≤
        (3 * Real.sqrt (D 0)) * Real.sqrt r ^ q / (1 - Real.sqrt r)) ∧
      Tendsto D atTop (𝓝 0) := by
  have hsqrt : Real.sqrt r < 1 := by
    exact (Real.sqrt_lt hr0 zero_le_one).2 (by simpa only [one_pow] using hr1)
  have hgeom (q : ℕ) : dist (v q) (v (q + 1)) ≤
      (3 * Real.sqrt (D 0)) * Real.sqrt r ^ q := by
    calc
      dist (v q) (v (q + 1)) ≤ 3 * Real.sqrt (D q) := hinc q
      _ ≤ 3 * (Real.sqrt r ^ q * Real.sqrt (D 0)) :=
        mul_le_mul_of_nonneg_left (sqrt_deficit_le_geometric hr0 (hD 0) hstep q)
          (by norm_num)
      _ = (3 * Real.sqrt (D 0)) * Real.sqrt r ^ q := by ring
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (Real.sqrt r) (3 * Real.sqrt (D 0)) hsqrt hgeom)
  exact ⟨u, hu,
    dist_le_of_le_geometric_of_tendsto (Real.sqrt r) (3 * Real.sqrt (D 0))
      hsqrt hgeom hu,
    deficit_tendsto_zero hr0 hr1 hD hstep⟩

/-- The canonical weighted velocity class of an actual subsolution. The
membership proof is derived from weak continuity and the every-time energy
bound, so neither weighted integrability nor completeness is assumed. -/
def IsSubsolution.weightedVelocity {d : ℕ} {u₀ : SolenoidalL2 d} {E : ℝ}
    {v : ℝ → SolenoidalL2 d} {V : ℝ → MatrixSignedMeasure d}
    (h : IsSubsolution u₀ E v V) : WeightedVelocityL2 d :=
  weightedPathL2 (fun t => (v t : VelocityL2 d))
    (memLp_weightedTimeVolume_of_bound (fun t => (v t : VelocityL2 d))
      (solenoidal_weak_continuousOn_inclusion h.weakly_continuous)
      h.kineticEnergy_le)

/-- Once the actual source subsolutions and one-step estimates are supplied,
their weighted velocities converge and their deficits tend to zero.
This is the first convergence paragraph in the proof of Theorem 1. -/
theorem subsolution_sequence_weighted_limit {d : ℕ} (hd : 1 < d)
    (u₀ : SolenoidalL2 d) (v : ℕ → ℝ → SolenoidalL2 d)
    (V : ℕ → ℝ → MatrixSignedMeasure d)
    (hsub : ∀ q : ℕ, IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) (v q) (V q))
    (hstep : ∀ q : ℕ,
      energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          (fun t => (v (q + 1) t : VelocityL2 d)) ≤
        iterationRate d * energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          (fun t => (v q t : VelocityL2 d)))
    (hinc : ∀ q : ℕ,
      ‖(hsub (q + 1)).weightedVelocity - (hsub q).weightedVelocity‖ ≤
        3 * Real.sqrt (energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
          (fun t => (v q t : VelocityL2 d)))) :
    ∃ u : WeightedVelocityL2 d,
      Tendsto (fun q => (hsub q).weightedVelocity) atTop (𝓝 u) ∧
      Tendsto (fun q => energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
        (fun t => (v q t : VelocityL2 d))) atTop (𝓝 0) := by
  obtain ⟨u, hu, _htail, hD⟩ := exists_limit_of_deficit_contraction
    (fun q => (hsub q).weightedVelocity)
    (fun q => energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
      (fun t => (v q t : VelocityL2 d)))
    (iterationRate_mem_Ioo hd).1.le (iterationRate_mem_Ioo hd).2
    (fun q => energyDeficit_nonneg_of_bound _ (hsub q).kineticEnergy_le)
    hstep (fun q => by simpa only [dist_eq_norm, norm_sub_rev] using hinc q)
  exact ⟨u, hu, hD⟩

end AdmissibleEuler

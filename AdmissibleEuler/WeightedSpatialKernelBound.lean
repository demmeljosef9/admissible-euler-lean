module

public import AdmissibleEuler.WeightedSpatialKernel
import Mathlib.Tactic.Ring

/-!
# Domination of the actual vector-weighted kernel

Each Euclidean summand retains its original scaled coordinate, which has
Euclidean norm at most one half wherever the fixed spatial bump is nonzero.
The triangle inequality for the genuine finite lattice sum therefore gives
`‖Γ_r(x,y)‖ ≤ K_r(x,y)/2`, for every positive radius. This permits later
covariance estimates against the actual nonnegative scalar kernel without
choosing a torus coordinate representative for the velocity correction.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open Set Metric Function TorusPeriodization
open scoped BigOperators

/-- The original scaled Euclidean coordinate is bounded on every nonzero
summand of the source kernel. -/
theorem weightedSpatialKernel_norm_le_half (d : ℕ) {r : ℝ} (hr : 0 < r)
    (q : SpatialVector d) :
    ‖weightedSpatialKernel d r q‖ ≤ scaledSpatialKernel d r q / 2 := by
  by_cases hz : scaledSpatialKernel d r q = 0
  · simp only [weightedSpatialKernel, hz, zero_smul, norm_zero, zero_div, le_refl]
  have hb : r⁻¹ • q ∈ tsupport
      ((smoothingSpatialBump d).normed (MeasureTheory.volume : MeasureTheory.Measure (SpatialVector d))) := by
    apply subset_tsupport _
    exact (mul_ne_zero_iff.mp hz).2
  rw [(smoothingSpatialBump d).tsupport_normed_eq] at hb
  change dist (r⁻¹ • q) 0 ≤ (1 / 2 : ℝ) at hb
  rw [dist_zero_right] at hb
  calc
    ‖weightedSpatialKernel d r q‖ =
        scaledSpatialKernel d r q * ‖r⁻¹ • q‖ := by
      rw [weightedSpatialKernel, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (scaledSpatialKernel_nonneg d hr q)]
    _ ≤ scaledSpatialKernel d r q * (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hb (scaledSpatialKernel_nonneg d hr q)
    _ = scaledSpatialKernel d r q / 2 := by ring

/-- Summing all lattice translates preserves the sharp factor one half.
There is no bound on the positive radius and no single-chart assumption. -/
theorem periodizedWeightedSpatialKernel_norm_le_half (d : ℕ) {r : ℝ}
    (hr : 0 < r) (y : Torus d) :
    ‖periodizedWeightedSpatialKernel d r y‖ ≤ periodizedSpatialKernel d r y / 2 := by
  classical
  let f : (Fin d → ℤ) → ℝ := fun n =>
    scaledSpatialKernel d r (torusRepresentative y + integerShift d n)
  let g : (Fin d → ℤ) → SpatialVector d := fun n =>
    weightedSpatialKernel d r (torusRepresentative y + integerShift d n)
  have hf : HasFiniteSupport f :=
    periodicSum_hasFiniteSupport (scaledSpatialKernel_hasCompactSupport d hr)
      (torusRepresentative y)
  have hsub : support g ⊆ support f := by
    intro n hn hz
    apply hn
    change scaledSpatialKernel d r (torusRepresentative y + integerShift d n) = 0 at hz
    change scaledSpatialKernel d r (torusRepresentative y + integerShift d n) •
      (r⁻¹ • (torusRepresentative y + integerShift d n)) = 0
    rw [hz, zero_smul]
  change ‖∑ᶠ n, g n‖ ≤ (∑ᶠ n, f n) / 2
  rw [finsum_eq_sum_of_support_subset g (hsub.trans hf.coe_toFinset.ge), finsum_eq_sum f hf]
  calc
    ‖∑ n ∈ hf.toFinset, g n‖ ≤ ∑ n ∈ hf.toFinset, ‖g n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ hf.toFinset, f n / 2 :=
      Finset.sum_le_sum (fun n _ => weightedSpatialKernel_norm_le_half d hr _)
    _ = (∑ n ∈ hf.toFinset, f n) / 2 := by rw [Finset.sum_div]

/-- The translated vector kernel is dominated by half the actual scalar
probability kernel at each pair of torus points. -/
theorem translatedWeightedSpatialKernel_norm_le_half (d : ℕ) {r : ℝ}
    (hr : 0 < r) (x y : Torus d) :
    ‖translatedWeightedSpatialKernel d r x y‖ ≤ translatedSpatialKernel d r x y / 2 :=
  periodizedWeightedSpatialKernel_norm_le_half d hr (y - x)

/-- The weaker unit domination is convenient when using the scalar kernel
as a probability density in the velocity-correction covariance estimate. -/
theorem translatedWeightedSpatialKernel_norm_le (d : ℕ) {r : ℝ}
    (hr : 0 < r) (x y : Torus d) :
    ‖translatedWeightedSpatialKernel d r x y‖ ≤ translatedSpatialKernel d r x y := by
  exact (translatedWeightedSpatialKernel_norm_le_half d hr x y).trans
    (half_le_self (translatedSpatialKernel_nonneg d hr x y))

end AdmissibleEuler

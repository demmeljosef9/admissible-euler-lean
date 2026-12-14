module

public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Global evolution for a bounded Lipschitz vector field

The finite-dimensional Galerkin construction can be cut off outside a ball
containing its conserved energy surface. This file proves the global ODE
ingredient for the resulting bounded globally Lipschitz field: construct
solutions on arbitrary symmetric finite intervals, prove their agreement by
uniqueness, and glue them into one genuine differentiable global trajectory.

The cutoff, the actual Galerkin vector field and energy cancellation are not
assumed constructed here. The boundedness and global Lipschitz properties
remain explicit hypotheses of this supporting theorem. Its target may be
any complete real normed vector space.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.ODE

open Set Filter Metric
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Boundedness permits the Picard–Lindelöf time interval to have any fixed
finite radius, by choosing a sufficiently large spatial ball. -/
theorem exists_solution_Ioo_of_bounded_lipschitz
    (F : E → E) {K M : ℝ≥0} (hF : LipschitzWith K F)
    (hbound : ∀ x : E, ‖F x‖ ≤ M) (x₀ : E) {T : ℝ} (hT : 0 < T) :
    ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt α (F (α t)) t := by
  let A : ℝ≥0 := ⟨(M : ℝ) * T, mul_nonneg M.property hT.le⟩
  have hzero : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hpl : IsPicardLindelof (fun _ : ℝ => F)
      (⟨0, hzero⟩ : Icc (-T) T) x₀ A 0 M K := by
    refine ⟨fun _ _ => hF.lipschitzOnWith, fun _ _ => continuousOn_const,
      fun _ _ x _ => hbound x, ?_⟩
    simp [A]
    change (M : ℝ) * T ≤ (M : ℝ) * T
    exact le_rfl
  obtain ⟨α, hα₀, hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨α, hα₀, fun t ht => ?_⟩
  exact (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Solutions with the same initial value agree throughout the overlap of
two symmetric intervals. The interval radii need not be ordered. -/
theorem solutions_agree_on_overlap
    (F : E → E) {K : ℝ≥0} (hF : LipschitzWith K F)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (α β : ℝ → E)
    (hα : ∀ t ∈ Ioo (-r) r, HasDerivAt α (F (α t)) t)
    (hβ : ∀ t ∈ Ioo (-s) s, HasDerivAt β (F (β t)) t)
    (hzero : α 0 = β 0) (t : ℝ)
    (htα : t ∈ Ioo (-r) r) (htβ : t ∈ Ioo (-s) s) : α t = β t := by
  have hmin : 0 < min r s := lt_min hr hs
  have hzero_mem : (0 : ℝ) ∈ Ioo (-(min r s)) (min r s) :=
    ⟨by linarith, hmin⟩
  have hleft : Ioo (-(min r s)) (min r s) ⊆ Ioo (-r) r := by
    intro q hq
    exact ⟨(neg_le_neg (min_le_left r s)).trans_lt hq.1,
      hq.2.trans_le (min_le_left r s)⟩
  have hright : Ioo (-(min r s)) (min r s) ⊆ Ioo (-s) s := by
    intro q hq
    exact ⟨(neg_le_neg (min_le_right r s)).trans_lt hq.1,
      hq.2.trans_le (min_le_right r s)⟩
  have heq : EqOn α β (Ioo (-(min r s)) (min r s)) :=
    _root_.ODE_solution_unique_of_mem_Ioo
      (v := fun _ : ℝ => F) (s := fun _ : ℝ => (univ : Set E))
      (K := K) (f := α) (g := β)
      (fun _ _ => hF.lipschitzOnWith) hzero_mem
      (fun q hq => ⟨hα q (hleft hq), mem_univ _⟩)
      (fun q hq => ⟨hβ q (hright hq), mem_univ _⟩) hzero
  apply heq
  constructor
  · by_cases hrs : r ≤ s
    · simpa only [min_eq_left hrs] using htα.1
    · simpa only [min_eq_right (le_of_not_ge hrs)] using htβ.1
  · exact lt_min htα.2 htβ.2

/-- Genuine global existence is derived by gluing finite-interval solutions
using uniqueness. The derivative conclusion holds at every real time. -/
theorem exists_global_solution_of_bounded_lipschitz
    (F : E → E) {K M : ℝ≥0} (hF : LipschitzWith K F)
    (hbound : ∀ x : E, ‖F x‖ ≤ M) (x₀ : E) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt α (F (α t)) t := by
  classical
  have hlocal : ∀ T : {r : ℝ // 0 < r}, ∃ β : ℝ → E, β 0 = x₀ ∧
      ∀ t ∈ Ioo (-(T : ℝ)) T, HasDerivAt β (F (β t)) t := by
    intro T
    exact exists_solution_Ioo_of_bounded_lipschitz F hF hbound x₀ T.property
  choose β hβ₀ hβ using hlocal
  let radius (t : ℝ) : {r : ℝ // 0 < r} := ⟨|t| + 1, by positivity⟩
  have hmem (t : ℝ) : t ∈ Ioo (-(radius t : ℝ)) (radius t : ℝ) := by
    change -(|t| + 1) < t ∧ t < |t| + 1
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  let α : ℝ → E := fun t => β (radius t) t
  refine ⟨α, hβ₀ (radius 0), ?_⟩
  intro t
  have heq : α =ᶠ[𝓝 t] β (radius t) := by
    filter_upwards [Ioo_mem_nhds (hmem t).1 (hmem t).2] with q hq
    exact solutions_agree_on_overlap F hF (radius q).property (radius t).property
      (β (radius q)) (β (radius t)) (hβ (radius q)) (hβ (radius t))
      ((hβ₀ (radius q)).trans (hβ₀ (radius t)).symm) q (hmem q) hq
  have ht_eq : α t = β (radius t) t := heq.eq_of_nhds
  rw [ht_eq]
  exact (hβ (radius t) t (hmem t)).congr_of_eventuallyEq heq

end AdmissibleEuler.ODE

module

public import AdmissibleEuler.WeakPath
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Extending continuous pairings from a dense set

The final paragraph of Theorem 1 uses density and a uniform energy bound
to pass from continuous smooth-test pairings to weak continuity. This file
proves that functional-analytic step for an actual Hilbert-space-valued path.
The bound is on that same path, and the dense set is in the norm topology.

This is not yet a reconstruction of a representative from a.e. pairings.
The existence of the representative and the actual density of smooth
solenoidal tests remain separate dependencies. No norm continuity of the
velocity is required in any theorem here.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.WeakPath

open Set Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A uniform norm bound makes approximation of a test vector uniform in
the time variable. Therefore continuous pairings on a norm-dense set
extend to every test vector. -/
theorem pairings_continuous_of_dense_bounded
    {α : Type*} [TopologicalSpace α] (u : α → H)
    {S : Set H} (hS : Dense S) (M : ℝ)
    (hM : ∀ t, ‖u t‖ ≤ M)
    (hpair : ∀ g ∈ S, Continuous (fun t => inner ℝ (u t) g)) :
    ∀ y : H, Continuous (fun t => inner ℝ (u t) y) := by
  intro y
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let B : ℝ := |M| + 1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hB (t : α) : ‖u t‖ ≤ B := by
    have h := hM t
    have h' := le_abs_self M
    dsimp [B]
    linarith
  obtain ⟨g, hg, hdist⟩ := hS.exists_dist_lt y
    (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 4) hBpos))
  have herror (t : α) :
      dist (inner ℝ (u t) y) (inner ℝ (u t) g) < ε / 4 := by
    calc
      dist (inner ℝ (u t) y) (inner ℝ (u t) g) =
          ‖inner ℝ (u t) (y - g)‖ := by
        rw [dist_eq_norm, inner_sub_right]
      _ ≤ ‖u t‖ * ‖y - g‖ := norm_inner_le_norm _ _
      _ ≤ B * ‖y - g‖ :=
        mul_le_mul_of_nonneg_right (hB t) (norm_nonneg _)
      _ < B * (ε / (4 * B)) := by
        apply mul_lt_mul_of_pos_left _ hBpos
        simpa only [dist_eq_norm] using hdist
      _ = ε / 4 := by field_simp [ne_of_gt hBpos]
  have hnear : ∀ᶠ t in 𝓝 t₀,
      dist (inner ℝ (u t) g) (inner ℝ (u t₀) g) < ε / 2 :=
    (Metric.continuousAt_iff'.mp ((hpair g hg).continuousAt))
      (ε / 2) (by positivity)
  filter_upwards [hnear] with t ht
  have htri₁ := dist_triangle (inner ℝ (u t) y) (inner ℝ (u t) g)
    (inner ℝ (u t₀) y)
  have htri₂ := dist_triangle (inner ℝ (u t) g) (inner ℝ (u t₀) g)
    (inner ℝ (u t₀) y)
  have herr₀ : dist (inner ℝ (u t₀) g) (inner ℝ (u t₀) y) < ε / 4 := by
    simpa only [dist_comm] using herror t₀
  linarith [herror t]

/-- Riesz representation converts continuous pairings with every Hilbert
vector into continuity for the actual weak topology. Completeness is used
only to represent arbitrary continuous linear functionals. -/
theorem weak_continuous_of_pairings [CompleteSpace H]
    {α : Type*} [TopologicalSpace α] {u : α → H}
    (hpair : ∀ y : H, Continuous (fun t => inner ℝ (u t) y)) :
    Continuous (fun t => toWeakSpace ℝ H (u t)) := by
  apply WeakBilin.continuous_of_continuous_eval
  intro ℓ
  have h := hpair ((InnerProductSpace.toDual ℝ H).symm ℓ)
  have heq : (fun t => inner ℝ (u t) ((InnerProductSpace.toDual ℝ H).symm ℓ)) =
      (fun t => ℓ (u t)) := by
    funext t
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [heq] at h
  exact h

/-- A bounded actual path with continuous pairings on a norm-dense test
set is weakly continuous. No separability or countability is needed for
this implication once the path has been chosen. -/
theorem weak_continuous_of_dense_bounded [CompleteSpace H]
    {α : Type*} [TopologicalSpace α] (u : α → H)
    {S : Set H} (hS : Dense S) (M : ℝ)
    (hM : ∀ t, ‖u t‖ ≤ M)
    (hpair : ∀ g ∈ S, Continuous (fun t => inner ℝ (u t) g)) :
    Continuous (fun t => toWeakSpace ℝ H (u t)) :=
  weak_continuous_of_pairings
    (pairings_continuous_of_dense_bounded u hS M hM hpair)

/-- The same implication on a time set, including its boundary. Applying
this to the closed half-line retains time zero. -/
theorem weak_continuousOn_of_dense_bounded [CompleteSpace H]
    {α : Type*} [TopologicalSpace α] (u : α → H) {s : Set α}
    {S : Set H} (hS : Dense S) (M : ℝ)
    (hM : ∀ t ∈ s, ‖u t‖ ≤ M)
    (hpair : ∀ g ∈ S, ContinuousOn (fun t => inner ℝ (u t) g) s) :
    ContinuousOn (fun t => toWeakSpace ℝ H (u t)) s := by
  apply continuousOn_iff_continuous_restrict.mpr
  exact weak_continuous_of_dense_bounded (fun t : s => u t) hS M
    (fun t => hM t t.property)
    (fun g hg => continuousOn_iff_continuous_restrict.mp (hpair g hg))

end AdmissibleEuler.WeakPath

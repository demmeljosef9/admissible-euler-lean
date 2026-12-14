module

public import AdmissibleEuler.GlobalODE
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Global finite-dimensional evolution from energy cancellation

For a continuously differentiable vector field on a finite-dimensional real
Hilbert space, the identity `⟪x, F x⟫ = 0` supplies genuine global evolution.
A smooth compact cutoff gives a bounded globally Lipschitz field. Its actual
global trajectory conserves squared norm, stays inside the region where the
cutoff is one, and therefore solves the original equation at every real time.

This is the ODE continuation argument in the proof of source Lemma 1. The
Galerkin vector field and its cancellation must still be constructed separately;
neither is replaced here by an assumption of existence of a trajectory.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.ODE

open Set Metric
open scoped Topology NNReal InnerProductSpace

variable {X E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compact support and continuity supply a global bound, including outside
the support and when the function vanishes identically. -/
theorem exists_norm_bound_of_compactSupport {f : X → F}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ C : ℝ≥0, ∀ x : X, ‖f x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hs.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨⟨max B 0, le_max_right B 0⟩, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hB x hx).trans (le_max_left B 0)
  · have hz : f x = 0 := by
      by_contra hne
      exact hx (subset_tsupport f hne)
    simp only [hz, norm_zero, NNReal.coe_mk]
    exact le_max_right B 0

/-- A compactly supported C¹ map is globally Lipschitz: the actual derivative
has compact support and hence a uniform bound. -/
theorem exists_lipschitzWith_of_contDiff_compactSupport {f : E → F}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨K, hK⟩ := exists_norm_bound_of_compactSupport
    (hf.continuous_fderiv one_ne_zero) (hs.fderiv ℝ)
  refine ⟨K, lipschitzWith_of_nnnorm_fderiv_le hf.differentiable_one ?_⟩
  intro x
  exact_mod_cast hK x

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The pointwise orthogonality identity conserves the energy along an
actual differentiable trajectory, with no restriction on the time sign. -/
theorem norm_sq_constant_of_orthogonal_field
    (F : H → H) (hcancel : ∀ x, ⟪x, F x⟫_ℝ = 0)
    (α : ℝ → H) (hα : ∀ t, HasDerivAt α (F (α t)) t) (s t : ℝ) :
    ‖α t‖ ^ 2 = ‖α s‖ ^ 2 := by
  have hzero : ∀ q : ℝ, HasDerivAt (fun r => ‖α r‖ ^ 2) 0 q := by
    intro q
    simpa only [hcancel, mul_zero] using (hα q).norm_sq
  exact is_const_of_deriv_eq_zero
    (fun q => (hzero q).differentiableAt) (fun q => (hzero q).deriv) t s

/-- Global evolution for every finite-dimensional C¹ energy-conserving
field. The same trajectory satisfies the equation and exact energy equality
at every real time, and has the prescribed initial value. -/
theorem exists_global_solution_of_energy_cancellation
    [FiniteDimensional ℝ H] (F : H → H) (hF : ContDiff ℝ 1 F)
    (hcancel : ∀ x, ⟪x, F x⟫_ℝ = 0) (x₀ : H) :
    ∃ α : ℝ → H, α 0 = x₀ ∧
      (∀ t : ℝ, HasDerivAt α (F (α t)) t) ∧
      ∀ t : ℝ, ‖α t‖ ^ 2 = ‖x₀‖ ^ 2 := by
  let χ : ContDiffBump (0 : H) :=
    { rIn := ‖x₀‖ + 1
      rOut := ‖x₀‖ + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let G : H → H := fun x => χ x • F x
  have hG : ContDiff ℝ 1 G := χ.contDiff.smul hF
  have hGs : HasCompactSupport G := χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiff_compactSupport hG hGs
  obtain ⟨M, hM⟩ := exists_norm_bound_of_compactSupport hG.continuous hGs
  obtain ⟨α, hα₀, hα⟩ := exists_global_solution_of_bounded_lipschitz G hK hM x₀
  have hGcancel : ∀ x, ⟪x, G x⟫_ℝ = 0 := by
    intro x
    simp only [G, inner_smul_right, hcancel, mul_zero]
  have henergy (t : ℝ) : ‖α t‖ ^ 2 = ‖x₀‖ ^ 2 := by
    simpa only [hα₀] using norm_sq_constant_of_orthogonal_field G hGcancel α hα 0 t
  have hχ (t : ℝ) : χ (α t) = 1 := by
    apply χ.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right]
    change ‖α t‖ ≤ ‖x₀‖ + 1
    have hnorm : ‖α t‖ ≤ ‖x₀‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (henergy t).le
    linarith
  refine ⟨α, hα₀, ?_, henergy⟩
  intro t
  simpa only [G, hχ t, one_smul] using hα t

end InnerProduct

end AdmissibleEuler.ODE

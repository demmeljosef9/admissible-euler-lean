module

public import AdmissibleEuler.HilbertPathLimit
public import AdmissibleEuler.GalerkinTrajectories
public import AdmissibleEuler.WeightedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak convergence in the actual weighted path space

The common Galerkin subsequence converges weakly at each time and has a
uniform energy bound. On a finite time measure, dominated convergence
therefore passes the inner pairing with every genuine Bochner L² test.
This gives weak convergence in the actual weighted Hilbert space, with
its canonical a.e. representatives identified before integration.

This is a supporting replacement for repeated scalar Fatou arguments in
the positivity passage of source Lemma 1. It does not assert strong
convergence or positivity of a moment defect. The source exponential time
measure is finite, and the actual Galerkin specialization derives the
required L² membership and bounds from the constructed trajectories.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.WeakPath

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The genuine L² pairing equals the integral of the original path,
after its a.e. representative identity has been supplied. -/
theorem inner_toLp_left_eq_integral (u : X → H) (hu : MemLp u 2 μ)
    (G : Lp H 2 μ) :
    ⟪hu.toLp u, G⟫_ℝ = ∫ x, ⟪u x, G x⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx]

/-- A uniform pointwise bound and pointwise weak pairings give weak L²
convergence on a finite measure space. The dominating function for an L²
test is M times its norm, which is genuinely L¹ on the same measure. -/
theorem weak_toLp_tendsto_of_pairing_limits [IsFiniteMeasure μ]
    (u : ℕ → X → H) (v : X → H)
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ) (M : ℝ)
    (hBound : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ M)
    (hPair : ∀ᵐ x ∂μ, ∀ y : H,
      Tendsto (fun n => ⟪u n x, y⟫_ℝ) atTop (𝓝 ⟪v x, y⟫_ℝ)) :
    Tendsto (fun n => toWeakSpace ℝ (Lp H 2 μ) ((hu n).toLp (u n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (hv.toLp v))) := by
  apply weak_tendsto_of_pairings
  intro G
  have hG : Integrable (fun x => M * ‖G x‖) μ :=
    (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) G.memLp).norm.const_mul M
  have hLim : Tendsto (fun n => ∫ x, ⟪u n x, G x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x, ⟪v x, G x⟫_ℝ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => M * ‖G x‖)
      (fun n => (hu n).aestronglyMeasurable.inner G.aestronglyMeasurable) hG
    · intro n
      filter_upwards [hBound n] with x hx
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    · filter_upwards [hPair] with x hx
      exact hx (G x)
  simpa only [inner_toLp_left_eq_integral] using hLim

/-- The same theorem starting from convergence in the actual weak topology
at almost every parameter value. -/
theorem weak_toLp_tendsto_of_pointwise_weak [IsFiniteMeasure μ]
    (u : ℕ → X → H) (v : X → H)
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ) (M : ℝ)
    (hBound : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ M)
    (hWeak : ∀ᵐ x ∂μ,
      Tendsto (fun n => toWeakSpace ℝ H (u n x)) atTop (𝓝 (toWeakSpace ℝ H (v x)))) :
    Tendsto (fun n => toWeakSpace ℝ (Lp H 2 μ) ((hu n).toLp (u n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (hv.toLp v))) := by
  apply weak_toLp_tendsto_of_pairing_limits u v hu hv M hBound
  filter_upwards [hWeak] with x hx
  intro y
  have hEval : Continuous (fun z : WeakSpace ℝ H =>
      ⟪y, (toWeakSpace ℝ H).symm z⟫_ℝ) :=
    WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ y)
  have h := (hEval.tendsto (toWeakSpace ℝ H (v x))).comp hx
  change Tendsto (fun n => ⟪y, u n x⟫_ℝ) atTop (𝓝 ⟪y, v x⟫_ℝ) at h
  simpa only [real_inner_comm y] using h

end AdmissibleEuler.WeakPath

namespace AdmissibleEuler

open Set Filter MeasureTheory
open scoped Topology

/-- Actual Galerkin paths belong to the same exponential-time L² space
used for the source deficit. No path-integrability premise is added. -/
theorem galerkinVelocity_weighted_memLp (d N : ℕ) (u₀ : SolenoidalL2 d) :
    MemLp (fun t => (galerkinVelocity d N u₀ t : VelocityL2 d)) 2 weightedTimeVolume := by
  apply MemLp.of_bound
    (((solenoidalSubspace d).subtype.continuous.comp
      (galerkinVelocity_continuous d N u₀)).aestronglyMeasurable) ‖u₀‖
  exact Eventually.of_forall (fun t => galerkinVelocity_norm_le d N u₀ t)

/-- The actual weighted class of the chosen Galerkin evolution. -/
def galerkinWeightedPath (d N : ℕ) (u₀ : SolenoidalL2 d) : WeightedVelocityL2 d :=
  weightedPathL2 (fun t => (galerkinVelocity d N u₀ t : VelocityL2 d))
    (galerkinVelocity_weighted_memLp d N u₀)

/-- The same pointwise weak Galerkin limit is also the weak limit in the
actual weighted path Hilbert space. Its weighted representative is identified
with the same ambient velocity path almost everywhere. -/
theorem galerkin_weighted_weak_limit {d : ℕ} (u₀ : SolenoidalL2 d)
    (v : ℝ → SolenoidalL2 d) (φ : ℕ → ℕ)
    (hvcont : Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)))
    (hvenergy : ∀ t, 0 ≤ t →
      kineticEnergy (v t : VelocityL2 d) ≤ kineticEnergy (u₀ : VelocityL2 d))
    (hWeak : ∀ t, Tendsto (fun n =>
      toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d (φ n) u₀ t)) atTop
        (𝓝 (toWeakSpace ℝ (SolenoidalL2 d) (v t)))) :
    ∃ V : WeightedVelocityL2 d,
      (V : ℝ → VelocityL2 d) =ᵐ[weightedTimeVolume] (fun t => (v t : VelocityL2 d)) ∧
      Tendsto (fun n => toWeakSpace ℝ (WeightedVelocityL2 d)
        (galerkinWeightedPath d (φ n) u₀)) atTop
          (𝓝 (toWeakSpace ℝ (WeightedVelocityL2 d) V)) := by
  have hv : MemLp (fun t => (v t : VelocityL2 d)) 2 weightedTimeVolume :=
    memLp_weightedTimeVolume_of_bound (fun t => (v t : VelocityL2 d))
      (solenoidal_weak_continuousOn_inclusion hvcont.continuousOn) hvenergy
  refine ⟨weightedPathL2 (fun t => (v t : VelocityL2 d)) hv,
    weightedPathL2_coeFn_ae _ hv, ?_⟩
  apply WeakPath.weak_toLp_tendsto_of_pointwise_weak
    (fun n t => (galerkinVelocity d (φ n) u₀ t : VelocityL2 d))
    (fun t => (v t : VelocityL2 d))
    (fun n => galerkinVelocity_weighted_memLp d (φ n) u₀) hv ‖u₀‖
  · intro n
    exact Eventually.of_forall (fun t => galerkinVelocity_norm_le d (φ n) u₀ t)
  · apply Eventually.of_forall
    intro t
    exact (((WeakSpace.map (solenoidalSubspace d).subtype).continuous).tendsto
      (toWeakSpace ℝ (SolenoidalL2 d) (v t))).comp (hWeak t)

end AdmissibleEuler

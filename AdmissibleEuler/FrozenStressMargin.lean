module

public import AdmissibleEuler.MatrixPerturbation
public import AdmissibleEuler.TorusEnergy
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform local margins for the frozen Reynolds perturbation

Step B of source Lemma 4 fixes the spatial/time neighborhoods before any
frequency is chosen. The spectral half-bound at a basepoint is uniform over
all amplitudes in the source compact interval. Compactness of that interval
and the Euclidean unit sphere gives one neighborhood where the quarter-bound
holds for every amplitude and every direction. Homogeneity then removes the
unit-sphere restriction.

This expands the source continuity argument without imposing a matrix norm
or a modulus of continuity. Continuity at the basepoint suffices. The generic
parameter space can be the source closed cylinder, equipped with its relative
topology. Selection of finitely many cuboids and cutoffs remains separate.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.FrozenStressMargin

open Filter Set MatrixPerturbation
open scoped BigOperators Topology

variable {d : ℕ} {X : Type*} [TopologicalSpace X]

private theorem quadratic_smul (R : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (ξ : SpatialVector d) :
    dotProduct (c • ξ : SpatialVector d) (R.mulVec (c • ξ : SpatialVector d)) =
      c ^ 2 * dotProduct ξ (R.mulVec ξ) := by
  change dotProduct (c • (ξ : Fin d → ℝ)) (R.mulVec (c • (ξ : Fin d → ℝ))) = _
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The frozen spectral half-bound yields one neighborhood where the
source quarter-margin holds simultaneously for every allowed amplitude
and every Euclidean direction. The frequency is absent from the statement. -/
theorem eventually_quarter_margin
    (b : X → SpatialVector d) (W : X → Matrix (Fin d) (Fin d) ℝ) (p₀ : X)
    (hb : ContinuousAt b p₀) (hW : ContinuousAt W p₀)
    (n : Fin d → ℝ) (eigenvalue ρ : ℝ)
    (hR : (reynoldsStress (b p₀ : Fin d → ℝ) (W p₀)).PosDef)
    (hn : dotProduct n n = 1)
    (heig : (reynoldsStress (b p₀ : Fin d → ℝ) (W p₀)).mulVec n = eigenvalue • n)
    (hρ : 0 ≤ ρ) (hradius : ρ ^ 2 ≤ eigenvalue / 2) :
    ∀ᶠ p in 𝓝 p₀, ∀ r : ℝ, |r| ≤ ρ → ∀ ξ : SpatialVector d,
      (1 / 4 : ℝ) * dotProduct ξ
          ((reynoldsStress (b p₀ : Fin d → ℝ) (W p₀)).mulVec ξ) ≤
        dotProduct ξ ((reynoldsStress
          ((b p : Fin d → ℝ) + velocityIncrement n r)
          (W p + momentIncrement (b p₀ : Fin d → ℝ) n r)).mulVec ξ) := by
  let Rbar := reynoldsStress (b p₀ : Fin d → ℝ) (W p₀)
  let A (p : X) (r : ℝ) := reynoldsStress
    ((b p : Fin d → ℝ) + velocityIncrement n r)
    (W p + momentIncrement (b p₀ : Fin d → ℝ) n r)
  let K : Set (ℝ × SpatialVector d) :=
    Icc (-ρ) ρ ×ˢ Metric.sphere (0 : SpatialVector d) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have hcoe : Continuous (fun ξ : SpatialVector d => (ξ : Fin d → ℝ)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).continuous
  let G : ((SpatialVector d × Matrix (Fin d) (Fin d) ℝ) ×
      (ℝ × SpatialVector d)) → ℝ := fun z =>
    dotProduct (z.2.2 : Fin d → ℝ)
      ((reynoldsStress ((z.1.1 : Fin d → ℝ) + velocityIncrement n z.2.1)
        (z.1.2 + momentIncrement (b p₀ : Fin d → ℝ) n z.2.1)).mulVec z.2.2) -
      (1 / 4 : ℝ) * dotProduct z.2.2 (Rbar.mulVec z.2.2)
  have hG : Continuous G := by
    have hv : Continuous (fun z : (SpatialVector d × Matrix (Fin d) (Fin d) ℝ) ×
        (ℝ × SpatialVector d) =>
        (z.1.1 : Fin d → ℝ) + velocityIncrement n z.2.1) := by
      change Continuous (fun z : (SpatialVector d × Matrix (Fin d) (Fin d) ℝ) ×
        (ℝ × SpatialVector d) => (z.1.1 : Fin d → ℝ) + z.2.1 • n)
      exact (hcoe.comp continuous_fst.fst).add
        (continuous_snd.fst.smul continuous_const)
    have hZ : Continuous (fun z : (SpatialVector d × Matrix (Fin d) (Fin d) ℝ) ×
        (ℝ × SpatialVector d) => momentIncrement (b p₀ : Fin d → ℝ) n z.2.1) := by
      change Continuous (fun z : (SpatialVector d × Matrix (Fin d) (Fin d) ℝ) ×
        (ℝ × SpatialVector d) =>
        (2 * z.2.1) • symmPart (Matrix.vecMulVec n (b p₀ : Fin d → ℝ)))
      exact (continuous_const.mul continuous_snd.fst).smul continuous_const
    have hA : Continuous (fun z : (SpatialVector d × Matrix (Fin d) (Fin d) ℝ) ×
        (ℝ × SpatialVector d) =>
        reynoldsStress ((z.1.1 : Fin d → ℝ) + velocityIncrement n z.2.1)
          (z.1.2 + momentIncrement (b p₀ : Fin d → ℝ) n z.2.1)) :=
      (continuous_fst.snd.add hZ).sub (hv.matrix_vecMulVec hv)
    have hξ : Continuous (fun z : (SpatialVector d × Matrix (Fin d) (Fin d) ℝ) ×
        (ℝ × SpatialVector d) => (z.2.2 : Fin d → ℝ)) :=
      hcoe.comp continuous_snd.snd
    exact (hξ.dotProduct (hA.matrix_mulVec hξ)).sub
      (continuous_const.mul (hξ.dotProduct (continuous_const.matrix_mulVec hξ)))
  have hlocal : ∀ᶠ p in 𝓝 p₀, ∀ q ∈ K,
      (1 / 4 : ℝ) * dotProduct q.2 (Rbar.mulVec q.2) <
        dotProduct q.2 ((A p q.1).mulVec q.2) := by
    apply hK.eventually_forall_of_forall_eventually
    intro q hq
    have hr : |q.1| ≤ ρ := abs_le.mpr hq.1
    have hrSq : q.1 ^ 2 ≤ eigenvalue / 2 := by
      have hs := (sq_le_sq₀ (abs_nonneg q.1) hρ).mpr hr
      rw [sq_abs] at hs
      exact hs.trans hradius
    have hhalf := rankOne_sub_half_quadratic hR.posSemidef hn heig hrSq
      (q.2 : Fin d → ℝ)
    have hnorm : ‖q.2‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hq.2
    have hne : (q.2 : Fin d → ℝ) ≠ 0 := by
      intro hz
      have hzero : q.2 = 0 := by
        ext i
        exact congrFun hz i
      simp only [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hpos : 0 < dotProduct q.2 (Rbar.mulVec q.2) := by
      simpa only [star_trivial] using hR.dotProduct_mulVec_pos hne
    have hGpos : 0 < G ((b p₀, W p₀), q) := by
      dsimp only [G]
      rw [reynoldsStress_perturbation]
      change 0 < dotProduct q.2
        ((Rbar - q.1 ^ 2 • Matrix.vecMulVec n n).mulVec q.2) -
          (1 / 4 : ℝ) * dotProduct q.2 (Rbar.mulVec q.2)
      change (1 / 2 : ℝ) * dotProduct q.2 (Rbar.mulVec q.2) ≤ _ at hhalf
      nlinarith
    have harg : ContinuousAt
        (fun z : X × (ℝ × SpatialVector d) => ((b z.1, W z.1), z.2)) (p₀, q) := by
      have hfst : ContinuousAt
          (fun z : X × (ℝ × SpatialVector d) => z.1) (p₀, q) :=
        continuous_fst.continuousAt
      have hb' : ContinuousAt
          (fun z : X × (ℝ × SpatialVector d) => b z.1) (p₀, q) :=
        hb.comp hfst
      have hW' : ContinuousAt
          (fun z : X × (ℝ × SpatialVector d) => W z.1) (p₀, q) :=
        hW.comp hfst
      exact (hb'.prodMk hW').prodMk continuous_snd.continuousAt
    have hevent : ∀ᶠ z : X × (ℝ × SpatialVector d) in 𝓝 (p₀, q),
        0 < G ((b z.1, W z.1), z.2) :=
      (hG.continuousAt.comp harg).eventually (lt_mem_nhds hGpos)
    filter_upwards [hevent] with z hz
    change 0 < dotProduct z.2.2 ((A z.1 z.2.1).mulVec z.2.2) -
      (1 / 4 : ℝ) * dotProduct z.2.2 (Rbar.mulVec z.2.2) at hz
    exact sub_pos.mp hz
  filter_upwards [hlocal] with p hp
  intro r hr ξ
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  let u : SpatialVector d := ‖ξ‖⁻¹ • ξ
  have hu : u ∈ Metric.sphere (0 : SpatialVector d) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  have hrestore : ‖ξ‖ • u = ξ := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  have hunit := (hp (r, u) ⟨abs_le.mp hr, hu⟩).le
  have hscale := mul_le_mul_of_nonneg_right hunit (sq_nonneg ‖ξ‖)
  have hleft := quadratic_smul Rbar ‖ξ‖ u
  have hright := quadratic_smul (A p r) ‖ξ‖ u
  rw [hrestore] at hleft hright
  change (1 / 4 : ℝ) * dotProduct ξ (Rbar.mulVec ξ) ≤
    dotProduct ξ ((A p r).mulVec ξ)
  nlinarith

/-- The same neighborhood may also enforce the source trace comparison.
The nonempty coordinate type is the only dimension requirement, weaker
than the paper's `d > 1`; source cylinder continuity is still relative. -/
theorem eventually_quarter_margin_and_trace [Nonempty (Fin d)]
    (b : X → SpatialVector d) (W : X → Matrix (Fin d) (Fin d) ℝ) (p₀ : X)
    (hb : ContinuousAt b p₀) (hW : ContinuousAt W p₀)
    (n : Fin d → ℝ) (eigenvalue ρ : ℝ)
    (hR : (reynoldsStress (b p₀ : Fin d → ℝ) (W p₀)).PosDef)
    (hn : dotProduct n n = 1)
    (heig : (reynoldsStress (b p₀ : Fin d → ℝ) (W p₀)).mulVec n = eigenvalue • n)
    (hρ : 0 ≤ ρ) (hradius : ρ ^ 2 ≤ eigenvalue / 2) :
    ∀ᶠ p in 𝓝 p₀,
      (∀ r : ℝ, |r| ≤ ρ → ∀ ξ : SpatialVector d,
        (1 / 4 : ℝ) * dotProduct ξ
            ((reynoldsStress (b p₀ : Fin d → ℝ) (W p₀)).mulVec ξ) ≤
          dotProduct ξ ((reynoldsStress
            ((b p : Fin d → ℝ) + velocityIncrement n r)
            (W p + momentIncrement (b p₀ : Fin d → ℝ) n r)).mulVec ξ)) ∧
      (1 / 2 : ℝ) * Matrix.trace (reynoldsStress (b p : Fin d → ℝ) (W p)) ≤
        Matrix.trace (reynoldsStress (b p₀ : Fin d → ℝ) (W p₀)) := by
  have hmargin := eventually_quarter_margin b W p₀ hb hW n eigenvalue ρ hR hn heig hρ hradius
  have hcoe : Continuous (fun ξ : SpatialVector d => (ξ : Fin d → ℝ)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).continuous
  have htrace : Continuous (fun z : SpatialVector d × Matrix (Fin d) (Fin d) ℝ =>
      Matrix.trace (reynoldsStress (z.1 : Fin d → ℝ) z.2)) :=
    (continuous_snd.sub
      ((hcoe.comp continuous_fst).matrix_vecMulVec (hcoe.comp continuous_fst))).matrix_trace
  have htraceAt : ContinuousAt
      (fun p => Matrix.trace (reynoldsStress (b p : Fin d → ℝ) (W p))) p₀ :=
    htrace.continuousAt.comp (hb.prodMk hW)
  have hpos := hR.trace_pos
  have htraceBound : ∀ᶠ p in 𝓝 p₀,
      Matrix.trace (reynoldsStress (b p : Fin d → ℝ) (W p)) <
        2 * Matrix.trace (reynoldsStress (b p₀ : Fin d → ℝ) (W p₀)) :=
    htraceAt.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hmargin, htraceBound] with p hp htracep
  exact ⟨hp, by linarith⟩

end AdmissibleEuler.FrozenStressMargin

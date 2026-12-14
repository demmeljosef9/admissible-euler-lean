module

public import AdmissibleEuler.ScalarCompactness
public import AdmissibleEuler.WeakRepresentative
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering a Hilbert-valued limit from common scalar limits

This expands the velocity compactness step of source Lemma 1. Scalar
Arzelà–Ascoli provides one subsequence and continuous limits for a countable
dense family of tests. Sequential Banach–Alaoglu and Riesz representation
construct a vector at each time with those same pairings and the same norm
bound. The auxiliary pointwise subsequences only identify those vectors;
the common original subsequence converges against every Hilbert test,
uniformly on compact time sets, by a uniform dense-test estimate.

The resulting single path is weakly continuous, and strong convergence of
the approximating initial values gives its actual initial value. No limit
path, weak compactness conclusion, or scalar-to-vector identification is
assumed. Actual Galerkin bounds are separate inputs to these generic lemmas.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.WeakPath

open Set Filter Metric
open scoped Topology InnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bounded vector sequences realize simultaneous scalar limits as one
actual Hilbert vector, with the original bound. -/
theorem exists_vector_of_bounded_pairing_limits
    [CompleteSpace H] [SecondCountableTopology H]
    {ι : Type*} (u : ℕ → H) (g : ι → H) (F : ι → ℝ) (M : ℝ)
    (hBound : ∀ n, ‖u n‖ ≤ M)
    (hLim : ∀ i, Tendsto (fun n => ⟪u n, g i⟫_ℝ) atTop (𝓝 (F i))) :
    ∃ v : H, ‖v‖ ≤ M ∧ ∀ i, ⟪v, g i⟫_ℝ = F i := by
  let L : ℕ → WeakDual ℝ H := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u n))
  have hmem (n : ℕ) : L n ∈ WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ H) M := by
    simp only [mem_preimage, mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℝ H (u n)‖ ≤ M
    simpa only [(InnerProductSpace.toDual ℝ H).norm_map] using hBound n
  obtain ⟨ℓ, hℓ, ψ, hψ, hconv⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ H (0 : StrongDual ℝ H) M) hmem
  let v : H := (InnerProductSpace.toDual ℝ H).symm ℓ.toStrongDual
  have hv : ‖v‖ ≤ M := by
    change ‖(InnerProductSpace.toDual ℝ H).symm ℓ.toStrongDual‖ ≤ M
    rw [(InnerProductSpace.toDual ℝ H).symm.norm_map]
    simpa only [mem_preimage, mem_closedBall, dist_zero_right] using hℓ
  refine ⟨v, hv, ?_⟩
  intro i
  have h₁ : Tendsto (fun n => ⟪u (ψ n), g i⟫_ℝ) atTop (𝓝 (ℓ (g i))) := by
    simpa only [L, Function.comp_def, StrongDual.toWeakDual_apply,
      InnerProductSpace.toDual_apply_apply] using
      ((WeakDual.eval_continuous (g i)).tendsto ℓ).comp hconv
  have h₂ : Tendsto (fun n => ⟪u (ψ n), g i⟫_ℝ) atTop (𝓝 (F i)) :=
    (hLim i).comp hψ.tendsto_atTop
  change ⟪(InnerProductSpace.toDual ℝ H).symm ℓ.toStrongDual, g i⟫_ℝ = F i
  rw [InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]
  exact tendsto_nhds_unique h₁ h₂

/-- On a uniformly bounded family, uniform convergence of pairings on a
norm-dense set of tests extends to every Hilbert test. -/
theorem pairings_tendstoUniformlyOn_of_dense_bounded
    {X ι : Type*} (u : ℕ → X → H) (v : X → H)
    (g : ι → H) (hg : DenseRange g) (M : ℝ) (K : Set X)
    (hu : ∀ (n : ℕ) (x : X), x ∈ K → ‖u n x‖ ≤ M)
    (hv : ∀ x ∈ K, ‖v x‖ ≤ M)
    (hLim : ∀ i, TendstoUniformlyOn (fun n x => ⟪u n x, g i⟫_ℝ)
      (fun x => ⟪v x, g i⟫_ℝ) atTop K) :
    ∀ y : H, TendstoUniformlyOn (fun n x => ⟪u n x, y⟫_ℝ)
      (fun x => ⟪v x, y⟫_ℝ) atTop K := by
  intro y
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let B : ℝ := |M| + 1
  have hBpos : 0 < B := by dsimp [B]; positivity
  obtain ⟨i, hdist⟩ := hg.exists_dist_lt y
    (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 4) hBpos))
  have herr (w : H) (hw : ‖w‖ ≤ M) :
      dist ⟪w, y⟫_ℝ ⟪w, g i⟫_ℝ < ε / 4 := by
    have hwB : ‖w‖ ≤ B := by
      dsimp [B]
      linarith [le_abs_self M]
    calc
      dist ⟪w, y⟫_ℝ ⟪w, g i⟫_ℝ = ‖⟪w, y - g i⟫_ℝ‖ := by
        rw [dist_eq_norm, inner_sub_right]
      _ ≤ ‖w‖ * ‖y - g i‖ := norm_inner_le_norm _ _
      _ ≤ B * ‖y - g i‖ :=
        mul_le_mul_of_nonneg_right hwB (norm_nonneg _)
      _ < B * (ε / (4 * B)) := by
        apply mul_lt_mul_of_pos_left _ hBpos
        simpa only [dist_eq_norm] using hdist
      _ = ε / 4 := by field_simp [ne_of_gt hBpos]
  have hnear := (Metric.tendstoUniformlyOn_iff.mp (hLim i))
    (ε / 2) (by positivity)
  filter_upwards [hnear] with n hn x hx
  have h₁ := dist_triangle ⟪v x, y⟫_ℝ ⟪v x, g i⟫_ℝ ⟪u n x, y⟫_ℝ
  have h₂ := dist_triangle ⟪v x, g i⟫_ℝ ⟪u n x, g i⟫_ℝ ⟪u n x, y⟫_ℝ
  have he₁ := herr (v x) (hv x hx)
  have he₂ : dist ⟪u n x, g i⟫_ℝ ⟪u n x, y⟫_ℝ < ε / 4 := by
    simpa only [dist_comm] using herr (u n x) (hu n x hx)
  linarith [hn x hx]

/-- Convergence of all real Hilbert pairings is convergence in the actual
weak topology. -/
theorem weak_tendsto_of_pairings [CompleteSpace H]
    {ι : Type*} {l : Filter ι} {u : ι → H} {v : H}
    (h : ∀ y : H, Tendsto (fun n => ⟪u n, y⟫_ℝ) l (𝓝 ⟪v, y⟫_ℝ)) :
    Tendsto (fun n => toWeakSpace ℝ H (u n)) l (𝓝 (toWeakSpace ℝ H v)) := by
  have hinj : Function.Injective (topDualPairing ℝ H).flip := by
    intro x y hxy
    apply ext_inner_left ℝ
    intro z
    exact congrArg (fun L => L (innerSL ℝ z)) hxy
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto _ hinj).mpr
  intro ℓ
  have heq (x : H) : ⟪x, (InnerProductSpace.toDual ℝ H).symm ℓ⟫_ℝ = ℓ x := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  change Tendsto (fun n => ℓ (u n)) l (𝓝 (ℓ v))
  simpa only [heq] using h ((InnerProductSpace.toDual ℝ H).symm ℓ)

/-- Common continuous scalar limits determine one weakly continuous path.
The same sequence converges against every test uniformly on compact sets. -/
theorem exists_weakly_continuous_limit_of_scalar_limits
    [CompleteSpace H] [SecondCountableTopology H]
    {X : Type*} [TopologicalSpace X] {ι : Type*}
    (u : ℕ → X → H) (g : ι → H) (hg : DenseRange g)
    (F : ι → C(X, ℝ)) (M : ℝ) (hBound : ∀ n x, ‖u n x‖ ≤ M)
    (hLim : ∀ (i : ι) (K : Set X), IsCompact K →
      TendstoUniformlyOn (fun n x => ⟪u n x, g i⟫_ℝ) (F i) atTop K) :
    ∃ v : X → H,
      Continuous (fun x => toWeakSpace ℝ H (v x)) ∧
      (∀ x, ‖v x‖ ≤ M) ∧
      (∀ i x, ⟪v x, g i⟫_ℝ = F i x) ∧
      (∀ (y : H) (K : Set X), IsCompact K →
        TendstoUniformlyOn (fun n x => ⟪u n x, y⟫_ℝ)
          (fun x => ⟪v x, y⟫_ℝ) atTop K) ∧
      ∀ x, Tendsto (fun n => toWeakSpace ℝ H (u n x)) atTop
        (𝓝 (toWeakSpace ℝ H (v x))) := by
  classical
  have hex (x : X) : ∃ v : H, ‖v‖ ≤ M ∧ ∀ i, ⟪v, g i⟫_ℝ = F i x := by
    apply exists_vector_of_bounded_pairing_limits
      (fun n => u n x) g (fun i => F i x) M (fun n => hBound n x)
    intro i
    exact (hLim i {x} isCompact_singleton).tendsto_at (mem_singleton x)
  choose v hv hvpair using hex
  have hpair (i : ι) (x : X) : ⟪v x, g i⟫_ℝ = F i x := hvpair x i
  have hcont : Continuous (fun x => toWeakSpace ℝ H (v x)) := by
    apply weak_continuous_of_dense_bounded v hg M hv
    rintro y ⟨i, rfl⟩
    have heq : (fun x => ⟪v x, g i⟫_ℝ) = F i := funext (hpair i)
    rw [heq]
    exact (F i).continuous
  have hall (y : H) (K : Set X) (hK : IsCompact K) :
      TendstoUniformlyOn (fun n x => ⟪u n x, y⟫_ℝ)
        (fun x => ⟪v x, y⟫_ℝ) atTop K := by
    apply pairings_tendstoUniformlyOn_of_dense_bounded u v g hg M K
      (fun n x _ => hBound n x) (fun x _ => hv x) _ y
    intro i
    have heq : (fun x => ⟪v x, g i⟫_ℝ) = F i := funext (hpair i)
    rw [heq]
    exact hLim i K hK
  refine ⟨v, hcont, hv, hpair, hall, ?_⟩
  intro x
  apply weak_tendsto_of_pairings
  intro y
  exact (hall y {x} isCompact_singleton).tendsto_at (mem_singleton x)

/-- Uniformly bounded continuous Hilbert trajectories, with a uniform
Lipschitz bound for each test in one countable dense family, admit a common
subsequence and an actual weakly continuous limit. -/
theorem exists_common_subsequence_weakly_continuous_limit
    [CompleteSpace H] [SecondCountableTopology H]
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (u : ℕ → X → H) (hu : ∀ n, Continuous (u n))
    (g : ℕ → H) (hg : DenseRange g) (M : ℝ) (hBound : ∀ n x, ‖u n x‖ ≤ M)
    (L : ℕ → ℝ≥0)
    (hLip : ∀ i n, LipschitzWith (L i) (fun x => ⟪u n x, g i⟫_ℝ)) :
    ∃ (v : X → H) (φ : ℕ → ℕ), StrictMono φ ∧
      Continuous (fun x => toWeakSpace ℝ H (v x)) ∧
      (∀ x, ‖v x‖ ≤ M) ∧
      (∀ (y : H) (K : Set X), IsCompact K →
        TendstoUniformlyOn (fun n x => ⟪u (φ n) x, y⟫_ℝ)
          (fun x => ⟪v x, y⟫_ℝ) atTop K) ∧
      ∀ x, Tendsto (fun n => toWeakSpace ℝ H (u (φ n) x)) atTop
        (𝓝 (toWeakSpace ℝ H (v x))) := by
  let f (i n : ℕ) : C(X, ℝ) :=
    ⟨fun x => ⟪u n x, g i⟫_ℝ, (hu n).inner continuous_const⟩
  have hfBound (i : ℕ) (x : X) : ∃ B : ℝ, ∀ n, ‖f i n x‖ ≤ B := by
    refine ⟨M * ‖g i‖, fun n => ?_⟩
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hBound n x) (norm_nonneg _))
  obtain ⟨F, φ, hφ, hF⟩ := exists_common_subsequence_lipschitz_trajectories
    f L hLip hfBound
  obtain ⟨v, hvcont, hvbound, _hvpair, hvlim, hvweak⟩ :=
    exists_weakly_continuous_limit_of_scalar_limits (fun n => u (φ n))
      g hg F M (fun n x => hBound (φ n) x) hF
  exact ⟨v, φ, hφ, hvcont, hvbound, hvlim, hvweak⟩

/-- Strongly converging approximating initial values and the same weak
limit give the prescribed actual initial vector. -/
theorem initial_value_of_pairing_limits
    {X : Type*} (u : ℕ → X → H) (v : X → H) (x₀ : X) (u₀ : H)
    (hInitial : Tendsto (fun n => u n x₀) atTop (𝓝 u₀))
    (hPair : ∀ y : H, Tendsto (fun n => ⟪u n x₀, y⟫_ℝ) atTop
      (𝓝 ⟪v x₀, y⟫_ℝ)) : v x₀ = u₀ := by
  apply ext_inner_right ℝ
  intro y
  exact tendsto_nhds_unique (hPair y)
    (((continuous_id.inner continuous_const).tendsto u₀).comp hInitial)

end AdmissibleEuler.WeakPath

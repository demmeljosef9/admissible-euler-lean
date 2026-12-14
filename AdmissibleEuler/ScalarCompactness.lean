module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Sequences

/-!
# One subsequence for countably many scalar trajectories

This expands the scalar Arzelà–Ascoli extraction used in source Lemma 1.
Pointwise bounded equicontinuous real trajectories have compact closure in
the actual compact-open topology. A countable product of those compact
closures gives one strictly increasing subsequence, simultaneously for all
test pairings and all compact time sets. The limits are genuine continuous
functions, rather than independent pointwise choices.

The statements are supporting compactness theorems. Applying them to the
Galerkin trajectories requires the actual pairing bounds and subsequent
Hilbert-space reconstruction, neither of which is assumed established here.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.WeakPath

open Set Filter Metric
open scoped Topology NNReal

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]

/-- Arzelà–Ascoli in the actual compact-open topology, with the pointwise
compact ranges derived from the supplied scalar bounds. -/
theorem isCompact_closure_range_of_equicontinuous_bounded
    (f : ℕ → C(X, ℝ))
    (hEqui : Equicontinuous (fun n : ℕ => (f n : X → ℝ)))
    (hBound : ∀ x : X, ∃ B : ℝ, ∀ n : ℕ, ‖f n x‖ ≤ B) :
    IsCompact (closure (range f)) := by
  classical
  letI : T2Space (UniformOnFun X ℝ {K : Set X | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering
      (eq_univ_iff_forall.mpr fun x =>
        mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  let index : range f → ℕ := fun g => Classical.choose g.property
  have hindex (g : range f) : f (index g) = g.val := Classical.choose_spec g.property
  have hRange : Equicontinuous (fun g : range f => (g.val : X → ℝ)) := by
    have heq : (fun g : range f => (g.val : X → ℝ)) =
        (fun g : range f => fun x : X => f (index g) x) := by
      funext g x
      exact (congrArg (fun p : C(X, ℝ) => p x) (hindex g)).symm
    rw [heq]
    simpa only [Function.comp_def] using hEqui.comp index
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun g : C(X, ℝ) => (g : X → ℝ))
    (𝔖 := {K : Set X | IsCompact K}) (fun _ hK => hK)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  · intro K _hK
    exact hRange.equicontinuousOn K
  · intro K _hK x _hx
    obtain ⟨B, hB⟩ := hBound x
    refine ⟨closedBall (0 : ℝ) B, isCompact_closedBall _ _, ?_⟩
    intro g hg
    obtain ⟨n, rfl⟩ := hg
    simpa only [mem_closedBall, dist_zero_right] using hB n

/-- Countably many scalar families admit one common subsequence converging
uniformly on every compact set, with actual continuous limits. -/
theorem exists_common_subsequence_scalar_trajectories
    [SecondCountableTopology X] {ι : Type*} [Countable ι]
    (f : ι → ℕ → C(X, ℝ))
    (hEqui : ∀ i : ι, Equicontinuous (fun n : ℕ => (f i n : X → ℝ)))
    (hBound : ∀ (i : ι) (x : X), ∃ B : ℝ, ∀ n : ℕ, ‖f i n x‖ ≤ B) :
    ∃ (F : ι → C(X, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ (i : ι) (K : Set X), IsCompact K →
        TendstoUniformlyOn (fun n x => f i (φ n) x) (F i) atTop K := by
  let K : ι → Set C(X, ℝ) := fun i => closure (range (f i))
  have hK (i : ι) : IsCompact (K i) :=
    isCompact_closure_range_of_equicontinuous_bounded (f i) (hEqui i) (hBound i)
  have hprod : IsCompact (Set.pi univ K) := isCompact_univ_pi hK
  have hmem (n : ℕ) : (fun i : ι => f i n) ∈ Set.pi univ K := by
    intro i _hi
    exact subset_closure (mem_range_self n)
  obtain ⟨F, _hF, φ, hφ, hlim⟩ := hprod.tendsto_subseq hmem
  refine ⟨F, φ, hφ, ?_⟩
  intro i S hS
  have hi : Tendsto (fun n : ℕ => f i (φ n)) atTop (𝓝 (F i)) :=
    (tendsto_pi_nhds.mp hlim) i
  exact (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hi) S hS

/-- A fixed Lipschitz bound for each test family supplies the preceding
equicontinuity hypothesis, with no common bound required across tests. -/
theorem exists_common_subsequence_lipschitz_trajectories
    {Y : Type*} [MetricSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    {ι : Type*} [Countable ι] (f : ι → ℕ → C(Y, ℝ)) (L : ι → ℝ≥0)
    (hLip : ∀ (i : ι) (n : ℕ), LipschitzWith (L i) (f i n))
    (hBound : ∀ (i : ι) (x : Y), ∃ B : ℝ, ∀ n : ℕ, ‖f i n x‖ ≤ B) :
    ∃ (F : ι → C(Y, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ (i : ι) (K : Set Y), IsCompact K →
        TendstoUniformlyOn (fun n x => f i (φ n) x) (F i) atTop K := by
  apply exists_common_subsequence_scalar_trajectories f _ hBound
  intro i
  exact (LipschitzWith.uniformEquicontinuous
    (fun n : ℕ => (f i n : Y → ℝ)) (L i) (hLip i)).equicontinuous

end AdmissibleEuler.WeakPath

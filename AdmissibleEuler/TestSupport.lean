module

public import AdmissibleEuler.SmoothTests
public import Mathlib.Topology.Algebra.Support

/-!
# Compact support on nonnegative time and the torus

For an actual function on real time and the compact torus, a positive upper
time cutoff is equivalent to compact support of its restriction to
`[0, ∞) × Torus`. The restriction includes time zero.

This equivalence is topological and requires no continuity assumption on
the function itself. It therefore applies, in particular, to the jointly
smooth tests used in Definition 1. The separate interpretation of smoothness
at time zero through a real-time extension is not changed by this result.
-/

public section

namespace AdmissibleEuler

/-- A positive upper time cutoff is exactly compact support on the actual
nonnegative-time domain times the torus. The value at time zero is allowed
to be nonzero. -/
theorem hasUpperTimeCutoff_iff_hasCompactSupport {d : ℕ} {F : Type*} [Zero F]
    (φ : ℝ → Torus d → F) :
    HasUpperTimeCutoff φ ↔
      HasCompactSupport (fun p : Set.Ici (0 : ℝ) × Torus d ↦ φ p.1 p.2) := by
  let f : Set.Ici (0 : ℝ) × Torus d → F := fun p ↦ φ p.1 p.2
  change HasUpperTimeCutoff φ ↔ HasCompactSupport f
  constructor
  · rintro ⟨T, _hT, hzero⟩
    letI : CompactSpace (Set.Icc (0 : ℝ) T) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    let e : Set.Icc (0 : ℝ) T × Torus d → Set.Ici (0 : ℝ) × Torus d :=
      fun p ↦ (⟨p.1.val, p.1.property.1⟩, p.2)
    have he : Continuous e :=
      ((continuous_subtype_val.comp continuous_fst).subtype_mk
        (fun p ↦ p.1.property.1)).prodMk continuous_snd
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_range he)
    intro p hp
    have hne : φ p.1 p.2 ≠ 0 := hp
    have ht : (p.1 : ℝ) < T :=
      lt_of_not_ge (fun h ↦ hne (hzero p.1 h p.2))
    exact ⟨(⟨p.1.val, ⟨p.1.property, ht.le⟩⟩, p.2), rfl⟩
  · intro hf
    have htime : Continuous (fun p : Set.Ici (0 : ℝ) × Torus d ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    obtain ⟨C, hC⟩ := hf.isCompact.exists_bound_of_continuousOn htime.continuousOn
    have hT : 0 < max C 0 + 1 :=
      lt_of_le_of_lt (le_max_right C 0) (lt_add_one (max C 0))
    have hCT : C < max C 0 + 1 :=
      lt_of_le_of_lt (le_max_left C 0) (lt_add_one (max C 0))
    refine ⟨max C 0 + 1, hT, ?_⟩
    intro t ht y
    by_contra hne
    have ht0 : 0 ≤ t := hT.le.trans ht
    have hmem : (⟨t, ht0⟩, y) ∈ tsupport f :=
      subset_tsupport f hne
    have htC : t ≤ C :=
      (le_abs_self t).trans
        (by simpa only [Real.norm_eq_abs] using hC (⟨t, ht0⟩, y) hmem)
    exact (not_lt_of_ge htC) (hCT.trans_le ht)

/-- The implemented smooth vector test predicate is equivalently joint
smoothness of the actual lift together with genuine compact support after
restriction to nonnegative time. -/
theorem isSmoothVectorTest_iff_smooth_hasCompactSupport {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) :
    IsSmoothVectorTest φ ↔
      IsSmoothSpaceTime φ ∧
        HasCompactSupport (fun p : Set.Ici (0 : ℝ) × Torus d ↦ φ p.1 p.2) := by
  rw [IsSmoothVectorTest, hasUpperTimeCutoff_iff_hasCompactSupport]

end AdmissibleEuler

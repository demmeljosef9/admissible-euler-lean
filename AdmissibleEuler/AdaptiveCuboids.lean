module

public import Mathlib.Analysis.BoxIntegral.Partition.SubboxInduction
public import Mathlib.Analysis.BoxIntegral.Partition.Measure
public import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-!
# Finite cuboids adapted to local source neighborhoods

The source Lemma 4 first fixes finitely many cuboids small enough for its
frozen-background estimates. Mathlib's tagged gauge partition supplies this
finite geometric choice directly, allowing a distinct positive radius at
each point of the closed coordinate box.

The interiors are pairwise disjoint open sets with compact closures. Their
union agrees almost everywhere with the original closed box. Each closed
cell is contained in the prescribed neighborhood of its own tag, including
for neighborhoods relative to the original closed box.

Coordinates here carry their usual product topology and product Lebesgue
measure. Their norm is used only for choosing neighborhoods. The later map
to actual Euclidean space-time and the torus remains a separate bridge.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.AdaptiveCuboids

open BoxIntegral Filter Set MeasureTheory Metric
open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- The actual interior of a coordinate box is open, its closure is the
same closed box, and that closure is compact. -/
theorem box_openCell_properties (J : Box ι) :
    IsOpen (Box.Ioo J) ∧ closure (Box.Ioo J) = Box.Icc J ∧
      IsCompact (closure (Box.Ioo J)) := by
  have hopen : IsOpen (Box.Ioo J) := by
    change IsOpen (Set.pi Set.univ (fun i => Set.Ioo (J.lower i) (J.upper i)))
    exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hclosure : closure (Box.Ioo J) = Box.Icc J := by
    change closure (Set.pi Set.univ (fun i => Set.Ioo (J.lower i) (J.upper i))) = _
    rw [closure_pi_set, Box.Icc_eq_pi]
    congr 1
    funext i
    exact closure_Ioo (J.lower_ne_upper i)
  exact ⟨hopen, hclosure, hclosure.symm ▸ J.isCompact_Icc⟩

/-- Open interiors of the same finite partition are genuinely disjoint;
their finite union loses only a Lebesgue-null boundary. -/
theorem open_cells_disjoint_ae_cover {I : Box ι}
    (π : Prepartition I) (hπ : π.IsPartition) :
    Set.Pairwise (π.boxes : Set (Box ι))
        (fun J K => Disjoint (Box.Ioo J) (Box.Ioo K)) ∧
      (⋃ J ∈ π.boxes, Box.Ioo J) =ᵐ[volume] Box.Icc I := by
  classical
  refine ⟨?_, ?_⟩
  · intro J hJ K hK hne
    exact (π.disjoint_coe_of_mem hJ hK hne).mono
      (Box.Ioo_subset_coe J) (Box.Ioo_subset_coe K)
  · have hEach : ∀ J : ↑π.boxes,
        ∀ᵐ x ∂(volume : Measure (ι → ℝ)),
          (x ∈ Box.Ioo J.val) = (x ∈ (J.val : Set (ι → ℝ))) := fun J =>
      (Box.Ioo_ae_eq_Icc J.val).trans (Box.coe_ae_eq_Icc J.val).symm
    have hUnion : (⋃ J ∈ π.boxes, Box.Ioo J) =ᵐ[volume]
        (⋃ J ∈ π.boxes, (J : Set (ι → ℝ))) := by
      filter_upwards [ae_all_iff.mpr hEach] with x hx
      apply propext
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨J, hJ, hxJ⟩
        exact ⟨J, hJ, Eq.mp (hx ⟨J, hJ⟩) hxJ⟩
      · rintro ⟨J, hJ, hxJ⟩
        exact ⟨J, hJ, Eq.mpr (hx ⟨J, hJ⟩) hxJ⟩
    rw [← π.iUnion_def', hπ.iUnion_eq] at hUnion
    exact hUnion.trans (Box.coe_ae_eq_Icc I)

/-- A finite tagged partition adapts all its closed cells to the supplied
local neighborhoods before any cutoff or wave frequency is chosen. Open
interiors, compact closures, disjointness and a.e. coverage concern the same
partition. The neighborhoods may be relative to the outer closed box. -/
theorem exists_adapted_tagged_partition (I : Box ι)
    (U : (ι → ℝ) → Set (ι → ℝ))
    (hU : ∀ x ∈ Box.Icc I, U x ∈ 𝓝[Box.Icc I] x) :
    ∃ π : TaggedPrepartition I,
      π.IsPartition ∧ π.IsHenstock ∧
      (∀ J ∈ π, Box.Icc J ⊆ U (π.tag J)) ∧
      (∀ J ∈ π, IsOpen (Box.Ioo J) ∧
        closure (Box.Ioo J) = Box.Icc J ∧ IsCompact (closure (Box.Ioo J))) ∧
      Set.Pairwise (π.boxes : Set (Box ι))
        (fun J K => Disjoint (Box.Ioo J) (Box.Ioo K)) ∧
      (⋃ J ∈ π.boxes, Box.Ioo J) =ᵐ[volume] Box.Icc I := by
  classical
  have hRadius (x : ι → ℝ) :
      ∃ r : Ioi (0 : ℝ), x ∈ Box.Icc I →
        closedBall x (r : ℝ) ∩ Box.Icc I ⊆ U x := by
    by_cases hx : x ∈ Box.Icc I
    · obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (hU x hx)
      refine ⟨⟨ε / 2, half_pos hε⟩, fun _ => ?_⟩
      intro y hy
      exact hsub ⟨closedBall_subset_ball (half_lt_self hε) hy.1, hy.2⟩
    · exact ⟨⟨1, zero_lt_one⟩, fun h => (hx h).elim⟩
  choose r hr using hRadius
  obtain ⟨π, hpart, hHenstock, hsubordinate, _hshape, _hdistortion⟩ :=
    I.exists_taggedPartition_isHenstock_isSubordinate_homothetic r
  obtain ⟨hdisjoint, hcover⟩ := open_cells_disjoint_ae_cover π.toPrepartition hpart
  refine ⟨π, hpart, hHenstock, ?_, ?_, hdisjoint, hcover⟩
  · intro J hJ y hy
    apply hr (π.tag J) (π.tag_mem_Icc J)
    exact ⟨hsubordinate J hJ hy,
      (Box.le_iff_Icc.mp (π.toPrepartition.le_of_mem hJ)) hy⟩
  · intro J _hJ
    exact box_openCell_properties J

end AdmissibleEuler.AdaptiveCuboids

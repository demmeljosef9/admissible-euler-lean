module

public import AdmissibleEuler.AdaptiveCuboids
public import AdmissibleEuler.ChartVolume
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Coordinate cuboids in the actual Euclidean space-time

The first coordinate is time and the remaining coordinates are the actual
Euclidean spatial vector. The explicit linear equivalence is continuous
in both directions and preserves the project's actual Lebesgue volume.
The latter fact is proved by splitting the coordinate product measure and
using the checked Euclidean normalization in `ChartVolume`.

The same native tagged partition from `AdaptiveCuboids` is transported to
open subsets of actual space-time. Their closures are compact closed cells,
their interiors are disjoint, and their union covers the outer closed cell
almost everywhere. Relative local neighborhoods determine all closed cells
before cutoff and frequency choices.

The coordinate function-space norm and the Euclidean spatial norm remain
distinct. The equivalence is not asserted to be an isometry. The concrete
source chart is `[b,c]` times the closed unit spatial cube; quotienting this
chart to the torus remains a later step.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.SpaceTimeCoordinates

open BoxIntegral Filter Function Set MeasureTheory
open scoped Topology

variable {d : ℕ}

/-- Separate time at coordinate zero and put the remaining coordinates in
the actual Euclidean spatial space. -/
def coordinateLinearEquiv (d : ℕ) :
    (Fin (d + 1) → ℝ) ≃ₗ[ℝ] LocalizedStress.SpaceTime d where
  toFun x := (x 0, WithLp.toLp 2 (fun i : Fin d => x i.succ))
  invFun p := Fin.cons p.1 (fun i : Fin d => p.2 i)
  left_inv x := by
    funext i
    cases i using Fin.cases <;> simp
  right_inv p := by
    apply Prod.ext
    · simp
    · ext i
      simp
  map_add' x y := by
    apply Prod.ext
    · rfl
    · ext i
      rfl
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · ext i
      rfl

/-- The explicit coordinate equivalence is continuous in both directions;
no equality of the two norms is claimed. -/
def coordinateEquiv (d : ℕ) :
    (Fin (d + 1) → ℝ) ≃L[ℝ] LocalizedStress.SpaceTime d :=
  (coordinateLinearEquiv d).toContinuousLinearEquiv

@[simp]
theorem coordinateEquiv_apply (x : Fin (d + 1) → ℝ) :
    coordinateEquiv d x =
      (x 0, WithLp.toLp 2 (fun i : Fin d => x i.succ)) := rfl

/-- The inverse places time at zero and the spatial coordinates at successors. -/
@[simp]
theorem coordinateEquiv_symm_apply (p : LocalizedStress.SpaceTime d) :
    (coordinateEquiv d).symm p = Fin.cons p.1 (fun i : Fin d => p.2 i) := rfl

/-- Product coordinate volume is exactly the actual Euclidean space-time
volume, with no unspecified multiplicative factor. -/
theorem coordinateEquiv_measurePreserving (d : ℕ) :
    MeasurePreserving (coordinateEquiv d)
      (volume : Measure (Fin (d + 1) → ℝ))
      (volume : Measure (LocalizedStress.SpaceTime d)) := by
  have hsplit : MeasurePreserving
      (fun x : Fin (d + 1) → ℝ => (x 0, fun i : Fin d => x i.succ))
      (volume : Measure (Fin (d + 1) → ℝ))
      ((volume : Measure ℝ).prod (coordinateVolume d)) := by
    exact volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  change MeasurePreserving
    (fun x : Fin (d + 1) → ℝ =>
      ((x 0, WithLp.toLp 2 (fun i : Fin d => x i.succ)) :
        LocalizedStress.SpaceTime d)) _ _
  exact (ChartVolume.coordinateToSpaceTime_measurePreserving d).comp hsplit

/-- The inverse coordinate map also preserves the same actual volumes. -/
theorem coordinateEquiv_symm_measurePreserving (d : ℕ) :
    MeasurePreserving (coordinateEquiv d).symm
      (volume : Measure (LocalizedStress.SpaceTime d))
      (volume : Measure (Fin (d + 1) → ℝ)) :=
  MeasurePreserving.symm (coordinateEquiv d).toHomeomorph.toMeasurableEquiv
    (coordinateEquiv_measurePreserving d)

/-- The open interior of a native coordinate box, in actual space-time. -/
def openCell (J : Box (Fin (d + 1))) : Set (LocalizedStress.SpaceTime d) :=
  (coordinateEquiv d).symm ⁻¹' Box.Ioo J

/-- The corresponding closed cell, in actual space-time. -/
def closedCell (J : Box (Fin (d + 1))) : Set (LocalizedStress.SpaceTime d) :=
  (coordinateEquiv d).symm ⁻¹' Box.Icc J

/-- Transport preserves openness, the exact closure and compactness. -/
theorem openCell_properties (J : Box (Fin (d + 1))) :
    IsOpen (openCell J) ∧ closure (openCell J) = closedCell J ∧
      IsCompact (closure (openCell J)) := by
  obtain ⟨hopen, hclosure, _hcompact⟩ := AdaptiveCuboids.box_openCell_properties J
  have hclosure' : closure (openCell J) = closedCell J := by
    change closure ((coordinateEquiv d).symm ⁻¹' Box.Ioo J) =
      (coordinateEquiv d).symm ⁻¹' Box.Icc J
    have h := ((coordinateEquiv d).symm.toHomeomorph.preimage_closure (Box.Ioo J)).symm
    change closure ((coordinateEquiv d).symm ⁻¹' Box.Ioo J) =
      (coordinateEquiv d).symm ⁻¹' closure (Box.Ioo J) at h
    exact h.trans (congrArg (fun s : Set (Fin (d + 1) → ℝ) =>
      (coordinateEquiv d).symm ⁻¹' s) hclosure)
  refine ⟨hopen.preimage (coordinateEquiv d).symm.continuous, hclosure', ?_⟩
  rw [hclosure']
  have himage : (coordinateEquiv d) '' Box.Icc J = closedCell J :=
    (coordinateEquiv d).toEquiv.image_eq_preimage_symm _
  rw [← himage]
  exact J.isCompact_Icc.image (coordinateEquiv d).continuous

/-- The same finite partition has disjoint actual open cells and loses only
a null boundary for actual Euclidean space-time volume. -/
theorem open_cells_disjoint_ae_cover {I : Box (Fin (d + 1))}
    (π : Prepartition I) (hπ : π.IsPartition) :
    Set.Pairwise (π.boxes : Set (Box (Fin (d + 1))))
        (fun J K => Disjoint (openCell J) (openCell K)) ∧
      (⋃ J ∈ π.boxes, openCell J) =ᵐ[volume] closedCell I := by
  obtain ⟨hdisjoint, hcover⟩ := AdaptiveCuboids.open_cells_disjoint_ae_cover π hπ
  refine ⟨?_, ?_⟩
  · intro J hJ K hK hne
    exact (hdisjoint hJ hK hne).preimage (coordinateEquiv d).symm
  · have h := (coordinateEquiv_symm_measurePreserving d).quasiMeasurePreserving.preimage_ae_eq
      hcover
    simpa only [Set.preimage_iUnion, openCell, closedCell] using h

/-- Relative neighborhoods on the actual outer closed cell yield one finite
native tagged partition, with all geometric conclusions transported to the
same actual open and closed cells. -/
theorem exists_adapted_partition (I : Box (Fin (d + 1)))
    (U : LocalizedStress.SpaceTime d → Set (LocalizedStress.SpaceTime d))
    (hU : ∀ p ∈ closedCell I, U p ∈ 𝓝[closedCell I] p) :
    ∃ π : TaggedPrepartition I,
      π.IsPartition ∧ π.IsHenstock ∧
      (∀ J ∈ π, closedCell J ⊆ U (coordinateEquiv d (π.tag J))) ∧
      (∀ J ∈ π, IsOpen (openCell J) ∧
        closure (openCell J) = closedCell J ∧ IsCompact (closure (openCell J))) ∧
      Set.Pairwise (π.boxes : Set (Box (Fin (d + 1))))
        (fun J K => Disjoint (openCell J) (openCell K)) ∧
      (⋃ J ∈ π.boxes, openCell J) =ᵐ[volume] closedCell I := by
  let Uc (x : Fin (d + 1) → ℝ) :=
    coordinateEquiv d ⁻¹' U (coordinateEquiv d x)
  have hmaps : MapsTo (coordinateEquiv d) (Box.Icc I) (closedCell I) := by
    intro x hx
    change (coordinateEquiv d).symm (coordinateEquiv d x) ∈ Box.Icc I
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx
  have hUc : ∀ x ∈ Box.Icc I, Uc x ∈ 𝓝[Box.Icc I] x := by
    intro x hx
    have ht : Tendsto (coordinateEquiv d) (𝓝[Box.Icc I] x)
        (𝓝[closedCell I] (coordinateEquiv d x)) :=
      (coordinateEquiv d).continuous.continuousWithinAt.tendsto_nhdsWithin hmaps
    exact ht (hU _ (hmaps hx))
  obtain ⟨π, hpart, hHenstock, hsub, _hprops, _hdisjoint, _hcover⟩ :=
    AdaptiveCuboids.exists_adapted_tagged_partition I Uc hUc
  obtain ⟨hdisjoint, hcover⟩ := open_cells_disjoint_ae_cover π.toPrepartition hpart
  refine ⟨π, hpart, hHenstock, ?_, ?_, hdisjoint, hcover⟩
  · intro J hJ p hp
    have hmem : coordinateEquiv d ((coordinateEquiv d).symm p) ∈
        U (coordinateEquiv d (π.tag J)) := hsub J hJ hp
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hmem
  · intro J _hJ
    exact openCell_properties J

/-- The concrete coordinate box for the lifted source time interval and
the unit spatial cube. -/
def cylinderBox (d : ℕ) (b c : ℝ) (hbc : b < c) : Box (Fin (d + 1)) where
  lower := Fin.cons b (fun _ => 0)
  upper := Fin.cons c (fun _ => 1)
  lower_lt_upper := by
    intro i
    cases i using Fin.cases
    · simpa only [Fin.cons_zero] using hbc
    · simp only [Fin.cons_succ]
      exact zero_lt_one

/-- The outer closed cell is precisely the source closed cylinder chart. -/
theorem closedCell_cylinderBox (b c : ℝ) (hbc : b < c) :
    closedCell (cylinderBox d b c hbc) =
      Icc b c ×ˢ {x : SpatialVector d | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
  ext p
  let lo : Fin (d + 1) → ℝ := Fin.cons b (fun _ => 0)
  let hi : Fin (d + 1) → ℝ := Fin.cons c (fun _ => 1)
  let q : Fin (d + 1) → ℝ := Fin.cons p.1 (fun i => p.2 i)
  change (lo ≤ q ∧ q ≤ hi) ↔
    (b ≤ p.1 ∧ p.1 ≤ c) ∧ ∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 1
  dsimp only [lo, hi, q]
  simp only [Pi.le_def, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨⟨ht0, hx0⟩, ⟨ht1, hx1⟩⟩
    exact ⟨⟨ht0, ht1⟩, fun i => ⟨hx0 i, hx1 i⟩⟩
  · rintro ⟨⟨ht0, ht1⟩, hx⟩
    exact ⟨⟨ht0, fun i => (hx i).1⟩, ⟨ht1, fun i => (hx i).2⟩⟩

/-- The open source chart lies strictly inside the source time interval
and inside the unit spatial chart in every coordinate. -/
theorem openCell_cylinderBox (b c : ℝ) (hbc : b < c) :
    openCell (cylinderBox d b c hbc) =
      Ioo b c ×ˢ {x : SpatialVector d | ∀ i, 0 < x i ∧ x i < 1} := by
  ext p
  let lo : Fin (d + 1) → ℝ := Fin.cons b (fun _ => 0)
  let hi : Fin (d + 1) → ℝ := Fin.cons c (fun _ => 1)
  let q : Fin (d + 1) → ℝ := Fin.cons p.1 (fun i => p.2 i)
  change (q ∈ Set.pi Set.univ (fun i : Fin (d + 1) => Set.Ioo (lo i) (hi i))) ↔
    (b < p.1 ∧ p.1 < c) ∧ ∀ i, 0 < p.2 i ∧ p.2 i < 1
  simp only [lo, hi, q, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo,
    Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

end AdmissibleEuler.SpaceTimeCoordinates

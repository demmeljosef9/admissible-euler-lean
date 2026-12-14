module

public import AdmissibleEuler.SpaceTimeCoordinates
public import AdmissibleEuler.CutoffMass

/-!
# One actual cutoff family on a native space-time partition

For the given tagged partition of the source cylinder chart, the index is
exactly the subtype of its finite set of boxes. Each actual smooth cutoff
has compact support inside its own open cell and retains at least half of
that cell's exponentially weighted mass. The integral in the conclusion
is the genuine whole-space integral with the actual Euclidean volume.

The same family has disjoint topological supports, lies inside the unit
spatial chart, and vanishes outside the open source time interval. No
spectral data, background field or wave frequency is assumed or chosen.
This supplies the cutoffs of source Lemma 4, equation `(chiest)`, for the
same cells selected by the preceding adapted-partition construction.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.PartitionCutoffs

open BoxIntegral Filter Function Set MeasureTheory SpaceTimeCoordinates
open scoped ContDiff

variable {d : ℕ} {b c : ℝ} {hbc : b < c}

private theorem openCell_source_bounds
    (π : TaggedPrepartition (cylinderBox d b c hbc)) (i : ↑π.boxes)
    {p : LocalizedStress.SpaceTime d} (hp : p ∈ openCell i.val) :
    p ∈ Ioo b c ×ˢ {x : SpatialVector d | ∀ j, 0 < x j ∧ x j < 1} := by
  have houter : p ∈ openCell (cylinderBox d b c hbc) :=
    Box.Ioo.monotone (π.toPrepartition.le_of_mem i.property) hp
  rwa [openCell_cylinderBox] at houter

/-- One same family of actual cutoffs, indexed by the native boxes of the
given partition, satisfies the source support, size and weighted-mass
conditions. Both integrability and the whole-space mass bound concern the
actual exponential weight and Euclidean volume. -/
theorem exists_cutoffs
    (π : TaggedPrepartition (cylinderBox d b c hbc)) (hπ : π.IsPartition) :
    ∃ χ : ↑π.boxes → LocalizedStress.SpaceTime d → ℝ,
      (∀ i, ContDiff ℝ ∞ (χ i)) ∧
      (∀ i, HasCompactSupport (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ openCell i.val) ∧
      (∀ i p, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      (∀ i, tsupport (χ i) ⊆
        Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d)) ∧
      (∀ i p, p ∈ tsupport (χ i) → p.1 ∈ Ioo b c) ∧
      (∀ i, Integrable (fun p : LocalizedStress.SpaceTime d =>
        Real.exp (-p.1) * ‖χ i p‖ ^ 2) volume) ∧
      (∀ i, (1 / 2 : ℝ) * (∫ p in openCell i.val, Real.exp (-p.1)) ≤
        ∫ p : LocalizedStress.SpaceTime d, Real.exp (-p.1) * ‖χ i p‖ ^ 2) := by
  classical
  have hchoice (i : ↑π.boxes) : ∃ χ : LocalizedStress.SpaceTime d → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ openCell i.val ∧
        (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) ∧
        IntegrableOn (fun p => Real.exp (-p.1) * (χ p) ^ 2) (openCell i.val) volume ∧
        (1 / 2 : ℝ) * (∫ p in openCell i.val, Real.exp (-p.1)) ≤
          ∫ p in openCell i.val, Real.exp (-p.1) * (χ p) ^ 2 := by
    obtain ⟨hopen, _hclosure, hcompact⟩ := openCell_properties i.val
    exact CutoffMass.exists_exp_weighted_cutoff_half_mass
      (openCell i.val) hopen hcompact
  choose χ hχ hcompact hsupport hrange _hlocal hmass using hchoice
  have hwhole (i : ↑π.boxes) : Integrable
      (fun p : LocalizedStress.SpaceTime d => Real.exp (-p.1) * ‖χ i p‖ ^ 2) volume :=
    ChartVolume.weighted_norm_sq_integrable (hχ i).continuous (hcompact i)
  have hdisjoint := (open_cells_disjoint_ae_cover π.toPrepartition hπ).1
  refine ⟨χ, hχ, hcompact, hsupport, hrange, ?_, ?_, ?_, hwhole, ?_⟩
  · intro i j hij
    have hne : i.val ≠ j.val := fun heq => hij (Subtype.ext heq)
    exact (hdisjoint i.property j.property hne).mono (hsupport i) (hsupport j)
  · intro i p hp
    have hx := (openCell_source_bounds π i (hsupport i hp)).2
    change ∀ j : Fin d, (0 : ℝ) ≤ p.2 j ∧ p.2 j < 0 + 1
    intro j
    exact ⟨(hx j).1.le, by simpa only [zero_add] using (hx j).2⟩
  · intro i p hp
    exact (openCell_source_bounds π i (hsupport i hp)).1
  · intro i
    calc
      _ ≤ ∫ p in openCell i.val, Real.exp (-p.1) * (χ i p) ^ 2 := hmass i
      _ = ∫ p : LocalizedStress.SpaceTime d, Real.exp (-p.1) * (χ i p) ^ 2 := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro p hp
        have hzero : χ i p = 0 := by
          by_contra hne
          exact hp (hsupport i (subset_tsupport _ hne))
        change Real.exp (-p.1) * (χ i p) ^ 2 = 0
        rw [hzero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with p
        simp only [Real.norm_eq_abs, sq_abs]

end AdmissibleEuler.PartitionCutoffs

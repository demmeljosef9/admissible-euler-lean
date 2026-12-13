module

public import AdmissibleEuler.PartitionCutoffs
public import AdmissibleEuler.TorusCylinderIntegral
public import AdmissibleEuler.FiniteWaveGain
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual cutoff mass from the source trace integral

The fixed native partition, frozen spectral numbers and actual smooth
cutoffs give the source mass bound before any frequency is selected. The
three factors of one half come from the cutoff mass, the amplitude square,
and the local trace comparison. The finite open cells cover the actual
closed Euclidean cylinder almost everywhere, whose integral is identified
with the normalized torus-cylinder integral by `TorusCylinderIntegral`.

All trace and cutoff integrals are genuinely integrable. The numerical
bound does not require the scalar trace background to be nonnegative;
strict positivity on the source cylinder separately gives a positive
integral and hence positive mass for the same cutoff family. No analytic
wave gain, frequency choice or unproved approximation is assumed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.PartitionTraceMass

open BoxIntegral Filter Function Set MeasureTheory SpaceTimeCoordinates
open scoped BigOperators ContDiff

variable {d : ℕ} {b c : ℝ} {hbc : b < c}

/-- A strictly positive continuous source trace has a strictly positive
actual weighted integral on every nondegenerate closed time cylinder. -/
theorem weighted_traceIntegral_pos (b c : ℝ) (hbc : b < c)
    (F : ℝ × Torus d → ℝ)
    (hF : ContinuousOn F (Icc b c ×ˢ (univ : Set (Torus d))))
    (hpos : ∀ p ∈ Icc b c ×ˢ (univ : Set (Torus d)), 0 < F p) :
    0 < ∫ t in Icc b c, ∫ y : Torus d, Real.exp (-t) * F (t, y) ∂torusVolume d := by
  let S : Set (ℝ × Torus d) := Icc b c ×ˢ univ
  let μ : Measure (ℝ × Torus d) := (volume : Measure ℝ).prod (torusVolume d)
  let G : ℝ × Torus d → ℝ := fun p => Real.exp (-p.1) * F p
  have hw : Continuous (fun p : ℝ × Torus d => Real.exp (-p.1)) := by fun_prop
  have hG : ContinuousOn G S := hw.continuousOn.mul hF
  have hi : IntegrableOn G S μ :=
    hG.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hGpos (p : ℝ × Torus d) (hp : p ∈ S) : 0 < G p :=
    mul_pos (Real.exp_pos _) (hpos p hp)
  have hnon : 0 ≤ᵐ[μ.restrict S] G := by
    filter_upwards [ae_restrict_mem hS] with p hp
    exact (hGpos p hp).le
  have hsupport : Function.support G ∩ S = S := by
    apply inter_eq_right.mpr
    intro p hp
    exact (hGpos p hp).ne'
  have hmeasure : 0 < μ S := by
    change 0 < ((volume : Measure ℝ).prod (torusVolume d))
      (Icc b c ×ˢ (univ : Set (Torus d)))
    rw [Measure.prod_prod, torusVolume_univ, mul_one, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hbc)
  have hpositive : 0 < ∫ p in S, G p ∂μ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hnon hi).mpr
    rwa [hsupport]
  have hiprod : Integrable G
      (((volume : Measure ℝ).restrict (Icc b c)).prod (torusVolume d)) :=
    TorusCylinderIntegral.continuousOn_cylinder_integrable b c G hG
  calc
    0 < ∫ p in S, G p ∂μ := hpositive
    _ = ∫ p, G p ∂(((volume : Measure ℝ).restrict (Icc b c)).prod (torusVolume d)) := by
      change (∫ p, G p ∂(((volume : Measure ℝ).prod (torusVolume d)).restrict
        (Icc b c ×ˢ (univ : Set (Torus d))))) = _
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    _ = _ := integral_prod G hiprod

private theorem cell_mass_arithmetic {D eigenvalueBound ρ A B M : ℝ}
    (hD : 0 < D) (hEigenNonneg : 0 ≤ eigenvalueBound) (hρ : ρ ^ 2 = eigenvalueBound / 2)
    (hB : B ≤ A * (2 * D * eigenvalueBound)) (hhalf : (1 / 2 : ℝ) * A ≤ M) :
    (1 / (8 * D)) * B ≤ ρ ^ 2 * M := by
  have hmul := mul_le_mul_of_nonneg_left hhalf
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hD.le) hEigenNonneg)
  rw [hρ]
  calc
    (1 / (8 * D)) * B = B / (8 * D) := by ring
    _ ≤ (eigenvalueBound / 2) * M := by
      apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hD)).mpr
      nlinarith

private theorem cell_weighted_trace_bound
    (J : Box (Fin (d + 1))) (F : ℝ × Torus d → ℝ)
    (hg : IntegrableOn (fun p : LocalizedStress.SpaceTime d =>
      Real.exp (-p.1) * F (p.1, torusProjection d p.2)) (openCell J) volume)
    (D trace eigenvalueBound ρ : ℝ) (hD : 0 < D)
    (hEigenNonneg : 0 ≤ eigenvalueBound) (htrace : trace / D ≤ eigenvalueBound)
    (hρ : ρ ^ 2 = eigenvalueBound / 2)
    (χ : LocalizedStress.SpaceTime d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hsupport : tsupport χ ⊆ openCell J)
    (hhalf : (1 / 2 : ℝ) * (∫ p in openCell J, Real.exp (-p.1)) ≤
      ∫ p : LocalizedStress.SpaceTime d, Real.exp (-p.1) * ‖χ p‖ ^ 2)
    (hcompare : ∀ p ∈ closedCell J,
      (1 / 2 : ℝ) * F (p.1, torusProjection d p.2) ≤ trace) :
    (1 / (8 * D)) * (∫ p in openCell J,
      Real.exp (-p.1) * F (p.1, torusProjection d p.2)) ≤
        ρ ^ 2 * (∫ p : LocalizedStress.SpaceTime d,
          Real.exp (-p.1) * ‖χ p‖ ^ 2) := by
  have hweight : IntegrableOn
      (fun p : LocalizedStress.SpaceTime d => Real.exp (-p.1)) (openCell J) volume := by
    have hc : Continuous (fun p : LocalizedStress.SpaceTime d => Real.exp (-p.1)) := by
      fun_prop
    exact (hc.continuousOn.integrableOn_compact
      (openCell_properties J).2.2).mono_set subset_closure
  have hcutoff : Integrable
      (fun p : LocalizedStress.SpaceTime d => Real.exp (-p.1) * ‖χ p‖ ^ 2) volume :=
    ChartVolume.weighted_norm_sq_integrable hχ.continuous hs
  have hcutoffFull :
      (∫ p in openCell J, Real.exp (-p.1) * ‖χ p‖ ^ 2) =
        ∫ p : LocalizedStress.SpaceTime d, Real.exp (-p.1) * ‖χ p‖ ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have hz : χ p = 0 := by
      by_contra hne
      exact hp (hsupport (subset_tsupport _ hne))
    change Real.exp (-p.1) * ‖χ p‖ ^ 2 = 0
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have htrace' : trace ≤ eigenvalueBound * D := (div_le_iff₀ hD).mp htrace
  have hpoint (p : LocalizedStress.SpaceTime d) (hp : p ∈ openCell J) :
      F (p.1, torusProjection d p.2) ≤ 2 * D * eigenvalueBound := by
    have h := hcompare p (Box.Ioo_subset_Icc J hp)
    nlinarith
  have hB : (∫ p in openCell J, Real.exp (-p.1) * F (p.1, torusProjection d p.2)) ≤
      (∫ p in openCell J, Real.exp (-p.1)) * (2 * D * eigenvalueBound) := by
    calc
      _ ≤ ∫ p in openCell J, Real.exp (-p.1) * (2 * D * eigenvalueBound) := by
        apply integral_mono_ae hg (hweight.mul_const (2 * D * eigenvalueBound))
        filter_upwards [ae_restrict_mem (openCell_properties J).1.measurableSet] with p hp
        exact mul_le_mul_of_nonneg_left (hpoint p hp) (Real.exp_pos _).le
      _ = _ := integral_mul_const _ _
  have hhalfCell : (1 / 2 : ℝ) * (∫ p in openCell J, Real.exp (-p.1)) ≤
      ∫ p in openCell J, Real.exp (-p.1) * ‖χ p‖ ^ 2 := by
    rw [hcutoffFull]
    exact hhalf
  have hbound := cell_mass_arithmetic hD hEigenNonneg hρ hB hhalfCell
  rwa [hcutoffFull] at hbound

private theorem sum_openCell_integral_eq_closedCell
    {I : Box (Fin (d + 1))} (π : TaggedPrepartition I) (hπ : π.IsPartition)
    (g : LocalizedStress.SpaceTime d → ℝ)
    (hg : ∀ i : ↑π.boxes, IntegrableOn g (openCell i.val) volume) :
    (∑ i : ↑π.boxes, ∫ p in openCell i.val, g p) = ∫ p in closedCell I, g p := by
  classical
  obtain ⟨hdisjoint, hcover⟩ := open_cells_disjoint_ae_cover π.toPrepartition hπ
  have hdisjoint' : Pairwise (fun i j : ↑π.boxes =>
      Disjoint (openCell i.val) (openCell j.val)) := by
    intro i j hij
    exact hdisjoint i.property j.property (fun heq => hij (Subtype.ext heq))
  have hUnion : (⋃ i : ↑π.boxes, openCell i.val) =
      ⋃ J ∈ π.boxes, openCell J := by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.val, i.property, hi⟩
    · rintro ⟨J, hJ, hp⟩
      exact ⟨⟨J, hJ⟩, hp⟩
  have hcover' : (⋃ i : ↑π.boxes, openCell i.val) =ᵐ[volume] closedCell I := by
    rw [hUnion]
    exact hcover
  have hiUnion :
      (∫ p in ⋃ i : ↑π.boxes, openCell i.val, g p) =
        ∑ i : ↑π.boxes, ∫ p in openCell i.val, g p :=
    integral_iUnion_fintype (μ := (volume : Measure (LocalizedStress.SpaceTime d)))
      (f := g) (s := fun i : ↑π.boxes => openCell i.val)
      (fun i => (openCell_properties i.val).1.measurableSet) hdisjoint' hg
  exact hiUnion.symm.trans (setIntegral_congr_set hcover')

/-- The actual fixed cutoff family carries at least `1/(8d)` of the source
weighted trace integral. The supplied cutoffs and frozen numbers have the
same native box index; no frequency or wave-energy conclusion is assumed. -/
theorem cutoffMass_ge_traceIntegral
    (hd : 0 < d) (π : TaggedPrepartition (cylinderBox d b c hbc)) (hπ : π.IsPartition)
    (F : ℝ × Torus d → ℝ)
    (hF : ContinuousOn F (Icc b c ×ˢ (univ : Set (Torus d))))
    (trace eigenvalue ρ : ↑π.boxes → ℝ)
    (hEigenNonneg : ∀ i, 0 ≤ eigenvalue i)
    (htrace : ∀ i, trace i / (d : ℝ) ≤ eigenvalue i)
    (hρ : ∀ i, (ρ i) ^ 2 = eigenvalue i / 2)
    (χ : ↑π.boxes → LocalizedStress.SpaceTime d → ℝ)
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (hsupport : ∀ i, tsupport (χ i) ⊆ openCell i.val)
    (hhalf : ∀ i, (1 / 2 : ℝ) * (∫ p in openCell i.val, Real.exp (-p.1)) ≤
      ∫ p : LocalizedStress.SpaceTime d, Real.exp (-p.1) * ‖χ i p‖ ^ 2)
    (hcompare : ∀ i p, p ∈ closedCell i.val →
      (1 / 2 : ℝ) * F (p.1, torusProjection d p.2) ≤ trace i) :
    (1 / (8 * (d : ℝ))) *
        (∫ t in Icc b c, ∫ y : Torus d, Real.exp (-t) * F (t, y) ∂torusVolume d) ≤
      FiniteWaveGain.cutoffMass χ ρ := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let g : LocalizedStress.SpaceTime d → ℝ :=
    fun p => Real.exp (-p.1) * F (p.1, torusProjection d p.2)
  have hw : Continuous (fun p : ℝ × Torus d => Real.exp (-p.1)) := by fun_prop
  have hG : ContinuousOn (fun p : ℝ × Torus d => Real.exp (-p.1) * F p)
      (Icc b c ×ˢ (univ : Set (Torus d))) := hw.continuousOn.mul hF
  obtain ⟨hgOuter, hOuter⟩ :=
    TorusCylinderIntegral.continuousOn_closedCell_lift b c hbc
      (fun p : ℝ × Torus d => Real.exp (-p.1) * F p) hG
  have hg (i : ↑π.boxes) : IntegrableOn g (openCell i.val) volume := by
    apply hgOuter.mono_set
    intro p hp
    exact (Box.le_iff_Icc.mp (π.toPrepartition.le_of_mem i.property))
      (Box.Ioo_subset_Icc i.val hp)
  have hcell (i : ↑π.boxes) :
      (1 / (8 * (d : ℝ))) * (∫ p in openCell i.val, g p) ≤
        (ρ i) ^ 2 * (∫ p : LocalizedStress.SpaceTime d,
          Real.exp (-p.1) * ‖χ i p‖ ^ 2) :=
    cell_weighted_trace_bound i.val F (hg i) (d : ℝ) (trace i) (eigenvalue i) (ρ i)
      hdR (hEigenNonneg i) (htrace i) (hρ i) (χ i) (hχ i) (hs i)
      (hsupport i) (hhalf i) (hcompare i)
  have hsumIntegral : (∑ i : ↑π.boxes, ∫ p in openCell i.val, g p) =
      ∫ t in Icc b c, ∫ y : Torus d, Real.exp (-t) * F (t, y) ∂torusVolume d :=
    (sum_openCell_integral_eq_closedCell π hπ g hg).trans hOuter
  have hsum : (∑ i : ↑π.boxes,
      (1 / (8 * (d : ℝ))) * (∫ p in openCell i.val, g p)) ≤
      FiniteWaveGain.cutoffMass χ ρ :=
    Finset.sum_le_sum (fun i _ => hcell i)
  rw [← Finset.mul_sum, hsumIntegral] at hsum
  exact hsum

/-- Strict source trace positivity gives positive mass for the same actual
cutoff family, using the proved bound rather than assuming a mass gap. -/
theorem cutoffMass_pos
    (hd : 0 < d) (π : TaggedPrepartition (cylinderBox d b c hbc)) (hπ : π.IsPartition)
    (F : ℝ × Torus d → ℝ)
    (hF : ContinuousOn F (Icc b c ×ˢ (univ : Set (Torus d))))
    (trace eigenvalue ρ : ↑π.boxes → ℝ)
    (hEigenNonneg : ∀ i, 0 ≤ eigenvalue i)
    (htrace : ∀ i, trace i / (d : ℝ) ≤ eigenvalue i)
    (hρ : ∀ i, (ρ i) ^ 2 = eigenvalue i / 2)
    (χ : ↑π.boxes → LocalizedStress.SpaceTime d → ℝ)
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (hsupport : ∀ i, tsupport (χ i) ⊆ openCell i.val)
    (hhalf : ∀ i, (1 / 2 : ℝ) * (∫ p in openCell i.val, Real.exp (-p.1)) ≤
      ∫ p : LocalizedStress.SpaceTime d, Real.exp (-p.1) * ‖χ i p‖ ^ 2)
    (hcompare : ∀ i p, p ∈ closedCell i.val →
      (1 / 2 : ℝ) * F (p.1, torusProjection d p.2) ≤ trace i)
    (hFpos : ∀ p ∈ Icc b c ×ˢ (univ : Set (Torus d)), 0 < F p) :
    0 < FiniteWaveGain.cutoffMass χ ρ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hfactor : 0 < 1 / (8 * (d : ℝ)) :=
    one_div_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 8) hdR)
  exact (mul_pos hfactor (weighted_traceIntegral_pos b c hbc F hF hFpos)).trans_le
    (cutoffMass_ge_traceIntegral hd π hπ F hF trace eigenvalue ρ hEigenNonneg htrace hρ
      χ hχ hs hsupport hhalf hcompare)

end AdmissibleEuler.PartitionTraceMass

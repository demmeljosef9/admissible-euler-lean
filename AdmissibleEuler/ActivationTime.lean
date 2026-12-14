module

public import AdmissibleEuler.WeightedEnergy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Choosing the positive-deficit activation time

The first choice in the proof of `deficite-smoothing` requires a positive
time at which the energy gap is positive, while the accumulated weighted
gap before that time is at most one quarter of the total deficit.

Nonnegativity and integrability are sufficient. Cumulative integrals over
`[0,b]` converge to the full half-line integral and are continuous on each
finite interval. The intermediate value theorem supplies a prefix with
one eighth of the total mass. That prefix contains a point of positive
integrand in `(0,b]`; monotonicity of the cumulative integral gives the
desired quarter bound. Null singleton measure justifies excluding time
zero. The integrand may vanish on an arbitrarily long initial interval.

The subsolution specialization derives all hypotheses from the existing
energy and weighted-integrability theorems. It does not construct the
continuation or the subsequent smoothed fields in Lemma 3.

The final lemma also supplies the compact-interval selection used in
Lemma 3(g): any integrable tail whose mass strictly exceeds a target has
that much mass on a compact nondegenerate interval strictly after its
initial endpoint. The strict tail-mass inequality remains a hypothesis
until the preceding smoothing estimates are established.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped Topology

/-- A nonnegative integrable half-line function with positive total mass
has a positive value at some positive time before one quarter of that
mass has accumulated. No continuity of the integrand is assumed. -/
theorem exists_positive_time_with_small_prefix (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ici (0 : ℝ)))
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (hpos : 0 < ∫ t in Ici (0 : ℝ), f t) :
    ∃ a : ℝ, 0 < a ∧ 0 < f a ∧
      (∫ t in Icc (0 : ℝ) a, f t) ≤ (∫ t in Ici (0 : ℝ), f t) / 4 := by
  classical
  let D : ℝ := ∫ t in Ici (0 : ℝ), f t
  let F : ℝ → ℝ := fun b => ∫ t in Icc (0 : ℝ) b, f t
  have hD : 0 < D := hpos
  have hUnion : (⋃ b : ℝ, Icc (0 : ℝ) b) = Ici (0 : ℝ) := by
    ext t
    constructor
    · intro ht
      rcases mem_iUnion.mp ht with ⟨b, hb⟩
      exact hb.1
    · intro ht
      exact mem_iUnion.mpr ⟨t, ht, le_rfl⟩
  have hmono : Monotone (fun b : ℝ => Icc (0 : ℝ) b) := by
    intro a b hab t ht
    exact ⟨ht.1, ht.2.trans hab⟩
  have hlim : Tendsto F atTop (𝓝 D) := by
    have hfi : IntegrableOn f (⋃ b : ℝ, Icc (0 : ℝ) b) := by
      simpa only [hUnion] using hf
    simpa only [F, D, hUnion] using
      (tendsto_setIntegral_of_monotone
        (fun b : ℝ => (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) b))) hmono hfi)
  have hevent : ∀ᶠ b : ℝ in atTop, D / 8 < F b :=
    hlim.eventually (lt_mem_nhds (show D / 8 < D by linarith))
  obtain ⟨B, hB, hFB⟩ := ((eventually_ge_atTop (0 : ℝ)).and hevent).exists
  have hF0 : F 0 = 0 := by simp [F]
  have hcont : ContinuousOn F (Icc (0 : ℝ) B) :=
    intervalIntegral.continuousOn_primitive_Icc
      (hf.mono_set (fun _ ht => ht.1))
  have htarget : D / 8 ∈ Icc (F 0) (F B) := by
    constructor
    · rw [hF0]
      linarith
    · exact hFB.le
  obtain ⟨b, _hb, hFb⟩ := (intermediate_value_Icc hB hcont) htarget
  have hprefixpos : 0 < ∫ t in Ioc (0 : ℝ) b, f t := by
    rw [← integral_Icc_eq_integral_Ioc]
    change 0 < F b
    rw [hFb]
    linarith
  have hex : ∃ a ∈ Ioc (0 : ℝ) b, 0 < f a := by
    by_contra hnone
    have hnonpos : ∀ t ∈ Ioc (0 : ℝ) b, f t ≤ 0 := by
      intro t ht
      exact le_of_not_gt (fun hft => hnone ⟨t, ht, hft⟩)
    have hint : (∫ t in Ioc (0 : ℝ) b, f t) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hnonpos t ht
    linarith
  obtain ⟨a, ha, hfa⟩ := hex
  refine ⟨a, ha.1, hfa, ?_⟩
  have hprefixle : (∫ t in Icc (0 : ℝ) a, f t) ≤
      ∫ t in Icc (0 : ℝ) b, f t := by
    have hsubset : Icc (0 : ℝ) a ⊆ Icc (0 : ℝ) b := by
      intro t ht
      exact ⟨ht.1, ht.2.trans ha.2⟩
    have hrestrict : (volume : Measure ℝ).restrict (Icc (0 : ℝ) a) ≤
        volume.restrict (Icc (0 : ℝ) b) :=
      Measure.restrict_mono hsubset le_rfl
    apply integral_mono_measure hrestrict
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hnonneg t ht.1
    · exact hf.mono_set (fun _ ht => ht.1)
  calc
    (∫ t in Icc (0 : ℝ) a, f t) ≤ ∫ t in Icc (0 : ℝ) b, f t := hprefixle
    _ = D / 8 := hFb
    _ ≤ (∫ t in Ici (0 : ℝ), f t) / 4 := by change D / 8 ≤ D / 4; linarith

/-- The genuine activation-time choice at the start of Lemma 3 follows
from an actual source subsolution with positive deficit. It permits an
initial interval of zero gap and uses the path's actual value at `a`. -/
theorem IsSubsolution.exists_activationTime {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (hD : 0 < energyDeficit E (fun t => (v t : VelocityL2 d))) :
    ∃ a : ℝ, 0 < a ∧ 0 < E - kineticEnergy (v a : VelocityL2 d) ∧
      (∫ t in Icc (0 : ℝ) a, timeWeight t * (E - kineticEnergy (v t : VelocityL2 d))) ≤
        energyDeficit E (fun t => (v t : VelocityL2 d)) / 4 := by
  obtain ⟨a, ha, hpositive, hprefix⟩ :=
    exists_positive_time_with_small_prefix
      (fun t => timeWeight t * (E - kineticEnergy (v t : VelocityL2 d)))
      (energyDeficit_integrable_of_bound (fun t => (v t : VelocityL2 d))
        (solenoidal_weak_continuousOn_inclusion h.weakly_continuous)
        h.kineticEnergy_le)
      (fun t ht => mul_nonneg (Real.exp_pos (-t)).le
        (sub_nonneg.mpr (h.kineticEnergy_le t ht))) hD
  refine ⟨a, ha, ?_, hprefix⟩
  by_contra hgap
  have hnonpos : timeWeight a * (E - kineticEnergy (v a : VelocityL2 d)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-a)).le (le_of_not_gt hgap)
  exact (not_le_of_gt hpositive) hnonpos

/-- The compact-interval mass capture at the end of Lemma 3. Integrability
and a strict tail-mass inequality suffice, even for a signed integrand.
The endpoints satisfy `a < b < c`, so the resulting compact interval
`[b,c]` lies strictly inside `(a,∞)`. -/
theorem exists_compact_interval_integral_gt (f : ℝ → ℝ) {a r : ℝ}
    (hf : IntegrableOn f (Ioi a))
    (hmass : r < ∫ t in Ioi a, f t) :
    ∃ b c : ℝ, a < b ∧ b < c ∧ r < ∫ t in Icc b c, f t := by
  have hnear : ∀ᶠ b : ℝ in nhdsWithin a (Ioi a),
      r < ∫ t in Ioi b, f t :=
    (hf.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).eventually
      (lt_mem_nhds hmass)
  have hright : ∀ᶠ b : ℝ in nhdsWithin a (Ioi a), a < b := self_mem_nhdsWithin
  obtain ⟨b, hb, hbmass⟩ := (hright.and hnear).exists
  have hfi : IntegrableOn f (Ici b) :=
    hf.mono_set (fun t (ht : t ∈ Ici b) => hb.trans_le ht)
  have hUnion : (⋃ c : ℝ, Icc b c) = Ici b := by
    ext t
    constructor
    · intro ht
      rcases mem_iUnion.mp ht with ⟨c, hc⟩
      exact hc.1
    · intro ht
      exact mem_iUnion.mpr ⟨t, ht, le_rfl⟩
  have hmono : Monotone (fun c : ℝ => Icc b c) := by
    intro c e hce t ht
    exact ⟨ht.1, ht.2.trans hce⟩
  have hlim : Tendsto (fun c : ℝ => ∫ t in Icc b c, f t) atTop
      (𝓝 (∫ t in Ioi b, f t)) := by
    have hfi' : IntegrableOn f (⋃ c : ℝ, Icc b c) := by
      simpa only [hUnion] using hfi
    simpa only [hUnion, integral_Ici_eq_integral_Ioi] using
      (tendsto_setIntegral_of_monotone
        (fun c : ℝ => (measurableSet_Icc : MeasurableSet (Icc b c))) hmono hfi')
  have hlarge : ∀ᶠ c : ℝ in atTop, r < ∫ t in Icc b c, f t :=
    hlim.eventually (lt_mem_nhds hbmass)
  obtain ⟨c, hc, hcmass⟩ := ((eventually_ge_atTop (b + 1)).and hlarge).exists
  exact ⟨b, c, hb, by linarith, hcmass⟩

end AdmissibleEuler

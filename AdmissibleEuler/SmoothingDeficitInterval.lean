module

public import AdmissibleEuler.SubsolutionSlack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The quantitative conclusions at the end of source Lemma 3

The actual weighted classes of two source subsolutions obey the source
deficit stability estimate. The explicit minimum tolerance therefore gives
both the square-root distance bound and the `1 / (256 d)` deficit bound.

If the same two paths agree on the original prefix, that prefix consumes
at most one quarter of the old deficit. Exact splitting of the genuinely
integrable new deficit leaves strictly more than half the old deficit in
the open tail. The existing compact-interval selection theorem then gives
an actual interval strictly after activation. No interval conclusion,
strong time continuity, or extra pointwise representative is assumed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set

variable {d : ℕ}

private theorem actual_deficit_eq_weighted
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V) :
    energyDeficit E (hV.weightedVelocity : ℝ → VelocityL2 d) =
      energyDeficit E (fun t => (v t : VelocityL2 d)) := by
  exact energyDeficit_weightedPathL2 E (fun t => (v t : VelocityL2 d))
    (memLp_weightedTimeVolume_of_bound (fun t => (v t : VelocityL2 d))
      (solenoidal_weak_continuousOn_inclusion hV.weakly_continuous)
      hV.kineticEnergy_le)

/-- The source reverse-triangle estimate for the actual paths and their
canonical weighted classes. The coefficient uses the energy ceilings
derived from the two actual source subsolutions. -/
theorem IsSubsolution.energyDeficit_sub_bound
    {u₀ : SolenoidalL2 d} {E : ℝ} {v w : ℝ → SolenoidalL2 d}
    {V W : ℝ → MatrixSignedMeasure d}
    (hV : IsSubsolution u₀ E v V) (hW : IsSubsolution u₀ E w W) :
    |energyDeficit E (fun t => (w t : VelocityL2 d)) -
      energyDeficit E (fun t => (v t : VelocityL2 d))| ≤
        Real.sqrt (2 * E) * ‖hW.weightedVelocity - hV.weightedVelocity‖ := by
  have hb := energyDeficit_weighted_sub_bound E hW.weightedVelocity hV.weightedVelocity
  rw [actual_deficit_eq_weighted hW, actual_deficit_eq_weighted hV] at hb
  calc
    _ ≤ (1 / 2 : ℝ) * (‖hW.weightedVelocity‖ + ‖hV.weightedVelocity‖) *
        ‖hW.weightedVelocity - hV.weightedVelocity‖ := hb
    _ ≤ Real.sqrt (2 * E) * ‖hW.weightedVelocity - hV.weightedVelocity‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      linarith only [hW.weightedVelocity_norm_le, hV.weightedVelocity_norm_le]

/-- The exact tolerance used to obtain source Lemma 3(e,f) is positive.
The added one in the denominator permits every energy ceiling, including
zero, without division by the square root of the energy. -/
theorem smoothingTolerance_pos (hd : 1 < d) {E D : ℝ} (hD : 0 < D) :
    0 < min (Real.sqrt D)
      (D / (256 * (d : ℝ) * (Real.sqrt (2 * E) + 1))) := by
  have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := lt_trans zero_lt_one hdR
  have hden : 0 < 256 * (d : ℝ) * (Real.sqrt (2 * E) + 1) := by positivity
  exact lt_min (Real.sqrt_pos.mpr hD) (div_pos hD hden)

/-- One actual weighted-distance tolerance gives both source Lemma 3(e)
and source Lemma 3(f), for the same two subsolutions and the same deficit.
No deficit estimate is added as an independent hypothesis. -/
theorem IsSubsolution.smoothing_estimates_of_weighted_close
    (hd : 1 < d) {u₀ : SolenoidalL2 d} {E : ℝ}
    {v w : ℝ → SolenoidalL2 d} {V W : ℝ → MatrixSignedMeasure d}
    (hV : IsSubsolution u₀ E v V) (hW : IsSubsolution u₀ E w W)
    (hclose : ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
      min (Real.sqrt (energyDeficit E (fun t => (v t : VelocityL2 d))))
        (energyDeficit E (fun t => (v t : VelocityL2 d)) /
          (256 * (d : ℝ) * (Real.sqrt (2 * E) + 1)))) :
    ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
        Real.sqrt (energyDeficit E (fun t => (v t : VelocityL2 d))) ∧
    |energyDeficit E (fun t => (w t : VelocityL2 d)) -
      energyDeficit E (fun t => (v t : VelocityL2 d))| ≤
        energyDeficit E (fun t => (v t : VelocityL2 d)) / (256 * (d : ℝ)) := by
  refine ⟨hclose.trans (min_le_left _ _), ?_⟩
  have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := lt_trans zero_lt_one hdR
  have hden : 0 < 256 * (d : ℝ) := by positivity
  have hR : 0 < Real.sqrt (2 * E) + 1 := by positivity
  have hscale : ‖hW.weightedVelocity - hV.weightedVelocity‖ *
      (256 * (d : ℝ) * (Real.sqrt (2 * E) + 1)) ≤
        energyDeficit E (fun t => (v t : VelocityL2 d)) :=
    (le_div_iff₀ (mul_pos hden hR)).mp (hclose.trans (min_le_right _ _))
  apply (hV.energyDeficit_sub_bound hW).trans
  apply (le_div_iff₀ hden).mpr
  calc
    (Real.sqrt (2 * E) * ‖hW.weightedVelocity - hV.weightedVelocity‖) *
        (256 * (d : ℝ)) ≤
        ((Real.sqrt (2 * E) + 1) * ‖hW.weightedVelocity - hV.weightedVelocity‖) *
          (256 * (d : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hden.le
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = ‖hW.weightedVelocity - hV.weightedVelocity‖ *
        (256 * (d : ℝ) * (Real.sqrt (2 * E) + 1)) := by ring
    _ ≤ energyDeficit E (fun t => (v t : VelocityL2 d)) := hscale

/-- The actual final interval selection in source Lemma 3(g). The old
prefix and the quantitative deficit estimate force the new open tail to
contain strictly more than half the original deficit. Genuine
integrability follows from the actual source subsolutions. -/
theorem IsSubsolution.exists_deficit_interval_of_close
    (hd : 1 < d) {u₀ : SolenoidalL2 d} {E : ℝ}
    {v w : ℝ → SolenoidalL2 d} {V W : ℝ → MatrixSignedMeasure d}
    (hV : IsSubsolution u₀ E v V) (hW : IsSubsolution u₀ E w W)
    (hD : 0 < energyDeficit E (fun t => (v t : VelocityL2 d)))
    (a : ℝ) (ha : 0 < a)
    (hsame : ∀ t ∈ Icc (0 : ℝ) a, w t = v t)
    (hprefix : (∫ t in Icc (0 : ℝ) a,
      timeWeight t * (E - kineticEnergy (v t : VelocityL2 d))) ≤
        energyDeficit E (fun t => (v t : VelocityL2 d)) / 4)
    (hclose : |energyDeficit E (fun t => (w t : VelocityL2 d)) -
      energyDeficit E (fun t => (v t : VelocityL2 d))| ≤
        energyDeficit E (fun t => (v t : VelocityL2 d)) / (256 * (d : ℝ))) :
    ∃ b c : ℝ, a < b ∧ b < c ∧
      energyDeficit E (fun t => (v t : VelocityL2 d)) / 2 ≤
        ∫ t in Icc b c, timeWeight t * (E - kineticEnergy (w t : VelocityL2 d)) := by
  let f : ℝ → ℝ := fun t => timeWeight t * (E - kineticEnergy (w t : VelocityL2 d))
  have hf : IntegrableOn f (Ici (0 : ℝ)) :=
    energyDeficit_integrable_of_bound (fun t => (w t : VelocityL2 d))
      (solenoidal_weak_continuousOn_inclusion hW.weakly_continuous) hW.kineticEnergy_le
  have hpre_eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) :
      f t = timeWeight t * (E - kineticEnergy (v t : VelocityL2 d)) := by
    dsimp only [f]
    rw [hsame t ht]
  have hpre : IntegrableOn f (Icc (0 : ℝ) a) :=
    ((energyDeficit_integrable_of_bound (fun t => (v t : VelocityL2 d))
      (solenoidal_weak_continuousOn_inclusion hV.weakly_continuous)
      hV.kineticEnergy_le).mono_set (fun _ ht => ht.1)).congr_fun
        (fun t ht => (hpre_eq t ht).symm) measurableSet_Icc
  have htail : IntegrableOn f (Ioi a) :=
    hf.mono_set (fun _ ht => ha.le.trans ht.le)
  have hunion : Icc (0 : ℝ) a ∪ Ioi a = Ici (0 : ℝ) := by
    ext t
    constructor
    · rintro (ht | ht)
      · exact ht.1
      · exact ha.le.trans ht.le
    · intro ht
      by_cases hta : t ≤ a
      · exact Or.inl ⟨ht, hta⟩
      · exact Or.inr (lt_of_not_ge hta)
  have hdis : Disjoint (Icc (0 : ℝ) a) (Ioi a) := by
    apply Set.disjoint_left.mpr
    intro t ht hta
    exact (not_lt_of_ge ht.2) hta
  have hsplit : energyDeficit E (fun t => (w t : VelocityL2 d)) =
      (∫ t in Icc (0 : ℝ) a, f t) + ∫ t in Ioi a, f t := by
    change (∫ t in Ici (0 : ℝ), f t) = _
    rw [← hunion]
    exact setIntegral_union hdis measurableSet_Ioi hpre htail
  have hnewprefix : (∫ t in Icc (0 : ℝ) a, f t) ≤
      energyDeficit E (fun t => (v t : VelocityL2 d)) / 4 := by
    rw [setIntegral_congr_fun measurableSet_Icc hpre_eq]
    exact hprefix
  have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := lt_trans zero_lt_one hdR
  have hden : 0 < 256 * (d : ℝ) := by positivity
  have hden4 : (4 : ℝ) < 256 * (d : ℝ) := by linarith
  have herror : energyDeficit E (fun t => (v t : VelocityL2 d)) / (256 * (d : ℝ)) <
      energyDeficit E (fun t => (v t : VelocityL2 d)) / 4 := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith only [mul_pos hD (sub_pos.mpr hden4)]
  have htailmass : energyDeficit E (fun t => (v t : VelocityL2 d)) / 2 <
      ∫ t in Ioi a, f t := by
    have hbelow := (abs_le.mp hclose).1
    linarith only [hsplit, hnewprefix, hbelow, herror]
  obtain ⟨b, c, hab, hbc, hmass⟩ := exists_compact_interval_integral_gt f htail htailmass
  exact ⟨b, c, hab, hbc, hmass.le⟩

/-- One explicit distance tolerance, together with the actual retained
prefix, yields all three quantitative conclusions (e), (f), and (g) for
the same successor subsolution and one actual compact interval. -/
theorem IsSubsolution.exists_deficit_interval_of_weighted_close
    (hd : 1 < d) {u₀ : SolenoidalL2 d} {E : ℝ}
    {v w : ℝ → SolenoidalL2 d} {V W : ℝ → MatrixSignedMeasure d}
    (hV : IsSubsolution u₀ E v V) (hW : IsSubsolution u₀ E w W)
    (hD : 0 < energyDeficit E (fun t => (v t : VelocityL2 d)))
    (a : ℝ) (ha : 0 < a)
    (hsame : ∀ t ∈ Icc (0 : ℝ) a, w t = v t)
    (hprefix : (∫ t in Icc (0 : ℝ) a,
      timeWeight t * (E - kineticEnergy (v t : VelocityL2 d))) ≤
        energyDeficit E (fun t => (v t : VelocityL2 d)) / 4)
    (hclose : ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
      min (Real.sqrt (energyDeficit E (fun t => (v t : VelocityL2 d))))
        (energyDeficit E (fun t => (v t : VelocityL2 d)) /
          (256 * (d : ℝ) * (Real.sqrt (2 * E) + 1)))) :
    ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
        Real.sqrt (energyDeficit E (fun t => (v t : VelocityL2 d))) ∧
    |energyDeficit E (fun t => (w t : VelocityL2 d)) -
      energyDeficit E (fun t => (v t : VelocityL2 d))| ≤
        energyDeficit E (fun t => (v t : VelocityL2 d)) / (256 * (d : ℝ)) ∧
    ∃ b c : ℝ, a < b ∧ b < c ∧
      energyDeficit E (fun t => (v t : VelocityL2 d)) / 2 ≤
        ∫ t in Icc b c, timeWeight t * (E - kineticEnergy (w t : VelocityL2 d)) := by
  obtain ⟨hdist, hdeficit⟩ := hV.smoothing_estimates_of_weighted_close hd hW hclose
  exact ⟨hdist, hdeficit,
    hV.exists_deficit_interval_of_close hd hW hD a ha hsame hprefix hdeficit⟩

end AdmissibleEuler

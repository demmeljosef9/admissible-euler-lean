module

public import AdmissibleEuler.Smoothing
public import AdmissibleEuler.LocalPerturbationSuccessor

/-!
# Source Lemma 5: an actual quantitative successor

Positive deficit invokes the full same-witness smoothing construction,
restricts its continuous fields to the actual selected compact interval,
and applies the actual local oscillation construction. Zero deficit keeps
the original subsolution. The same successor has both exact source bounds.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set

/-- Source Lemma 5, with a genuine successor subsolution and the exact
contraction and weighted increment bounds. No analytic construction or
successor-existence statement is assumed. The generalized ceiling may be
any source-permitted E; the paper uses the initial kinetic energy. -/
theorem IsSubsolution.exists_perturbation_step {d : ℕ} (hd : 1 < d)
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V) :
    ∃ (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d)
      (hW : IsSubsolution u₀ E w W),
      energyDeficit E (fun t => (w t : VelocityL2 d)) ≤
          iterationRate d * energyDeficit E (fun t => (v t : VelocityL2 d)) ∧
        ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
          3 * Real.sqrt (energyDeficit E (fun t => (v t : VelocityL2 d))) := by
  by_cases hzero : energyDeficit E (fun t => (v t : VelocityL2 d)) = 0
  · refine ⟨v, V, hV, ?_, ?_⟩
    · simp only [hzero, mul_zero, le_refl]
    · simp only [hzero, sub_self, norm_zero, Real.sqrt_zero, mul_zero, le_refl]
  · have hpos : 0 < energyDeficit E (fun t => (v t : VelocityL2 d)) :=
      lt_of_le_of_ne (energyDeficit_nonneg_of_bound _ hV.kineticEnergy_le) (Ne.symm hzero)
    obtain ⟨a, b, c, w, W, hW, f, A, ha, hab, hbc, _hprefix, hf, hA,
        hwf, hWA, hsym, hR, htrace, hdist, hdeficit, hmass⟩ :=
      hV.exists_smoothing hd hpos
    have hsubset : Icc b c ×ˢ (univ : Set (Torus d)) ⊆
        Ioi a ×ˢ (univ : Set (Torus d)) := by
      intro p hp
      exact ⟨hab.trans_le hp.1.1, hp.2⟩
    obtain ⟨vNext, VNext, hNext, hdrop, hinc⟩ :=
      LocalPerturbationSuccessor.exists_successor_of_smoothing hd hV hpos w W hW
        b c (ha.trans hab) hbc f (hf.mono hsubset) A (hA.mono hsubset)
        (fun t ht => hwf t (hab.trans_le ht.1))
        (fun t ht => hWA t (hab.trans_le ht.1))
        (fun t ht => hsym t (hab.trans_le ht.1))
        (fun t ht => hR t (hab.trans_le ht.1))
        (fun t ht => htrace t (hab.trans_le ht.1)) hmass hdist hdeficit
    exact ⟨vNext, VNext, hNext, hdrop, hinc⟩

end AdmissibleEuler

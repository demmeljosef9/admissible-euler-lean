module

public import AdmissibleEuler.SmoothingPreparation
public import AdmissibleEuler.SmoothingDeficitInterval
public import AdmissibleEuler.VariableScaleWeakEquation

/-!
# Source smoothing with an arbitrarily small weighted distance

One activation time, the actual restarted convex blend, and one positive
scale supply the constructed variable-scale velocity and normalized
moment. Their proved tail weak equation gives an actual source
subsolution. The same witnesses have the retained original prefix,
jointly continuous tail representatives, strictly positive Reynolds
matrix, exact trace energy, and all three source quantitative estimates.

The displayed pointwise fields extend the actual subtype-valued smoothing
fields by zero outside the open tail. Their continuity is asserted only
on that tail. At every tail time they represent the same actual L²
velocity and signed moment; no global or jointly measurable pointwise
representative of the original velocity is assumed.

The theorem retains the existing arbitrary generalized ceiling `E`.
Specializing `E` to the kinetic energy of the original datum is exactly
source Lemma `deficite-smoothing`, including its common witnesses and all
seven conclusions. In addition, the same smoothing can be made arbitrarily
close in the weighted L2 norm. The construction already permits any positive
tolerance; taking its minimum with the source tolerance proves this stronger
choice. This extra control is used to preserve a scalar pairing in U1.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set SmoothLinearWeakEquation MatrixPerturbation

variable {d : ℕ}

private def smoothingTailExtension {F : Type*} [Zero F] (a : ℝ)
    (f : Ioi a → Torus d → F) (t : ℝ) (x : Torus d) : F :=
  if ht : a < t then f ⟨t, ht⟩ x else 0

private theorem smoothingTailExtension_eq {F : Type*} [Zero F] (a : ℝ)
    (f : Ioi a → Torus d → F) (t : ℝ) (ht : a < t) :
    smoothingTailExtension a f t = f ⟨t, ht⟩ := by
  funext x
  simp only [smoothingTailExtension, dif_pos ht]

private theorem smoothingTailExtension_continuousOn
    {F : Type*} [Zero F] [TopologicalSpace F] (a : ℝ)
    (f : Ioi a → Torus d → F)
    (hf : Continuous (fun p : Ioi a × Torus d => f p.1 p.2)) :
    ContinuousOn (fun p : ℝ × Torus d => smoothingTailExtension a f p.1 p.2)
      (Ioi a ×ˢ (univ : Set (Torus d))) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have ht : Continuous
      (fun p : (Ioi a ×ˢ (univ : Set (Torus d))) =>
        (⟨p.val.1, p.property.1⟩ : Ioi a)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk (fun p => p.property.1)
  have hx : Continuous
      (fun p : (Ioi a ×ˢ (univ : Set (Torus d))) => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hc := hf.comp (ht.prodMk hx)
  have heq :
      (fun p : (Ioi a ×ˢ (univ : Set (Torus d))) =>
        smoothingTailExtension a f p.val.1 p.val.2) =
      (fun p : (Ioi a ×ˢ (univ : Set (Torus d))) =>
        f ⟨p.val.1, p.property.1⟩ p.val.2) := by
    funext p
    exact congrFun (smoothingTailExtension_eq a f p.val.1 p.property.1) p.val.2
  change Continuous (fun p : (Ioi a ×ˢ (univ : Set (Torus d))) =>
    smoothingTailExtension a f p.val.1 p.val.2)
  rw [heq]
  simpa only [Function.comp_def] using hc

/-- Source Lemma 3 with arbitrarily small weighted distance, all seven
conclusions, and the explicit bridges
from its continuous pointwise tail fields to the same actual L² velocity
and signed matrix-measure family. All construction and analytic inputs
are proved; the statement has no smoothing, covariance, or weak-equation
hypothesis beyond the original source subsolution. -/
theorem IsSubsolution.exists_smoothing_close
    (hd : 1 < d) {u₀ : SolenoidalL2 d} {E : ℝ}
    {v : ℝ → SolenoidalL2 d} {V : ℝ → MatrixSignedMeasure d}
    (hV : IsSubsolution u₀ E v V)
    (hD : 0 < energyDeficit E (fun t => (v t : VelocityL2 d)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a b c : ℝ) (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d)
      (hW : IsSubsolution u₀ E w W)
      (f : ℝ → Torus d → SpatialVector d)
      (A : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ),
      0 < a ∧ a < b ∧ b < c ∧
      (∀ t ∈ Icc (0 : ℝ) a, w t = v t ∧ W t = V t) ∧
      ContinuousOn (fun p : ℝ × Torus d => f p.1 p.2)
        (Ioi a ×ˢ (univ : Set (Torus d))) ∧
      ContinuousOn (fun p : ℝ × Torus d => A p.1 p.2)
        (Ioi a ×ˢ (univ : Set (Torus d))) ∧
      (∀ t ∈ Ioi a,
        ((w t : VelocityL2 d) : Torus d → SpatialVector d) =ᵐ[torusVolume d] f t) ∧
      (∀ t ∈ Ioi a, W t = matrixDensity (A t)) ∧
      (∀ t ∈ Ioi a, ∀ x : Torus d, (A t x).transpose = A t x) ∧
      (∀ t ∈ Ioi a, ∀ x : Torus d,
        (reynoldsStress (fun i => f t x i) (A t x)).PosDef) ∧
      (∀ t ∈ Ioi a,
        (1 / 2 : ℝ) * (∫ x : Torus d, Matrix.trace (A t x) ∂torusVolume d) = E) ∧
      ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤
        Real.sqrt (energyDeficit E (fun t => (v t : VelocityL2 d))) ∧
      |energyDeficit E (fun t => (w t : VelocityL2 d)) -
        energyDeficit E (fun t => (v t : VelocityL2 d))| ≤
          energyDeficit E (fun t => (v t : VelocityL2 d)) / (256 * (d : ℝ)) ∧
      energyDeficit E (fun t => (v t : VelocityL2 d)) / 2 ≤
        ∫ t in Icc b c, timeWeight t * (E - kineticEnergy (w t : VelocityL2 d)) ∧
      ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤ δ := by
  let η : ℝ := min (Real.sqrt (energyDeficit E (fun t => (v t : VelocityL2 d))))
    (energyDeficit E (fun t => (v t : VelocityL2 d)) /
      (256 * (d : ℝ) * (Real.sqrt (2 * E) + 1)))
  have hη : 0 < η := smoothingTolerance_pos hd hD
  let ε : ℝ := min δ η
  have hε : 0 < ε := lt_min hδ hη
  have hd0 : 0 < d := lt_trans Nat.zero_lt_one hd
  obtain ⟨a, ha, blend, B, hblend, slack, h, hprefix, hsame,
      hslack, htrace, hsmall, hclose⟩ :=
    hV.exists_traceSlack_smoothing_close hd0 hD hε
  let w : ℝ → SolenoidalL2 d := variableScaleVelocitySplice blend a (h : ℝ)
  let W : ℝ → MatrixSignedMeasure d := variableScaleMomentSplice E blend B a h
  have hW : IsSubsolution u₀ E w W :=
    hblend.variableScaleSplice hd0 a ha.le h slack hslack htrace hsmall
      (hblend.hasVariableScaleTailEquation a ha.le h)
  have hclass : hW.weightedVelocity =
      variableScaleWeightedClass blend ha.le (h : ℝ)
        hblend.weakly_continuous hblend.kineticEnergy_le := by
    rfl
  have hnewclose : ‖hW.weightedVelocity - hV.weightedVelocity‖ ≤ ε := by
    rw [hclass]
    exact hclose.le
  have hnewprefix : ∀ t ∈ Icc (0 : ℝ) a, w t = v t ∧ W t = V t := by
    intro t ht
    constructor
    · simpa only [w, variableScaleVelocitySplice, if_pos ht.2] using (hsame t ht).1
    · simpa only [W, variableScaleMomentSplice_eq_original E blend B a h t ht.2]
        using (hsame t ht).2
  obtain ⟨hdist, hdeficit, b, c, hab, hbc, hmass⟩ :=
    hV.exists_deficit_interval_of_weighted_close hd hW hD a ha
      (fun t ht => (hnewprefix t ht).1) hprefix
      (hnewclose.trans (min_le_right δ η))
  let f : ℝ → Torus d → SpatialVector d :=
    smoothingTailExtension a (variableScaleVelocityField blend a h)
  let A : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ :=
    smoothingTailExtension a (variableScaleNormalizedMoment E blend B a h)
  have hf : ContinuousOn (fun p : ℝ × Torus d => f p.1 p.2)
      (Ioi a ×ˢ (univ : Set (Torus d))) :=
    smoothingTailExtension_continuousOn a _
      (variableScaleVelocityField_joint_continuous blend a h
        hblend.weakly_continuous hblend.kineticEnergy_le)
  have hA : ContinuousOn (fun p : ℝ × Torus d => A p.1 p.2)
      (Ioi a ×ˢ (univ : Set (Torus d))) :=
    smoothingTailExtension_continuousOn a _
      (hblend.variableScaleNormalizedMoment_continuous a h)
  refine ⟨a, b, c, w, W, hW, f, A, ha, hab, hbc, hnewprefix, hf, hA,
    ?_, ?_, ?_, ?_, ?_, hdist, hdeficit, hmass,
    hnewclose.trans (min_le_left δ η)⟩
  · intro t ht
    change ((variableScaleVelocitySplice blend a (h : ℝ) t : VelocityL2 d) :
      Torus d → SpatialVector d) =ᵐ[torusVolume d]
        smoothingTailExtension a (variableScaleVelocityField blend a h) t
    rw [smoothingTailExtension_eq a (variableScaleVelocityField blend a h) t ht]
    simpa only [variableScaleVelocitySplice, if_neg (not_le_of_gt ht)] using
      variableScaleVelocity_coeFn_eq_field_ae blend a h hblend.weakly_continuous
        hblend.kineticEnergy_le ⟨t, ht⟩
  · intro t ht
    change variableScaleMomentSplice E blend B a h t =
      matrixDensity (smoothingTailExtension a (variableScaleNormalizedMoment E blend B a h) t)
    rw [smoothingTailExtension_eq a (variableScaleNormalizedMoment E blend B a h) t ht]
    exact variableScaleMomentSplice_eq_density E blend B a h ⟨t, ht⟩
  · intro t ht x
    change (smoothingTailExtension a (variableScaleNormalizedMoment E blend B a h) t x).transpose =
      smoothingTailExtension a (variableScaleNormalizedMoment E blend B a h) t x
    rw [smoothingTailExtension_eq a (variableScaleNormalizedMoment E blend B a h) t ht]
    exact hblend.variableScaleNormalizedMoment_symmetric a h ⟨t, ht⟩ x
  · intro t ht x
    change (reynoldsStress
      (fun i => smoothingTailExtension a (variableScaleVelocityField blend a h) t x i)
      (smoothingTailExtension a (variableScaleNormalizedMoment E blend B a h) t x)).PosDef
    rw [smoothingTailExtension_eq a (variableScaleVelocityField blend a h) t ht,
      smoothingTailExtension_eq a (variableScaleNormalizedMoment E blend B a h) t ht]
    exact hblend.variableScaleNormalizedMoment_posDef hd0 a ha.le h ⟨t, ht⟩ slack
      hslack htrace hsmall x
  · intro t ht
    change (1 / 2 : ℝ) *
      (∫ x : Torus d,
        Matrix.trace (smoothingTailExtension a (variableScaleNormalizedMoment E blend B a h) t x)
        ∂torusVolume d) = E
    rw [smoothingTailExtension_eq a (variableScaleNormalizedMoment E blend B a h) t ht]
    exact hblend.variableScaleNormalizedMoment_half_trace hd0 a h ⟨t, ht⟩

end AdmissibleEuler

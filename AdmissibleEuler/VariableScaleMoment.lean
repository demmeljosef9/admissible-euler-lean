module

public import AdmissibleEuler.ScaledSpatialKernelContinuity
public import AdmissibleEuler.MomentTimeIntegrals
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# The principal moment density in the variable-scale smoothing

For `h > 0` and `t > a`, put `r = h (t-a)`. The principal part of the
source smoothed moment is constructed entry by entry as the actual real
integral

`∫ s ≥ 0, r⁻¹ α((s-t)/r) (1+h((s-t)/r)) ⟨V_s, K_r(x,·)⟩ ds`.

Here `α` is the time factor of the fixed normalized smoothing kernel and
`K_r` is its actual periodized spatial kernel. The input moment remains a
family of arbitrary finite signed measures; only real pairings are
integrated. The positive-time subtype makes the positive radius intrinsic.

Weak measurability against fixed continuous tests and an a.e. uniform
variation bound imply genuine integrability and joint continuity in
`(t,x)`. On a compact parameter neighborhood the time bump gives one finite
source-time interval, while continuity of the bundled spatial tests gives
a common uniform norm bound. The a.e. variation bound then supplies the
scalar dominated-convergence argument. The final results derive that
bound from the existing subsolution positivity and trace ceiling.

This is the principal `(1+hτ)V` part of the source formula for `W̃`. The
velocity correction, the trace correction, and the change-of-variables
identity with the original `τ` integral remain separate steps.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped Topology ContDiff

/-- The source radius, with positivity carried by the parameter types. -/
def variableScaleMomentRadius (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) : Ioi (0 : ℝ) :=
  ⟨(h : ℝ) * ((t : ℝ) - a), mul_pos h.property (sub_pos.mpr t.property)⟩

/-- The radius varies continuously throughout the actual post-activation
time interval. -/
theorem variableScaleMomentRadius_continuous (a : ℝ) (h : Ioi (0 : ℝ)) :
    Continuous (variableScaleMomentRadius a h) := by
  have hr : Continuous (fun t : Ioi a => (h : ℝ) * ((t : ℝ) - a)) :=
    continuous_const.mul (continuous_subtype_val.sub continuous_const)
  unfold variableScaleMomentRadius
  exact hr.subtype_mk _

/-- The exact source-time Jacobian and principal-moment multiplier. -/
def variableScaleMomentTimeWeight (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a)
    (s : ℝ) : ℝ :=
  (variableScaleMomentRadius a h t : ℝ)⁻¹ *
    smoothingTimeBump.normed volume ((s - (t : ℝ)) / variableScaleMomentRadius a h t) *
    (1 + (h : ℝ) * ((s - (t : ℝ)) / variableScaleMomentRadius a h t))

/-- The actual scalar time weight is jointly continuous in the smoothing
time and source time. -/
theorem variableScaleMomentTimeWeight_continuous (a : ℝ) (h : Ioi (0 : ℝ)) :
    Continuous (fun p : Ioi a × ℝ => variableScaleMomentTimeWeight a h p.1 p.2) := by
  have hr : Continuous (fun p : Ioi a × ℝ =>
      (variableScaleMomentRadius a h p.1 : ℝ)) :=
    continuous_subtype_val.comp ((variableScaleMomentRadius_continuous a h).comp continuous_fst)
  have hτ : Continuous (fun p : Ioi a × ℝ =>
      (p.2 - (p.1 : ℝ)) / variableScaleMomentRadius a h p.1) :=
    (continuous_snd.sub (continuous_subtype_val.comp continuous_fst)).div hr
      (fun p => (variableScaleMomentRadius a h p.1).property.ne')
  have hα : ContDiff ℝ ∞ (smoothingTimeBump.normed (volume : Measure ℝ)) :=
    smoothingTimeBump.contDiff_normed
  unfold variableScaleMomentTimeWeight
  exact ((hr.inv₀ (fun p => (variableScaleMomentRadius a h p.1).property.ne')).mul
    (hα.continuous.comp hτ)).mul
      (continuous_const.add (continuous_const.mul hτ))

/-- The actual compact time bump vanishes beyond the forward source-time
window. This estimate is uniform on every bounded set of parameters. -/
theorem variableScaleMomentTimeWeight_eq_zero_of_time_gt (a : ℝ) (h : Ioi (0 : ℝ))
    (t : Ioi a) (s : ℝ)
    (hs : (t : ℝ) + variableScaleMomentRadius a h t < s) :
    variableScaleMomentTimeWeight a h t s = 0 := by
  have hτ : 1 < (s - (t : ℝ)) / variableScaleMomentRadius a h t := by
    apply (lt_div_iff₀ (variableScaleMomentRadius a h t).property).2
    linarith
  have hzero : smoothingTimeBump.normed volume
      ((s - (t : ℝ)) / variableScaleMomentRadius a h t) = 0 := by
    by_contra hne
    have ht := subset_tsupport (smoothingTimeBump.normed (volume : Measure ℝ)) hne
    rw [smoothingTimeBump.tsupport_normed_eq] at ht
    change dist ((s - (t : ℝ)) / variableScaleMomentRadius a h t) (1 / 2 : ℝ) ≤
      (1 / 4 : ℝ) at ht
    rw [Real.dist_eq] at ht
    have hu := (abs_le.mp ht).2
    linarith
  simp only [variableScaleMomentTimeWeight, hzero, mul_zero, zero_mul]

/-- The actual scalar integrand for one signed-measure entry of the
principal smoothed moment. No signed-measure Bochner integral is used. -/
def variableScaleMomentIntegrand {d : ℕ} (a : ℝ) (h : Ioi (0 : ℝ))
    (ν : ℝ → SignedMeasure (Torus d)) (t : Ioi a) (x : Torus d) (s : ℝ) : ℝ :=
  variableScaleMomentTimeWeight a h t s *
    signedMeasurePairing (ν s)
      (translatedSpatialKernelMap d (variableScaleMomentRadius a h t) x)

/-- One actual scalar density of the principal smoothed moment. -/
def variableScaleMomentEntry {d : ℕ} (a : ℝ) (h : Ioi (0 : ℝ))
    (ν : ℝ → SignedMeasure (Torus d)) (t : Ioi a) (x : Torus d) : ℝ :=
  ∫ s in Ici (0 : ℝ), variableScaleMomentIntegrand a h ν t x s

/-- The matrix of actual principal moment densities, before the velocity
and scalar-identity corrections of the source construction. -/
def variableScalePrincipalMoment {d : ℕ} (a : ℝ) (h : Ioi (0 : ℝ))
    (V : ℝ → MatrixSignedMeasure d) (t : Ioi a) (x : Torus d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => variableScaleMomentEntry a h (fun s => V s i j) t x

private def variableScaleMomentTest {d : ℕ} (a : ℝ) (h : Ioi (0 : ℝ))
    (p : Ioi a × Torus d) (s : ℝ) : C(Torus d, ℝ) :=
  variableScaleMomentTimeWeight a h p.1 s •
    translatedSpatialKernelMap d (variableScaleMomentRadius a h p.1) p.2

private theorem variableScaleMomentTest_continuous {d : ℕ} (a : ℝ) (h : Ioi (0 : ℝ)) :
    Continuous (fun q : (Ioi a × Torus d) × ℝ => variableScaleMomentTest a h q.1 q.2) := by
  have hw : Continuous (fun q : (Ioi a × Torus d) × ℝ =>
      variableScaleMomentTimeWeight a h q.1.1 q.2) :=
    (variableScaleMomentTimeWeight_continuous a h).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hk : Continuous (fun q : (Ioi a × Torus d) × ℝ =>
      translatedSpatialKernelMap d (variableScaleMomentRadius a h q.1.1) q.1.2) :=
    (translatedSpatialKernelMap_continuous d).comp
      (((variableScaleMomentRadius_continuous a h).comp
        (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst))
  unfold variableScaleMomentTest
  exact hw.smul hk

private theorem variableScaleMomentIntegrand_eq_pairing {d : ℕ}
    (a : ℝ) (h : Ioi (0 : ℝ)) (ν : ℝ → SignedMeasure (Torus d))
    (t : Ioi a) (x : Torus d) (s : ℝ) :
    variableScaleMomentIntegrand a h ν t x s =
      signedMeasurePairing (ν s) (variableScaleMomentTest a h (t, x) s) := by
  simp only [variableScaleMomentIntegrand, variableScaleMomentTest, map_smul, smul_eq_mul]

/-- Weak measurability against fixed continuous tests already gives the
source-time measurability of the actual moment integrand. -/
theorem variableScaleMomentIntegrand_aemeasurable {d : ℕ}
    (a : ℝ) (h : Ioi (0 : ℝ)) (ν : ℝ → SignedMeasure (Torus d))
    (hν : ∀ f : C(Torus d, ℝ), AEMeasurable (fun s => signedMeasurePairing (ν s) f)
      (volume.restrict (Ici (0 : ℝ)))) (t : Ioi a) (x : Torus d) :
    AEMeasurable (variableScaleMomentIntegrand a h ν t x)
      (volume.restrict (Ici (0 : ℝ))) := by
  have hw : Continuous (variableScaleMomentTimeWeight a h t) :=
    (variableScaleMomentTimeWeight_continuous a h).comp
      (continuous_const.prodMk continuous_id)
  unfold variableScaleMomentIntegrand
  exact hw.measurable.aemeasurable.mul (hν _)

private theorem variableScaleMomentIntegrand_local_domination {d : ℕ}
    (a : ℝ) (h : Ioi (0 : ℝ)) (ν : ℝ → SignedMeasure (Torus d)) (B : ℝ)
    (hB : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), (ν s).variation.real univ ≤ B)
    (p : Ioi a × Torus d) :
    ∃ bound : ℝ → ℝ, Integrable bound (volume.restrict (Ici (0 : ℝ))) ∧
      ∀ᶠ q in 𝓝 p, ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)),
        ‖variableScaleMomentIntegrand a h ν q.1 q.2 s‖ ≤ bound s := by
  letI : LocallyCompactSpace (Ioi a) := isOpen_Ioi.locallyCompactSpace
  obtain ⟨K, hK, hKp⟩ := exists_compact_mem_nhds p
  have hend : Continuous (fun q : Ioi a × Torus d =>
      (q.1 : ℝ) + variableScaleMomentRadius a h q.1) :=
    (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp ((variableScaleMomentRadius_continuous a h).comp continuous_fst))
  obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn hend.continuousOn
  obtain ⟨D, hD⟩ :=
    (hK.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) T))).exists_bound_of_continuousOn
      (variableScaleMomentTest_continuous (d := d) a h).continuousOn
  let C : ℝ := max D 0 * max B 0
  let bound : ℝ → ℝ := (Icc (0 : ℝ) T).indicator (fun _ => C)
  have hconst : IntegrableOn (fun _ : ℝ => C) (Icc (0 : ℝ) T) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hb : Integrable bound (volume.restrict (Ici (0 : ℝ))) :=
    (hconst.integrable_indicator measurableSet_Icc).mono_measure Measure.restrict_le_self
  refine ⟨bound, hb, ?_⟩
  filter_upwards [hKp] with q hq
  filter_upwards [hB, ae_restrict_mem measurableSet_Ici] with s hsB hs0
  by_cases hs : s ∈ Icc (0 : ℝ) T
  · have htest : ‖variableScaleMomentTest a h q s‖ ≤ max D 0 :=
      (hD (q, s) ⟨hq, hs⟩).trans (le_max_left D 0)
    have hvar : (ν s).variation.real univ ≤ max B 0 := hsB.trans (le_max_left B 0)
    rw [variableScaleMomentIntegrand_eq_pairing]
    change ‖signedMeasurePairing (ν s) (variableScaleMomentTest a h q s)‖ ≤
      (Icc (0 : ℝ) T).indicator (fun _ : ℝ => C) s
    rw [indicator_of_mem hs]
    exact (signedMeasurePairing_norm_le _ _).trans
      (mul_le_mul htest hvar measureReal_nonneg (le_max_right D 0))
  · have hTs : T < s := lt_of_not_ge (fun hle => hs ⟨hs0, hle⟩)
    have hqt : (q.1 : ℝ) + variableScaleMomentRadius a h q.1 ≤ T := by
      calc
        _ ≤ |(q.1 : ℝ) + variableScaleMomentRadius a h q.1| := le_abs_self _
        _ = ‖(q.1 : ℝ) + variableScaleMomentRadius a h q.1‖ := (Real.norm_eq_abs _).symm
        _ ≤ T := hT q hq
    have hzero := variableScaleMomentTimeWeight_eq_zero_of_time_gt a h q.1 s
      (lt_of_le_of_lt hqt hTs)
    simp only [variableScaleMomentIntegrand, hzero, zero_mul, norm_zero,
      bound, indicator_of_notMem hs, le_refl]

/-- The actual real source-time integral is genuinely integrable. The
variation ceiling is required only almost everywhere on the source half-line. -/
theorem variableScaleMomentIntegrand_integrable {d : ℕ}
    (a : ℝ) (h : Ioi (0 : ℝ)) (ν : ℝ → SignedMeasure (Torus d))
    (hν : ∀ f : C(Torus d, ℝ), AEMeasurable (fun s => signedMeasurePairing (ν s) f)
      (volume.restrict (Ici (0 : ℝ)))) (B : ℝ)
    (hB : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), (ν s).variation.real univ ≤ B)
    (t : Ioi a) (x : Torus d) :
    IntegrableOn (variableScaleMomentIntegrand a h ν t x) (Ici (0 : ℝ)) := by
  obtain ⟨bound, hb, hdom⟩ := variableScaleMomentIntegrand_local_domination (d := d) a h ν B hB (t, x)
  exact Integrable.mono' hb
    (variableScaleMomentIntegrand_aemeasurable a h ν hν t x).aestronglyMeasurable
    hdom.self_of_nhds

private theorem variableScaleMomentIntegrand_continuous_param {d : ℕ}
    (a : ℝ) (h : Ioi (0 : ℝ)) (ν : ℝ → SignedMeasure (Torus d)) (s : ℝ) :
    Continuous (fun q : Ioi a × Torus d => variableScaleMomentIntegrand a h ν q.1 q.2 s) := by
  simp_rw [variableScaleMomentIntegrand_eq_pairing]
  have ht : Continuous (fun q : Ioi a × Torus d => variableScaleMomentTest a h q s) :=
    (variableScaleMomentTest_continuous (d := d) a h).comp
      (continuous_id.prodMk continuous_const)
  exact (signedMeasurePairing (ν s)).continuous.comp ht

/-- The principal moment entry is jointly continuous in time and space,
despite allowing arbitrary singular input measures and only weak time
measurability. All domination is derived from the actual compact kernel. -/
theorem variableScaleMomentEntry_continuous {d : ℕ}
    (a : ℝ) (h : Ioi (0 : ℝ)) (ν : ℝ → SignedMeasure (Torus d))
    (hν : ∀ f : C(Torus d, ℝ), AEMeasurable (fun s => signedMeasurePairing (ν s) f)
      (volume.restrict (Ici (0 : ℝ)))) (B : ℝ)
    (hB : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), (ν s).variation.real univ ≤ B) :
    Continuous (fun p : Ioi a × Torus d => variableScaleMomentEntry a h ν p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨bound, hb, hdom⟩ := variableScaleMomentIntegrand_local_domination (d := d) a h ν B hB p
  have hm : ∀ᶠ q : Ioi a × Torus d in 𝓝 p,
      AEStronglyMeasurable (fun s => variableScaleMomentIntegrand a h ν q.1 q.2 s)
        (volume.restrict (Ici (0 : ℝ))) :=
    Eventually.of_forall fun q =>
      (variableScaleMomentIntegrand_aemeasurable (d := d) a h ν hν q.1 q.2).aestronglyMeasurable
  have hc : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)),
      ContinuousAt (fun q : Ioi a × Torus d => variableScaleMomentIntegrand a h ν q.1 q.2 s) p :=
    Eventually.of_forall fun s =>
      (variableScaleMomentIntegrand_continuous_param (d := d) a h ν s).continuousAt
  unfold variableScaleMomentEntry
  exact continuousAt_of_dominated hm hdom hb hc

/-- The existing source positivity and trace hypotheses give the uniform
a.e. entry variation bound required by the actual smoothing construction. -/
theorem IsSubsolution.moment_entry_variation_bound {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V) (i j : Fin d) :
    ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), (V s i j).variation.real univ ≤ 2 * E := by
  filter_upwards [hV.positive_defect, hV.trace_bound] with s hs htr
  have hp := isPosSemidefMeasure_of_defect (v s : VelocityL2 d) (V s) hs
  have hv := posSemidefMeasure_entry_variation_real_le_trace hp i j MeasurableSet.univ
  linarith

/-- Every existing subsolution has genuinely integrable principal moment
entries, without an additional measurability or variation assumption. -/
theorem IsSubsolution.variableScaleMomentIntegrand_integrable {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) (x : Torus d) (i j : Fin d) :
    IntegrableOn (variableScaleMomentIntegrand a h (fun s => V s i j) t x)
      (Ici (0 : ℝ)) :=
  AdmissibleEuler.variableScaleMomentIntegrand_integrable (d := d) a h _ (hV.weakly_measurable i j)
    (2 * E) (hV.moment_entry_variation_bound i j) t x

/-- The actual principal smoothed moment of every existing subsolution is
a jointly continuous matrix density on the full post-activation cylinder. -/
theorem IsSubsolution.variableScalePrincipalMoment_continuous {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) :
    Continuous (fun p : Ioi a × Torus d => variableScalePrincipalMoment a h V p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact variableScaleMomentEntry_continuous (d := d) a h _ (hV.weakly_measurable i j)
    (2 * E) (hV.moment_entry_variation_bound i j)

end AdmissibleEuler

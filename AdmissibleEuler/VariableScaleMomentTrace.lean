module

public import AdmissibleEuler.VariableScaleMoment
public import AdmissibleEuler.SpatialMomentRegularization
public import AdmissibleEuler.AffineTimeChange
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Source time formula and trace of the actual smoothed moment

The principal moment already constructed in `VariableScaleMoment` uses
the original signed measures paired with the periodized spatial kernel.
This module proves genuine joint integrability in source time and space,
then applies Fubini and exact signed spatial mass preservation. In
particular, singular parts of the input measures are retained.

For `a ≥ 0`, `h > 0`, and `t > a`, the positive affine substitution
`s = t + h (t-a) τ` identifies that construction with the source integral
over `0 < τ < 1`. The same substitution transfers the actual a.e. trace
ceilings. A post-activation trace slack therefore gives the source bound
`∫ tr A(t) ≤ 2 (E - slack + h E)` for the principal smoothed moment.

Only real signed-measure pairings are integrated. There is no density
assumption, no Bochner integral of signed measures, and no pointwise
time bound substituted for an a.e. source hypothesis.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped BigOperators ContDiff

private theorem moment_time_bump_mem (τ : ℝ)
    (hτ : smoothingTimeBump.normed (volume : Measure ℝ) τ ≠ 0) :
    τ ∈ Ioo (0 : ℝ) 1 := by
  have ht := subset_tsupport (smoothingTimeBump.normed (volume : Measure ℝ)) hτ
  rw [smoothingTimeBump.tsupport_normed_eq] at ht
  change dist τ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) at ht
  rw [Real.dist_eq] at ht
  have hb := abs_le.mp ht
  constructor <;> linarith [hb.1, hb.2]

private theorem moment_time_bump_integral :
    (∫ τ in Ioo (0 : ℝ) 1, smoothingTimeBump.normed volume τ) = 1 := by
  calc
    _ = ∫ τ : ℝ, smoothingTimeBump.normed volume τ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun τ hτ => by
          by_contra hn
          exact hτ (moment_time_bump_mem τ hn))
    _ = 1 := smoothingTimeBump.integral_normed

private theorem moment_time_weight_support (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) :
    Function.support (variableScaleMomentTimeWeight a h t) ⊆
      Icc (t : ℝ) ((t : ℝ) + variableScaleMomentRadius a h t) := by
  intro s hs
  have hα : smoothingTimeBump.normed volume
      ((s - (t : ℝ)) / variableScaleMomentRadius a h t) ≠ 0 := by
    intro hz
    exact hs (by simp only [variableScaleMomentTimeWeight, hz, mul_zero, zero_mul])
  have hτ := moment_time_bump_mem _ hα
  have hr := (variableScaleMomentRadius a h t).property
  have hlo : 0 < s - (t : ℝ) := by
    simpa only [zero_mul] using (lt_div_iff₀ hr).mp hτ.1
  have hhi : s - (t : ℝ) < variableScaleMomentRadius a h t := by
    simpa only [one_mul] using (div_lt_iff₀ hr).mp hτ.2
  constructor <;> linarith

private theorem moment_time_weight_integrable (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) :
    Integrable (variableScaleMomentTimeWeight a h t) := by
  have hc : Continuous (variableScaleMomentTimeWeight a h t) :=
    (variableScaleMomentTimeWeight_continuous a h).comp
      (continuous_const.prodMk continuous_id)
  exact hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (moment_time_weight_support a h t))

private theorem moment_time_weight_eq_zero (a : ℝ) (ha : 0 ≤ a)
    (h : Ioi (0 : ℝ)) (t : Ioi a) (s : ℝ) (hs : s ∉ Ici (0 : ℝ)) :
    variableScaleMomentTimeWeight a h t s = 0 := by
  by_contra hn
  have ht := (moment_time_weight_support a h t hn).1
  exact hs (ha.trans (t.property.le.trans ht))

private theorem integrable_forward_time (f : ℝ → ℝ) (t r : ℝ) (hr : 0 < r)
    (hf : Integrable f) : Integrable (fun τ => f (t + r * τ)) := by
  have ht : Integrable (fun s : ℝ => f (t + s)) :=
    (measurePreserving_add_left (volume : Measure ℝ) t).integrable_comp_of_integrable hf
  simpa only [smul_eq_mul] using
    (integrable_comp_smul_iff (volume : Measure ℝ) (fun s => f (t + s)) hr.ne').mpr ht

private theorem integral_forward_time (f : ℝ → ℝ) (t r : ℝ) (hr : 0 < r) :
    (∫ τ : ℝ, f (t + r * τ)) = r⁻¹ * ∫ s : ℝ, f s := by
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ)
    (fun s => f (t + s)) r (hR := hr.le)
  simpa only [smul_eq_mul, Module.finrank_self, pow_one, integral_add_left_eq_self] using hs

private theorem moment_time_change (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ))
    (t : Ioi a) (q : ℝ → ℝ)
    (hq : IntegrableOn (fun s => variableScaleMomentTimeWeight a h t s * q s)
      (Ici (0 : ℝ))) :
    Integrable (fun τ : ℝ => smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
      q ((t : ℝ) + variableScaleMomentRadius a h t * τ)) ∧
    (∫ s in Ici (0 : ℝ), variableScaleMomentTimeWeight a h t s * q s) =
      ∫ τ in Ioo (0 : ℝ) 1, smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
        q ((t : ℝ) + variableScaleMomentRadius a h t * τ) := by
  let r : ℝ := variableScaleMomentRadius a h t
  let F : ℝ → ℝ := fun s => variableScaleMomentTimeWeight a h t s * q s
  let G : ℝ → ℝ := fun τ => smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
    q ((t : ℝ) + r * τ)
  have hr : 0 < r := (variableScaleMomentRadius a h t).property
  have hzero (s : ℝ) (hs : s ∉ Ici (0 : ℝ)) : F s = 0 := by
    simp only [F, moment_time_weight_eq_zero a ha h t s hs, zero_mul]
  have hF : Integrable F := by
    apply (hq.integrable_indicator measurableSet_Ici).congr
    exact Eventually.of_forall fun s => by
      by_cases hs : s ∈ Ici (0 : ℝ)
      · simp only [indicator_of_mem hs, F]
      · simp only [indicator_of_notMem hs, hzero s hs]
  have hpoint (τ : ℝ) : G τ = r * F ((t : ℝ) + r * τ) := by
    have hτ : (((t : ℝ) + r * τ) - (t : ℝ)) / r = τ := by
      field_simp [hr.ne']
      <;> ring
    change smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
      q ((t : ℝ) + r * τ) =
      r * (r⁻¹ * smoothingTimeBump.normed volume
        ((((t : ℝ) + r * τ) - (t : ℝ)) / r) *
          (1 + (h : ℝ) * ((((t : ℝ) + r * τ) - (t : ℝ)) / r)) *
            q ((t : ℝ) + r * τ))
    rw [hτ]
    field_simp [hr.ne']
    <;> ring
  have hG : Integrable G := by
    apply ((integrable_forward_time F (t : ℝ) r hr hF).const_mul r).congr
    exact Eventually.of_forall fun τ => (hpoint τ).symm
  refine ⟨hG, ?_⟩
  change (∫ s in Ici (0 : ℝ), F s) = ∫ τ in Ioo (0 : ℝ) 1, G τ
  calc
    _ = ∫ s : ℝ, F s := setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    _ = r * ∫ τ : ℝ, F ((t : ℝ) + r * τ) := by
      rw [integral_forward_time F (t : ℝ) r hr, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    _ = ∫ τ : ℝ, G τ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun τ => (hpoint τ).symm)
    _ = ∫ τ in Ioo (0 : ℝ) 1, G τ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro τ hτ
      have hα : smoothingTimeBump.normed volume τ = 0 := by
        by_contra hn
        exact hτ (moment_time_bump_mem τ hn)
      simp only [G, hα, zero_mul]

/-- Positive affine time substitution gives the literal source formula,
with genuine integrability of its actual signed-measure pairings. -/
theorem variableScaleMomentEntry_source_time_integral {d : ℕ}
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (ν : ℝ → SignedMeasure (Torus d))
    (hν : ∀ f : C(Torus d, ℝ), AEMeasurable (fun s => signedMeasurePairing (ν s) f)
      (volume.restrict (Ici (0 : ℝ)))) (B : ℝ)
    (hB : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), (ν s).variation.real univ ≤ B)
    (t : Ioi a) (x : Torus d) :
    Integrable (fun τ : ℝ => smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
      signedMeasurePairing (ν ((t : ℝ) + variableScaleMomentRadius a h t * τ))
        (translatedSpatialKernelMap d (variableScaleMomentRadius a h t) x)) ∧
    variableScaleMomentEntry a h ν t x =
      ∫ τ in Ioo (0 : ℝ) 1, smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
        signedMeasurePairing (ν ((t : ℝ) + variableScaleMomentRadius a h t * τ))
          (translatedSpatialKernelMap d (variableScaleMomentRadius a h t) x) :=
  moment_time_change a ha h t
    (fun s => signedMeasurePairing (ν s)
      (translatedSpatialKernelMap d (variableScaleMomentRadius a h t) x))
    (variableScaleMomentIntegrand_integrable a h ν hν B hB t x)

/-- The source-time/space integrand is genuinely integrable on the actual
product measure. This justifies interchanging the two integrals. -/
theorem variableScaleMomentIntegrand_prod_integrable {d : ℕ}
    (a : ℝ) (h : Ioi (0 : ℝ)) (ν : ℝ → SignedMeasure (Torus d))
    (hν : ∀ f : C(Torus d, ℝ), AEMeasurable (fun s => signedMeasurePairing (ν s) f)
      (volume.restrict (Ici (0 : ℝ)))) (B : ℝ)
    (hB : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), (ν s).variation.real univ ≤ B)
    (t : Ioi a) :
    Integrable (fun p : ℝ × Torus d => variableScaleMomentIntegrand a h ν t p.2 p.1)
      ((volume.restrict (Ici (0 : ℝ))).prod (torusVolume d)) := by
  have hk : Continuous (translatedSpatialKernelMap d (variableScaleMomentRadius a h t)) :=
    (translatedSpatialKernelMap_continuous d).comp (continuous_const.prodMk continuous_id)
  obtain ⟨D, hD⟩ := (isCompact_univ : IsCompact (univ : Set (Torus d))).exists_bound_of_continuousOn
    hk.continuousOn
  have hp : AEMeasurable (fun p : ℝ × Torus d =>
      signedMeasurePairing (ν p.1)
        (translatedSpatialKernelMap d (variableScaleMomentRadius a h t) p.2))
      ((volume.restrict (Ici (0 : ℝ))).prod (torusVolume d)) := by
    apply aemeasurable_clm_apply_of_stronglyMeasurable
      (fun p : ℝ × Torus d => signedMeasurePairing (ν p.1))
    · intro f
      exact (hν f).aestronglyMeasurable.comp_fst.aemeasurable
    · exact (hk.comp continuous_snd).stronglyMeasurable
  have hw : Continuous (fun p : ℝ × Torus d => variableScaleMomentTimeWeight a h t p.1) :=
    (variableScaleMomentTimeWeight_continuous a h).comp
      (continuous_const.prodMk continuous_fst)
  have hm : AEStronglyMeasurable
      (fun p : ℝ × Torus d => variableScaleMomentIntegrand a h ν t p.2 p.1)
      ((volume.restrict (Ici (0 : ℝ))).prod (torusVolume d)) := by
    unfold variableScaleMomentIntegrand
    exact (hw.measurable.aemeasurable.mul hp).aestronglyMeasurable
  have hb : Integrable (fun s : ℝ => ‖variableScaleMomentTimeWeight a h t s‖ * max D 0 * max B 0)
      (volume.restrict (Ici (0 : ℝ))) :=
    (((moment_time_weight_integrable a h t).norm.mul_const (max D 0)).mul_const
      (max B 0)).integrableOn
  have hBprod : ∀ᵐ p : ℝ × Torus d
      ∂((volume.restrict (Ici (0 : ℝ))).prod (torusVolume d)),
      (ν p.1).variation.real univ ≤ B :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ici (0 : ℝ)))
      (ν := torusVolume d)).ae hB
  apply (hb.comp_fst (torusVolume d)).mono' hm
  filter_upwards [hBprod] with p hpB
  have hkernel : ‖translatedSpatialKernelMap d (variableScaleMomentRadius a h t) p.2‖ ≤ max D 0 :=
    (hD p.2 (mem_univ _)).trans (le_max_left D 0)
  have hvar : (ν p.1).variation.real univ ≤ max B 0 := hpB.trans (le_max_left B 0)
  rw [variableScaleMomentIntegrand, norm_mul]
  calc
    _ ≤ ‖variableScaleMomentTimeWeight a h t p.1‖ *
        (‖translatedSpatialKernelMap d (variableScaleMomentRadius a h t) p.2‖ *
          (ν p.1).variation.real univ) :=
      mul_le_mul_of_nonneg_left (signedMeasurePairing_norm_le _ _) (norm_nonneg _)
    _ ≤ ‖variableScaleMomentTimeWeight a h t p.1‖ * (max D 0 * max B 0) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hkernel hvar measureReal_nonneg (le_max_right D 0)) (norm_nonneg _)
    _ = _ := by ring

/-- The principal scalar density is spatially integrable for every
post-activation time, with its source-time integral already justified. -/
theorem variableScaleMomentEntry_integrable {d : ℕ}
    (a : ℝ) (h : Ioi (0 : ℝ)) (ν : ℝ → SignedMeasure (Torus d))
    (hν : ∀ f : C(Torus d, ℝ), AEMeasurable (fun s => signedMeasurePairing (ν s) f)
      (volume.restrict (Ici (0 : ℝ)))) (B : ℝ)
    (hB : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), (ν s).variation.real univ ≤ B)
    (t : Ioi a) :
    Integrable (variableScaleMomentEntry a h ν t) (torusVolume d) :=
  (variableScaleMomentIntegrand_prod_integrable a h ν hν B hB t).integral_prod_right

/-- Exact signed spatial mass passes through the source-time integral.
The time integrand of that mass formula is genuinely integrable as well. -/
theorem variableScaleMomentEntry_mass_integral {d : ℕ}
    (a : ℝ) (h : Ioi (0 : ℝ)) (ν : ℝ → SignedMeasure (Torus d))
    (hν : ∀ f : C(Torus d, ℝ), AEMeasurable (fun s => signedMeasurePairing (ν s) f)
      (volume.restrict (Ici (0 : ℝ)))) (B : ℝ)
    (hB : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), (ν s).variation.real univ ≤ B)
    (t : Ioi a) :
    IntegrableOn (fun s => variableScaleMomentTimeWeight a h t s * ν s univ) (Ici (0 : ℝ)) ∧
    (∫ x : Torus d, variableScaleMomentEntry a h ν t x ∂torusVolume d) =
      ∫ s in Ici (0 : ℝ), variableScaleMomentTimeWeight a h t s * ν s univ := by
  have hprod := variableScaleMomentIntegrand_prod_integrable a h ν hν B hB t
  have hmass (s : ℝ) :
      (∫ x : Torus d, variableScaleMomentIntegrand a h ν t x s ∂torusVolume d) =
        variableScaleMomentTimeWeight a h t s * ν s univ := by
    simp only [variableScaleMomentIntegrand, integral_const_mul,
      SpatialMomentRegularization.signedKernelPairing_integral]
  refine ⟨hprod.integral_prod_left.congr (Eventually.of_forall hmass), ?_⟩
  change (∫ x : Torus d, (∫ s in Ici (0 : ℝ), variableScaleMomentIntegrand a h ν t x s)
    ∂torusVolume d) = _
  rw [← integral_integral_swap hprod]
  exact integral_congr_ae (Eventually.of_forall hmass)

/-- The existing subsolution hypotheses alone give the literal source
time formula for each entry of its principal smoothed moment. -/
theorem IsSubsolution.variableScaleMomentEntry_source_time_integral {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (x : Torus d) (i j : Fin d) :
    Integrable (fun τ : ℝ => smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
      signedMeasurePairing (V ((t : ℝ) + variableScaleMomentRadius a h t * τ) i j)
        (translatedSpatialKernelMap d (variableScaleMomentRadius a h t) x)) ∧
    variableScalePrincipalMoment a h V t x i j =
      ∫ τ in Ioo (0 : ℝ) 1, smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
        signedMeasurePairing (V ((t : ℝ) + variableScaleMomentRadius a h t * τ) i j)
          (translatedSpatialKernelMap d (variableScaleMomentRadius a h t) x) :=
  AdmissibleEuler.variableScaleMomentEntry_source_time_integral (d := d) a ha h _
    (hV.weakly_measurable i j)
    (2 * E) (hV.moment_entry_variation_bound i j) t x

/-- The literal matrix trace of the actual principal moment is spatially
integrable at every positive post-activation radius. -/
theorem IsSubsolution.variableScalePrincipalMoment_trace_integrable {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) :
    Integrable (fun x => Matrix.trace (variableScalePrincipalMoment a h V t x))
      (torusVolume d) := by
  change Integrable (fun x => ∑ i : Fin d, variableScaleMomentEntry a h (fun s => V s i i) t x)
    (torusVolume d)
  exact integrable_finsetSum Finset.univ (fun i _ =>
    variableScaleMomentEntry_integrable a h _ (hV.weakly_measurable i i)
      (2 * E) (hV.moment_entry_variation_bound i i) t)

/-- Genuine Fubini and signed spatial normalization give the exact
source-time trace mass of the actual principal moment. -/
theorem IsSubsolution.variableScalePrincipalMoment_trace_integral {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) :
    IntegrableOn (fun s => variableScaleMomentTimeWeight a h t s *
      (∑ i : Fin d, V s i i univ)) (Ici (0 : ℝ)) ∧
    (∫ x : Torus d, Matrix.trace (variableScalePrincipalMoment a h V t x) ∂torusVolume d) =
      ∫ s in Ici (0 : ℝ), variableScaleMomentTimeWeight a h t s *
        (∑ i : Fin d, V s i i univ) := by
  have hmass (i : Fin d) := variableScaleMomentEntry_mass_integral a h (fun s => V s i i)
    (hV.weakly_measurable i i) (2 * E) (hV.moment_entry_variation_bound i i) t
  have hentries (i : Fin d) := variableScaleMomentEntry_integrable a h (fun s => V s i i)
    (hV.weakly_measurable i i) (2 * E) (hV.moment_entry_variation_bound i i) t
  constructor
  · change Integrable (fun s => variableScaleMomentTimeWeight a h t s *
      (∑ i : Fin d, V s i i univ)) (volume.restrict (Ici (0 : ℝ)))
    apply (integrable_finsetSum Finset.univ (fun i _ => (hmass i).1)).congr
    filter_upwards with s
    exact (Finset.mul_sum Finset.univ _ _).symm
  · change (∫ x : Torus d, ∑ i : Fin d,
        variableScaleMomentEntry a h (fun s => V s i i) t x ∂torusVolume d) = _
    rw [integral_finsetSum Finset.univ (fun i _ => hentries i)]
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun i _ => (hmass i).1)]
    exact Finset.sum_congr rfl (fun i _ => (hmass i).2)

/-- The trace formula is exactly the original `τ` average, with the same
input matrix measure and the multiplier `1+hτ`. Its integrability is a
consequence of the source hypotheses, not a premise of this identity. -/
theorem IsSubsolution.variableScalePrincipalMoment_trace_source_integral {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) :
    Integrable (fun τ : ℝ => smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
      (∑ i : Fin d, V ((t : ℝ) + variableScaleMomentRadius a h t * τ) i i univ)) ∧
    (∫ x : Torus d, Matrix.trace (variableScalePrincipalMoment a h V t x) ∂torusVolume d) =
      ∫ τ in Ioo (0 : ℝ) 1, smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
        (∑ i : Fin d, V ((t : ℝ) + variableScaleMomentRadius a h t * τ) i i univ) := by
  have hmass := hV.variableScalePrincipalMoment_trace_integral a h t
  have hchange := moment_time_change a ha h t (fun s => ∑ i : Fin d, V s i i univ) hmass.1
  exact ⟨hchange.1, hmass.2.trans hchange.2⟩

private theorem ae_moment_source_time (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a)
    (p : ℝ → Prop) (hp : ∀ᵐ s ∂volume.restrict (Ioi a), p s) :
    ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) 1),
      p ((t : ℝ) + variableScaleMomentRadius a h t * τ) := by
  let r : ℝ := variableScaleMomentRadius a h t
  have hr : 0 < r := (variableScaleMomentRadius a h t).property
  have hscale : Measure.QuasiMeasurePreserving (fun τ : ℝ => r * τ) volume volume := by
    refine ⟨measurable_const.mul measurable_id, ?_⟩
    have hmap : Measure.map (fun τ : ℝ => r * τ) volume =
        ENNReal.ofReal r⁻¹ • (volume : Measure ℝ) := by
      have heq : (fun τ : ℝ => r * τ) = affineTimeChange 0 r := by
        funext τ
        simp only [affineTimeChange, sub_zero, zero_add]
      rw [heq]
      exact map_affineTimeChange_volume 0 hr
    rw [hmap]
    exact Measure.smul_absolutelyContinuous
  have hforward : Measure.QuasiMeasurePreserving (fun τ : ℝ => (t : ℝ) + r * τ)
      volume volume :=
    (measurePreserving_add_left (volume : Measure ℝ) (t : ℝ)).quasiMeasurePreserving.comp hscale
  have hpfull : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioi a → p s :=
    (ae_restrict_iff' measurableSet_Ioi).mp hp
  have hpull := hforward.ae hpfull
  filter_upwards [ae_restrict_of_ae hpull, ae_restrict_mem measurableSet_Ioo] with τ hτ hmem
  apply hτ
  change a < (t : ℝ) + r * τ
  have hpos : 0 < r * τ := mul_pos hr hmem.1
  have ht : a < (t : ℝ) := t.property
  exact ht.trans (lt_add_of_pos_right (t : ℝ) hpos)

/-- The original a.e. tail trace slack and the original global ceiling
give exactly the source upper bound for the principal smoothed trace.
No pointwise ceiling, density, or extra sign hypothesis on the slack is
required. The eventual source application has strictly positive slack. -/
theorem IsSubsolution.variableScalePrincipalMoment_trace_le {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (slack : ℝ)
    (hslack : ∀ᵐ s ∂volume.restrict (Ioi a),
      (1 / 2 : ℝ) * (∑ i : Fin d, V s i i univ) ≤ E - slack) :
    (∫ x : Torus d, Matrix.trace (variableScalePrincipalMoment a h V t x) ∂torusVolume d) ≤
      2 * (E - slack + (h : ℝ) * E) := by
  have hE : 0 ≤ E := (kineticEnergy_nonneg (u₀ : VelocityL2 d)).trans hV.initial_energy_le
  have htail : ∀ᵐ s ∂volume.restrict (Ioi a),
      (1 / 2 : ℝ) * (∑ i : Fin d, V s i i univ) ≤ E :=
    ae_restrict_of_ae_restrict_of_subset (fun s hs => ha.trans hs.le) hV.trace_bound
  have hboth : ∀ᵐ s ∂volume.restrict (Ioi a),
      (∑ i : Fin d, V s i i univ) ≤ 2 * (E - slack) ∧
        (∑ i : Fin d, V s i i univ) ≤ 2 * E := by
    filter_upwards [hslack, htail] with s hs ht
    constructor <;> linarith
  have hpull := ae_moment_source_time a h t _ hboth
  have hmass := hV.variableScalePrincipalMoment_trace_source_integral a ha h t
  rw [hmass.2]
  calc
    _ ≤ ∫ τ in Ioo (0 : ℝ) 1, smoothingTimeBump.normed volume τ *
        (2 * (E - slack + (h : ℝ) * E)) := by
      apply integral_mono_ae hmass.1.integrableOn
        ((smoothingTimeBump.integrable_normed.mul_const _).integrableOn)
      filter_upwards [hpull, ae_restrict_mem measurableSet_Ioo] with τ hτ hmem
      have hscale : (h : ℝ) * τ ≤ (h : ℝ) := by
        calc
          (h : ℝ) * τ ≤ (h : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hmem.2.le h.property.le
          _ = (h : ℝ) := mul_one _
      have hnonneg : 0 ≤ (h : ℝ) * τ := mul_nonneg h.property.le hmem.1.le
      have hextra : (h : ℝ) * τ *
          (∑ i : Fin d, V ((t : ℝ) + variableScaleMomentRadius a h t * τ) i i univ) ≤
            (h : ℝ) * (2 * E) :=
        (mul_le_mul_of_nonneg_left hτ.2 hnonneg).trans
          (mul_le_mul_of_nonneg_right hscale (by linarith : 0 ≤ 2 * E))
      have hbound : (1 + (h : ℝ) * τ) *
          (∑ i : Fin d, V ((t : ℝ) + variableScaleMomentRadius a h t * τ) i i univ) ≤
            2 * (E - slack + (h : ℝ) * E) := by
        nlinarith [hτ.1]
      calc
        _ = smoothingTimeBump.normed volume τ * ((1 + (h : ℝ) * τ) *
            (∑ i : Fin d, V ((t : ℝ) + variableScaleMomentRadius a h t * τ) i i univ)) :=
          mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hbound (smoothingTimeBump.nonneg_normed τ)
    _ = _ := by rw [integral_mul_const, moment_time_bump_integral, one_mul]

end AdmissibleEuler

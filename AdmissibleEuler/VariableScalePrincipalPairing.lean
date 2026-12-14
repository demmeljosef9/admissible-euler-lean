module

public import AdmissibleEuler.VariableScaleMomentTrace
public import AdmissibleEuler.SpatialMomentRegularization
public import AdmissibleEuler.SmoothLinearWeakEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual principal-moment pairing through the time average

For a fixed continuous matrix test, the density of the actual principal
moment pairs by the original normalized time average of the spatially
regularized signed moments. The same source moment path and the exact
multiplier `1+hτ` are retained, including any singular spatial part.

The existing source-time/torus product integrability is first multiplied
by each bounded continuous test entry. Genuine Fubini then moves the
source-time integral through the spatial density pairing. The positive
affine source-time substitution supplies the exact Haar Jacobian and
genuine integrability of the final all-real-time parameter integrand.
The compact time bump makes this all-real-line formula the source `(0,1)`
formula as well; the all-real-line form is used by kernel-product Fubini.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set SpatialMomentRegularization SmoothLinearWeakEquation
open scoped BigOperators

variable {d : ℕ}

private theorem pairing_time_bump_mem (τ : ℝ)
    (hτ : smoothingTimeBump.normed (volume : Measure ℝ) τ ≠ 0) :
    τ ∈ Ioo (0 : ℝ) 1 := by
  have ht := subset_tsupport (smoothingTimeBump.normed (volume : Measure ℝ)) hτ
  rw [smoothingTimeBump.tsupport_normed_eq] at ht
  change dist τ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) at ht
  rw [Real.dist_eq] at ht
  have hb := abs_le.mp ht
  constructor <;> linarith [hb.1, hb.2]

private theorem pairing_time_weight_eq_zero (a : ℝ) (ha : 0 ≤ a)
    (h : Ioi (0 : ℝ)) (t : Ioi a) (s : ℝ) (hs : s ∉ Ici (0 : ℝ)) :
    variableScaleMomentTimeWeight a h t s = 0 := by
  by_contra hn
  have hα : smoothingTimeBump.normed volume
      ((s - (t : ℝ)) / variableScaleMomentRadius a h t) ≠ 0 := by
    intro hz
    apply hn
    simp only [variableScaleMomentTimeWeight, hz, mul_zero, zero_mul]
  have hτ := (pairing_time_bump_mem _ hα).1
  have hlo : 0 < s - (t : ℝ) := by
    simpa only [zero_mul] using
      (lt_div_iff₀ (variableScaleMomentRadius a h t).property).mp hτ
  have ht : a < (t : ℝ) := t.property
  apply hs
  change 0 ≤ s
  linarith only [ha, ht, hlo]

private theorem pairing_integrable_forward_time (f : ℝ → ℝ) (t r : ℝ) (hr : 0 < r)
    (hf : Integrable f) : Integrable (fun τ => f (t + r * τ)) := by
  have ht : Integrable (fun s : ℝ => f (t + s)) :=
    (measurePreserving_add_left (volume : Measure ℝ) t).integrable_comp_of_integrable hf
  simpa only [smul_eq_mul] using
    (integrable_comp_smul_iff (volume : Measure ℝ) (fun s => f (t + s)) hr.ne').mpr ht

private theorem pairing_integral_forward_time (f : ℝ → ℝ) (t r : ℝ) (hr : 0 < r) :
    (∫ τ : ℝ, f (t + r * τ)) = r⁻¹ * ∫ s : ℝ, f s := by
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ)
    (fun s => f (t + s)) r (hR := hr.le)
  simpa only [smul_eq_mul, Module.finrank_self, pow_one, integral_add_left_eq_self] using hs

private theorem pairing_time_change (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ))
    (t : Ioi a) (q : ℝ → ℝ)
    (hq : IntegrableOn (fun s => variableScaleMomentTimeWeight a h t s * q s)
      (Ici (0 : ℝ))) :
    Integrable (fun τ : ℝ => smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
      q ((t : ℝ) + variableScaleMomentRadius a h t * τ)) ∧
    (∫ s in Ici (0 : ℝ), variableScaleMomentTimeWeight a h t s * q s) =
      ∫ τ : ℝ, smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
        q ((t : ℝ) + variableScaleMomentRadius a h t * τ) := by
  let r : ℝ := variableScaleMomentRadius a h t
  let P : ℝ → ℝ := fun s => variableScaleMomentTimeWeight a h t s * q s
  let Q : ℝ → ℝ := fun τ => smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
    q ((t : ℝ) + r * τ)
  have hr : 0 < r := (variableScaleMomentRadius a h t).property
  have hzero (s : ℝ) (hs : s ∉ Ici (0 : ℝ)) : P s = 0 := by
    simp only [P, pairing_time_weight_eq_zero a ha h t s hs, zero_mul]
  have hP : Integrable P := by
    apply (hq.integrable_indicator measurableSet_Ici).congr
    exact Eventually.of_forall fun s => by
      by_cases hs : s ∈ Ici (0 : ℝ)
      · simp only [indicator_of_mem hs, P]
      · simp only [indicator_of_notMem hs, hzero s hs]
  have hpoint (τ : ℝ) : Q τ = r * P ((t : ℝ) + r * τ) := by
    have hτ : (((t : ℝ) + r * τ) - (t : ℝ)) / r = τ := by
      field_simp [hr.ne'] <;> ring
    change smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
      q ((t : ℝ) + r * τ) =
      r * (r⁻¹ * smoothingTimeBump.normed volume
        ((((t : ℝ) + r * τ) - (t : ℝ)) / r) *
          (1 + (h : ℝ) * ((((t : ℝ) + r * τ) - (t : ℝ)) / r)) *
            q ((t : ℝ) + r * τ))
    rw [hτ]
    field_simp [hr.ne'] <;> ring
  have hQ : Integrable Q := by
    apply ((pairing_integrable_forward_time P (t : ℝ) r hr hP).const_mul r).congr
    exact Eventually.of_forall fun τ => (hpoint τ).symm
  refine ⟨hQ, ?_⟩
  change (∫ s in Ici (0 : ℝ), P s) = ∫ τ : ℝ, Q τ
  calc
    _ = ∫ s : ℝ, P s := setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    _ = r * ∫ τ : ℝ, P ((t : ℝ) + r * τ) := by
      rw [pairing_integral_forward_time P (t : ℝ) r hr,
        ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    _ = _ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun τ => (hpoint τ).symm)

private theorem principal_entry_pairing_time_integral
    (a : ℝ) (h : Ioi (0 : ℝ)) (ν : ℝ → SignedMeasure (Torus d))
    (hν : ∀ f : C(Torus d, ℝ), AEMeasurable (fun s => signedMeasurePairing (ν s) f)
      (volume.restrict (Ici (0 : ℝ)))) (B : ℝ)
    (hB : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), (ν s).variation.real univ ≤ B)
    (t : Ioi a) (f : C(Torus d, ℝ)) :
    Integrable (fun s => variableScaleMomentTimeWeight a h t s *
      ∫ x : Torus d, f x * signedMeasurePairing (ν s)
        (translatedSpatialKernelMap d (variableScaleMomentRadius a h t) x) ∂torusVolume d)
      (volume.restrict (Ici (0 : ℝ))) ∧
    (∫ x : Torus d, f x * variableScaleMomentEntry a h ν t x ∂torusVolume d) =
      ∫ s in Ici (0 : ℝ), variableScaleMomentTimeWeight a h t s *
        ∫ x : Torus d, f x * signedMeasurePairing (ν s)
          (translatedSpatialKernelMap d (variableScaleMomentRadius a h t) x) ∂torusVolume d := by
  have hbase := variableScaleMomentIntegrand_prod_integrable a h ν hν B hB t
  have hm : AEStronglyMeasurable (fun p : ℝ × Torus d =>
      f p.2 * variableScaleMomentIntegrand a h ν t p.2 p.1)
      ((volume.restrict (Ici (0 : ℝ))).prod (torusVolume d)) :=
    (f.continuous.comp continuous_snd).aestronglyMeasurable.mul hbase.aestronglyMeasurable
  have hprod : Integrable (fun p : ℝ × Torus d =>
      f p.2 * variableScaleMomentIntegrand a h ν t p.2 p.1)
      ((volume.restrict (Ici (0 : ℝ))).prod (torusVolume d)) := by
    apply (hbase.norm.const_mul ‖f‖).mono' hm
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm p.2) (norm_nonneg _)
  have hpoint (s : ℝ) :
      (∫ x : Torus d, f x * variableScaleMomentIntegrand a h ν t x s ∂torusVolume d) =
        variableScaleMomentTimeWeight a h t s *
          ∫ x : Torus d, f x * signedMeasurePairing (ν s)
            (translatedSpatialKernelMap d (variableScaleMomentRadius a h t) x) ∂torusVolume d := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only [variableScaleMomentIntegrand]
    ring
  refine ⟨hprod.integral_prod_left.congr (Eventually.of_forall hpoint), ?_⟩
  calc
    _ = ∫ x : Torus d, (∫ s in Ici (0 : ℝ),
        f x * variableScaleMomentIntegrand a h ν t x s) ∂torusVolume d := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      exact (integral_const_mul _ _).symm
    _ = ∫ s in Ici (0 : ℝ), ∫ x : Torus d,
        f x * variableScaleMomentIntegrand a h ν t x s ∂torusVolume d :=
      (integral_integral_swap hprod).symm
    _ = _ := integral_congr_ae (Eventually.of_forall hpoint)

private theorem principal_matrix_pairing_source_integral
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) (F : MatrixTestField d) :
    Integrable (fun s => variableScaleMomentTimeWeight a h t s *
      matrixMeasurePairing (matrixDensity (smoothedMatrix (V s) (variableScaleMomentRadius a h t))) F)
      (volume.restrict (Ici (0 : ℝ))) ∧
    matrixMeasurePairing (matrixDensity (variableScalePrincipalMoment a h V t)) F =
      ∫ s in Ici (0 : ℝ), variableScaleMomentTimeWeight a h t s *
        matrixMeasurePairing (matrixDensity (smoothedMatrix (V s) (variableScaleMomentRadius a h t))) F := by
  let r := variableScaleMomentRadius a h t
  let Q : ℝ → Fin d → Fin d → ℝ := fun s i j =>
    ∫ x : Torus d, F i j x * signedMeasurePairing (V s i j)
      (translatedSpatialKernelMap d r x) ∂torusVolume d
  have he (i j : Fin d) := principal_entry_pairing_time_integral a h (fun s => V s i j)
    (hV.weakly_measurable i j) (2 * E) (hV.moment_entry_variation_bound i j) t (F i j)
  have hq (s : ℝ) : matrixMeasurePairing (matrixDensity (smoothedMatrix (V s) r)) F =
      ∑ i : Fin d, ∑ j : Fin d, Q s i j := by
    unfold matrixMeasurePairing
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact signedMeasurePairing_withDensity (signedKernelPairing_integrable (V s i j) r) (F i j)
  have hwq (s : ℝ) : variableScaleMomentTimeWeight a h t s *
      matrixMeasurePairing (matrixDensity (smoothedMatrix (V s) r)) F =
        ∑ i : Fin d, ∑ j : Fin d, variableScaleMomentTimeWeight a h t s * Q s i j := by
    rw [hq]
    simp only [Finset.mul_sum]
  have hsum : Integrable (fun s => ∑ i : Fin d, ∑ j : Fin d,
      variableScaleMomentTimeWeight a h t s * Q s i j) (volume.restrict (Ici (0 : ℝ))) :=
    integrable_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => (he i j).1))
  refine ⟨hsum.congr (Eventually.of_forall fun s => (hwq s).symm), ?_⟩
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d, ∫ x : Torus d,
        F i j x * variableScaleMomentEntry a h (fun s => V s i j) t x ∂torusVolume d := by
      unfold matrixMeasurePairing
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact signedMeasurePairing_withDensity
        (variableScaleMomentEntry_integrable a h (fun s => V s i j)
          (hV.weakly_measurable i j) (2 * E) (hV.moment_entry_variation_bound i j) t) (F i j)
    _ = ∑ i : Fin d, ∑ j : Fin d,
        ∫ s in Ici (0 : ℝ), variableScaleMomentTimeWeight a h t s * Q s i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact (he i j).2
    _ = ∫ s in Ici (0 : ℝ), ∑ i : Fin d, ∑ j : Fin d,
        variableScaleMomentTimeWeight a h t s * Q s i j := by
      symm
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => (he i j).1))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => (he i j).1)
    _ = _ := integral_congr_ae (Eventually.of_forall fun s => (hwq s).symm)

/-- A fixed actual continuous matrix test pairs with the principal density
by exactly the source time average of the actual spatially regularized
signed moments. The literal all-real-line scalar integrand is genuinely
integrable; no density or pointwise representative of the source moment is
assumed. This is the principal term used by the averaged moving equation. -/
theorem IsSubsolution.variableScalePrincipalMoment_pairing_time_integral
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (F : MatrixTestField d) :
    Integrable (fun τ : ℝ => smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
      matrixMeasurePairing (matrixDensity
        (smoothedMatrix (V ((t : ℝ) + variableScaleMomentRadius a h t * τ))
          (variableScaleMomentRadius a h t))) F) (volume : Measure ℝ) ∧
    matrixMeasurePairing (matrixDensity (variableScalePrincipalMoment a h V t)) F =
      ∫ τ : ℝ, smoothingTimeBump.normed volume τ * (1 + (h : ℝ) * τ) *
        matrixMeasurePairing (matrixDensity
          (smoothedMatrix (V ((t : ℝ) + variableScaleMomentRadius a h t * τ))
            (variableScaleMomentRadius a h t))) F := by
  have hs := principal_matrix_pairing_source_integral hV a h t F
  have hc := pairing_time_change a ha h t
    (fun s => matrixMeasurePairing
      (matrixDensity (smoothedMatrix (V s) (variableScaleMomentRadius a h t))) F) hs.1
  exact ⟨hc.1, hs.2.trans hc.2⟩

end AdmissibleEuler

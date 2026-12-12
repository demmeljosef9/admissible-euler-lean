module

public import AdmissibleEuler.LocalWeakStability
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith

/-!
# The scalar primitive determined by the half-line weak equation

The actual scalar weak identity is tested against smooth functions which
vanish after a finite positive time. Their value at time zero is allowed
to be nonzero. Local interval integrability supplies integrability of all
test products; none of the conclusions relies on totalization of a
nonintegrable Bochner integral.

The primitive with the prescribed initial value satisfies the same weak
identity by integration by parts for absolutely continuous functions.
Every compactly supported smooth function has a smooth antiderivative
which vanishes after its support. Testing the difference with those
antiderivatives and applying the distributional fundamental lemma shows
that the original scalar path equals this primitive almost everywhere.
The primitive is continuous on the closed half-line, and an almost-
everywhere bound on its integrand gives the exact Lipschitz estimate.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.TemporalPrimitive

open MeasureTheory Set Filter Function
open scoped Topology ContDiff Interval

/-- The scalar primitive with its actual initial value. -/
def primitive (f₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  f₀ + ∫ s in (0 : ℝ)..t, h s

/-- Interval integrability gives absolute continuity of the primitive,
including both endpoints of the interval. -/
theorem primitive_absolutelyContinuousOnInterval (f₀ : ℝ) {h : ℝ → ℝ} {T : ℝ}
    (hh : IntervalIntegrable h volume (0 : ℝ) T) :
    AbsolutelyContinuousOnInterval (primitive f₀ h) 0 T := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => f₀) 0 T :=
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => f₀)
      (uIcc 0 T)).absolutelyContinuousOnInterval
  exact hc.add (hh.absolutelyContinuousOnInterval_intervalIntegral (by simp))

/-- Local interval integrability on the half-line gives continuity of the
actual primitive on that same closed half-line, retaining time zero. -/
theorem primitive_continuousOn_Ici (f₀ : ℝ) {h : ℝ → ℝ}
    (hh : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable h volume 0 T) :
    ContinuousOn (primitive f₀ h) (Ici (0 : ℝ)) := by
  intro t ht
  change 0 ≤ t at ht
  have hT : 0 ≤ t + 1 := by linarith
  have hc : ContinuousOn (primitive f₀ h) (Icc (0 : ℝ) (t + 1)) := by
    simpa only [uIcc_of_le hT] using
      (primitive_absolutelyContinuousOnInterval f₀ (hh (t + 1) hT)).continuousOn
  apply (hc t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin
  change {x : ℝ | 0 ≤ x ∧ x ≤ t + 1} ∈ nhdsWithin t (Ici (0 : ℝ))
  exact inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)))

/-- Local interval integrability at the boundary implies local
integrability on the open positive half-line needed by the distributional
fundamental lemma. -/
theorem locallyIntegrableOn_Ioi_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T) :
    LocallyIntegrableOn f (Ioi (0 : ℝ)) := by
  intro t ht
  change 0 < t at ht
  have hT : 0 ≤ t + 1 := by linarith
  refine ⟨Icc (0 : ℝ) (t + 1),
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht (lt_add_one t)), ?_⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hf (t + 1) hT)

/-- An upper cutoff gives a slightly later common cutoff for the function
and its derivative. The derivative is taken where the function is locally
identically zero. No differentiability assumption is needed here. -/
theorem upperCutoff_function_and_deriv (ψ : ℝ → ℝ)
    (hcut : ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ψ t = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, B ≤ t → ψ t = 0 ∧ deriv ψ t = 0 := by
  obtain ⟨T, hT, hzero⟩ := hcut
  refine ⟨T + 1, by linarith, ?_⟩
  intro t ht
  have hTt : T < t := by linarith
  refine ⟨hzero t hTt.le, ?_⟩
  have heq : ψ =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
    filter_upwards [Ioi_mem_nhds hTt] with s hs
    exact hzero s hs.le
  simpa only [deriv_const] using heq.deriv_eq

/-- A continuous test with a finite upper cutoff turns a locally
interval-integrable scalar function into an integrable half-line product.
-/
theorem integrableOn_mul_of_upperCutoff {f ψ : ℝ → ℝ}
    (hf : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T)
    (hψ : Continuous ψ)
    (hcut : ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ψ t = 0) :
    IntegrableOn (fun t => f t * ψ t) (Ici (0 : ℝ)) := by
  obtain ⟨T, hT, hzero⟩ := hcut
  have hfinite : IntegrableOn (fun t => f t * ψ t) (Icc (0 : ℝ) T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
      ((hf T hT.le).mul_continuousOn hψ.continuousOn)
  have htail : IntegrableOn (fun t => f t * ψ t) (Ioi T) := by
    refine IntegrableOn.congr_fun (f := fun _ : ℝ => (0 : ℝ))
      integrableOn_zero ?_ measurableSet_Ioi
    intro t ht
    simp only [hzero t ht.le, mul_zero]
  apply (hfinite.union htail).mono_set
  intro t ht
  by_cases htT : t ≤ T
  · exact Or.inl ⟨ht, htT⟩
  · exact Or.inr (lt_of_not_ge htT)

/-- Both terms of the scalar weak identity are genuinely integrable from
the local assumptions and the test cutoff. -/
theorem weakForm_integrableOn {f h ψ : ℝ → ℝ}
    (hf : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T)
    (hh : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable h volume 0 T)
    (hψ : ContDiff ℝ ∞ ψ)
    (hcut : ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ψ t = 0) :
    IntegrableOn (fun t => f t * deriv ψ t + h t * ψ t) (Ici (0 : ℝ)) := by
  obtain ⟨B, hB, hzero⟩ := upperCutoff_function_and_deriv ψ hcut
  exact (integrableOn_mul_of_upperCutoff hf (hψ.continuous_deriv (by simp))
    ⟨B, hB, fun t ht => (hzero t ht).2⟩).add
      (integrableOn_mul_of_upperCutoff hh hψ.continuous hcut)

/-- Integration by parts proves the half-line weak identity for the
primitive with its prescribed initial value. -/
theorem primitive_weakForm (f₀ : ℝ) {h ψ : ℝ → ℝ}
    (hh : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable h volume 0 T)
    (hψ : ContDiff ℝ ∞ ψ)
    (hcut : ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ψ t = 0) :
    (∫ t in Ici (0 : ℝ), primitive f₀ h t * deriv ψ t + h t * ψ t) +
      f₀ * ψ 0 = 0 := by
  obtain ⟨B, hB, hzero⟩ := upperCutoff_function_and_deriv ψ hcut
  have hprim : AbsolutelyContinuousOnInterval (primitive f₀ h) 0 B :=
    primitive_absolutelyContinuousOnInterval f₀ (hh B hB.le)
  have hψac : AbsolutelyContinuousOnInterval ψ 0 B :=
    (hψ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have hder : ∀ᵐ t ∂volume, t ∈ uIcc (0 : ℝ) B →
      deriv (primitive f₀ h) t = h t := by
    filter_upwards [(hh B hB.le).ae_hasDerivAt_integral] with t ht hmem
    exact ((ht hmem 0 (by simp)).const_add f₀).deriv
  have hip : (∫ t in (0 : ℝ)..B,
      primitive f₀ h t * deriv ψ t + h t * ψ t) = -(f₀ * ψ 0) := by
    calc
      (∫ t in (0 : ℝ)..B, primitive f₀ h t * deriv ψ t + h t * ψ t) =
          ∫ t in (0 : ℝ)..B,
            deriv (primitive f₀ h) t * ψ t + primitive f₀ h t * deriv ψ t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hder] with t ht hmem
        rw [ht (uIoc_subset_uIcc hmem)]
        ring
      _ = primitive f₀ h B * ψ B - primitive f₀ h 0 * ψ 0 :=
        hprim.integral_deriv_mul_eq_sub hψac
      _ = -(f₀ * ψ 0) := by simp [primitive, (hzero B le_rfl).1]
  rw [AdmissibleEuler.integral_Ici_eq_Icc_of_upper_cutoff _ hB.le (fun t ht => by
    rw [(hzero t ht).1, (hzero t ht).2]
    simp)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB.le, hip]
  ring

/-- A compactly supported smooth scalar function is the derivative of a
smooth function with an upper cutoff. The antiderivative may be nonzero
at time zero or on negative times, as the source weak formulation allows.
-/
theorem exists_smooth_upperCutoff_antiderivative {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηsupport : HasCompactSupport η) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, B ≤ t → ψ t = 0) ∧
      ∀ t : ℝ, deriv ψ t = η t := by
  obtain ⟨R, hR⟩ := hηsupport.isCompact.bddAbove
  let B : ℝ := max R 0 + 1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right R 0]
  have hRB : R < B := by dsimp [B]; linarith [le_max_left R 0]
  have hηzero (t : ℝ) (ht : B ≤ t) : η t = 0 := by
    by_contra hne
    have hbound : t ≤ R := hR (subset_tsupport η hne)
    linarith
  let ψ : ℝ → ℝ := fun t => ∫ s in B..t, η s
  have hψder (t : ℝ) : HasDerivAt ψ (η t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hη.continuous.intervalIntegrable B t)
      hη.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hη.continuous.continuousAt
  have hder : deriv ψ = η := funext fun t => (hψder t).deriv
  have hψ : ContDiff ℝ ∞ ψ := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (hψder t).differentiableAt, ?_⟩
    rw [hder]
    exact hη
  refine ⟨ψ, hψ, ⟨B, hB, ?_⟩, fun t => (hψder t).deriv⟩
  intro t ht
  change (∫ s in B..t, η s) = 0
  rw [intervalIntegral.integral_of_le ht]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hηzero s hs.1.le

/-- The actual half-line weak identity, including the initial term,
determines the primitive almost everywhere. The scalar identity is an
assumption only in its original test-integral form; no weak derivative or
primitive identity is assumed. -/
theorem ae_eq_primitive_of_halfLineWeak {f h : ℝ → ℝ} (f₀ : ℝ)
    (hf : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T)
    (hh : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable h volume 0 T)
    (hweak : ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ →
      (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ψ t = 0) →
      (∫ t in Ici (0 : ℝ), f t * deriv ψ t + h t * ψ t) + f₀ * ψ 0 = 0) :
    f =ᵐ[volume.restrict (Ici (0 : ℝ))] primitive f₀ h := by
  have hP : ContinuousOn (primitive f₀ h) (Ici (0 : ℝ)) :=
    primitive_continuousOn_Ici f₀ hh
  have hPI : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (primitive f₀ h) volume 0 T :=
    fun T hT =>
      (primitive_absolutelyContinuousOnInterval f₀ (hh T hT)).continuousOn.intervalIntegrable
  have hloc : LocallyIntegrableOn (fun t => f t - primitive f₀ h t) (Ioi (0 : ℝ)) :=
    (locallyIntegrableOn_Ioi_of_intervalIntegrable hf).sub
      ((hP.mono Ioi_subset_Ici_self).locallyIntegrableOn measurableSet_Ioi)
  have hzero : ∀ᵐ t ∂volume, t ∈ Ioi (0 : ℝ) → f t - primitive f₀ h t = 0 := by
    apply (isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro η hη hηsupport hηsubset
    obtain ⟨ψ, hψ, hcut, hder⟩ := exists_smooth_upperCutoff_antiderivative hη hηsupport
    have hfw := hweak ψ hψ hcut
    have hPw := primitive_weakForm f₀ hh hψ hcut
    have hfi := weakForm_integrableOn hf hh hψ hcut
    have hPi := weakForm_integrableOn hPI hh hψ hcut
    change (∫ t : ℝ, η t * (f t - primitive f₀ h t)) = 0
    have hrestrict : (∫ t in Ici (0 : ℝ), η t * (f t - primitive f₀ h t)) =
        ∫ t : ℝ, η t * (f t - primitive f₀ h t) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      have hηzero : η t = 0 := by
        by_contra hne
        exact ht (le_of_lt (hηsubset (subset_tsupport η hne)))
      simp only [hηzero, zero_mul]
    rw [← hrestrict]
    calc
      (∫ t in Ici (0 : ℝ), η t * (f t - primitive f₀ h t)) =
          ∫ t in Ici (0 : ℝ),
            (f t * deriv ψ t + h t * ψ t) -
              (primitive f₀ h t * deriv ψ t + h t * ψ t) := by
        apply integral_congr_ae
        filter_upwards with t
        rw [hder t]
        ring
      _ = (∫ t in Ici (0 : ℝ), f t * deriv ψ t + h t * ψ t) -
          (∫ t in Ici (0 : ℝ), primitive f₀ h t * deriv ψ t + h t * ψ t) :=
        integral_sub hfi hPi
      _ = 0 := by linarith
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  filter_upwards [hzero, hne] with t hz htne ht
  rcases eq_or_lt_of_le ht with heq | hpos
  · exact (htne heq.symm).elim
  · exact sub_eq_zero.mp (hz hpos)

/-- An almost-everywhere bound on the actual integrand gives the exact
Lipschitz estimate for the primitive at all nonnegative times. -/
theorem primitive_abs_sub_le (f₀ : ℝ) {h : ℝ → ℝ} {C : ℝ}
    (hh : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable h volume 0 T)
    (hbound : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), |h t| ≤ C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |primitive f₀ h t - primitive f₀ h s| ≤ C * |t - s| := by
  have hst : IntervalIntegrable h volume s t := (hh s hs).symm.trans (hh t ht)
  have hsub : primitive f₀ h t - primitive f₀ h s = ∫ r in s..t, h r := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hh s hs) hst
    dsimp [primitive]
    linarith
  have hAE : ∀ᵐ x : ℝ ∂volume, x ∈ Ici (0 : ℝ) → ‖h x‖ ≤ C := by
    apply (ae_restrict_iff' measurableSet_Ici).mp
    simpa only [Real.norm_eq_abs] using hbound
  calc
    |primitive f₀ h t - primitive f₀ h s| = ‖∫ r in s..t, h r‖ := by
      rw [hsub, Real.norm_eq_abs]
    _ ≤ C * |t - s| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
      filter_upwards [hAE] with x hx hmem
      change min s t < x ∧ x ≤ max s t at hmem
      exact hx ((le_min hs ht).trans hmem.1.le)

end AdmissibleEuler.TemporalPrimitive

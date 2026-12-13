module

public import AdmissibleEuler.ClassicalPath
public import AdmissibleEuler.ClassicalDerivative
public import AdmissibleEuler.TorusC1Advection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Actual energy conservation for a finite-cylinder C¹ Euler solution

The classical velocity's canonical H-valued path has the spatial integral
of half its Euclidean squared norm as its kinetic energy. On the interior
time interval, differentiation under this spatial integral is justified by
the continuous within-time derivative on the compact closed cylinder.

Pair the actual pointwise Euler equation with the same classical velocity.
The proved C¹ self-advection and pressure-gradient cancellations make the
energy derivative zero. The actual path is norm continuous at both source
endpoints, so the fundamental theorem of calculus gives energy conservation
on the entire closed interval. The degenerate interval is included.

No energy identity is assumed, no exterior derivative is used, and no time
derivative or time regularity of the pressure is required.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped ContDiff Topology Interval

variable {d : ℕ} {T : ℝ}
variable {U : ℝ → Torus d → SpatialVector d} {p : ℝ → Torus d → ℝ}

/-- At every source time, the canonical classical kinetic energy is the
genuine spatial integral of the same classical field. -/
theorem IsClassicalEulerSolutionOn.velocityExtension_kineticEnergy_eq_integral
    (hU : IsClassicalEulerSolutionOn T U p) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    kineticEnergy (hU.velocityExtension hT t : VelocityL2 d) =
      ∫ x : Torus d, (1 / 2 : ℝ) * ‖U t x‖ ^ 2 ∂torusVolume d := by
  rw [kineticEnergy_eq_integral, integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hU.velocityExtension_coeFn_ae hT ht] with x hx
  rw [hx]

/-- The actual classical kinetic energy has derivative zero at every
interior source time. This follows from the equation and the spatial
cancellations, not from an energy assumption. -/
theorem IsClassicalEulerSolutionOn.velocityExtension_kineticEnergy_hasDerivAt_zero
    (hU : IsClassicalEulerSolutionOn T U p) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt
      (fun s => kineticEnergy (hU.velocityExtension hT s : VelocityL2 d)) 0 t := by
  have hTpos : 0 < T := ht.1.trans ht.2
  letI : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : ℝ → Torus d → ℝ := fun s x => (1 / 2 : ℝ) * ‖U s x‖ ^ 2
  let f' : ℝ → Torus d → ℝ := fun s x =>
    inner ℝ (U s x) (timeDerivativeWithin U T s x)
  have hUc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : Continuous (U s) :=
    continuous_of_contDiff_torusLift_c1 (U s) (hU.regularity.contDiff_space hs)
  have hDc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      Continuous (timeDerivativeWithin U T s) :=
    (hU.regularity.timeDerivativeWithin_continuous hTpos).comp
      (show Continuous (fun x : Torus d => ((⟨s, hs⟩ : Icc (0 : ℝ) T), x)) from
        continuous_const.prodMk continuous_id)
  have hfc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : Continuous (f s) :=
    continuous_const.mul ((hUc s hs).norm.pow 2)
  have hf'c (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : Continuous (f' s) :=
    (hUc s hs).inner (hDc s hs)
  have hjoint : Continuous (fun q : Icc (0 : ℝ) T × Torus d => f' q.1 q.2) :=
    hU.regularity.continuous.inner
      (hU.regularity.timeDerivativeWithin_continuous hTpos)
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (univ : Set (Icc (0 : ℝ) T × Torus d))).exists_bound_of_continuousOn
      hjoint.continuousOn
  have hbound : ∀ᵐ x ∂torusVolume d, ∀ s ∈ Ioo (0 : ℝ) T, ‖f' s x‖ ≤ C := by
    filter_upwards with x
    intro s hs
    exact hC ((⟨s, ⟨hs.1.le, hs.2.le⟩⟩ : Icc (0 : ℝ) T), x) (mem_univ _)
  have hdiff : ∀ᵐ x ∂torusVolume d, ∀ s ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun r => f r x) (f' s x) s := by
    filter_upwards with x
    intro s hs
    have hd := ((hU.regularity.timeDerivativeWithin_hasDerivAt s hs x).norm_sq).const_mul
      (1 / 2 : ℝ)
    have hslope : (1 / 2 : ℝ) *
        (2 * inner ℝ (U s x) (timeDerivativeWithin U T s x)) = f' s x := by
      dsimp only [f']
      ring
    change HasDerivAt (fun r => f r x)
      ((1 / 2 : ℝ) * (2 * inner ℝ (U s x) (timeDerivativeWithin U T s x))) s at hd
    rwa [hslope] at hd
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := torusVolume d) (F := f) (F' := f') (x₀ := t)
    (s := Ioo (0 : ℝ) T) (bound := fun _ : Torus d => C)
    (isOpen_Ioo.mem_nhds ht)
    (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hfc s ⟨hs.1.le, hs.2.le⟩).aestronglyMeasurable)
    (continuous_torus_integrable (f t) (hfc t ⟨ht.1.le, ht.2.le⟩))
    (hf'c t ⟨ht.1.le, ht.2.le⟩).aestronglyMeasurable
    hbound (integrable_const C) hdiff
  have hUt := hU.regularity.contDiff_space ⟨ht.1.le, ht.2.le⟩
  have hpt := hU.pressure_regularity t ht
  have hfi : Integrable (f' t) (torusVolume d) :=
    continuous_torus_integrable _ (hf'c t ⟨ht.1.le, ht.2.le⟩)
  have hai : Integrable
      (fun x : Torus d => inner ℝ (U t x) (spatialAdvection (U t) (U t) x))
      (torusVolume d) := spatialAdvection_energy_integrable_c1 (U t) hUt
  have hpi : Integrable
      (fun x : Torus d => inner ℝ (U t x) (scalarTestGradient (p t) x))
      (torusVolume d) := continuous_torus_integrable _
    ((hUc t ⟨ht.1.le, ht.2.le⟩).inner (scalarTestGradient_continuous_c1 (p t) hpt))
  have ha0 : (∫ x : Torus d, inner ℝ (U t x)
      (spatialAdvection (U t) (U t) x) ∂torusVolume d) = 0 :=
    integral_spatialAdvection_energy_eq_zero_c1 (U t) hUt
      (hU.divergence_eq_zero t ⟨ht.1.le, ht.2.le⟩)
  have hp0 : (∫ x : Torus d, inner ℝ (U t x)
      (scalarTestGradient (p t) x) ∂torusVolume d) = 0 := by
    calc
      _ = ∫ x : Torus d, inner ℝ
          ((hU.velocityExtension hT t : VelocityL2 d) x)
          (scalarTestGradient (p t) x) ∂torusVolume d := by
        apply integral_congr_ae
        filter_upwards [hU.velocityExtension_coeFn_ae hT ⟨ht.1.le, ht.2.le⟩] with x hx
        rw [hx]
      _ = 0 := integral_inner_scalarTestGradient_eq_zero_c1
        (hU.velocityExtension hT t) (p t) hpt
  have hpoint (x : Torus d) :
      f' t x + inner ℝ (U t x) (spatialAdvection (U t) (U t) x) +
        inner ℝ (U t x) (scalarTestGradient (p t) x) = 0 := by
    have h := congrArg (fun z : SpatialVector d => inner ℝ (U t x) z) (hU.equation t ht x)
    change inner ℝ (U t x)
      (timeDerivative U t x + spatialAdvection (U t) (U t) x +
        scalarTestGradient (p t) x) = inner ℝ (U t x) 0 at h
    dsimp only [f']
    rw [timeDerivativeWithin_eq_timeDerivative U T t ht x]
    simpa only [inner_add_right, inner_zero_right] using h
  have hzero : (∫ x : Torus d, f' t x ∂torusVolume d) = 0 := by
    have hsum : (∫ x : Torus d,
        f' t x + inner ℝ (U t x) (spatialAdvection (U t) (U t) x) +
          inner ℝ (U t x) (scalarTestGradient (p t) x) ∂torusVolume d) = 0 := by
      simp only [hpoint, integral_zero]
    rw [integral_add (hfi.add hai) hpi, integral_add hfi hai] at hsum
    simpa only [ha0, hp0, add_zero] using hsum
  have hraw := hmain.2
  rw [hzero] at hraw
  apply hraw.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact hU.velocityExtension_kineticEnergy_eq_integral hT ⟨hs.1.le, hs.2.le⟩

/-- A classical C¹ Euler solution conserves its actual canonical kinetic
energy at every time of its finite closed source interval, including both
endpoints and the degenerate interval. -/
theorem IsClassicalEulerSolutionOn.velocityExtension_kineticEnergy_eq_initial
    (hU : IsClassicalEulerSolutionOn T U p) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    kineticEnergy (hU.velocityExtension hT t : VelocityL2 d) =
      kineticEnergy (hU.velocityExtension hT 0 : VelocityL2 d) := by
  by_cases hzero : T = 0
  · have htzero : t = 0 := le_antisymm (hzero ▸ ht.2) ht.1
    subst t
    rfl
  · have hc : Continuous
        (fun s => kineticEnergy (hU.velocityExtension hT s : VelocityL2 d)) :=
      continuous_const.mul
        ((continuous_subtype_val.comp (hU.velocityExtension_continuous hT)).norm.pow 2)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      hc.continuousOn
      (fun s hs => hU.velocityExtension_kineticEnergy_hasDerivAt_zero hT
        ⟨hs.1, hs.2.trans_le ht.2⟩)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 t)
    apply sub_eq_zero.mp
    simpa only [intervalIntegral.integral_zero] using hFTC.symm

end AdmissibleEuler

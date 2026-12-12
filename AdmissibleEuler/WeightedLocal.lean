module

public import AdmissibleEuler.WeightedSpace

/-!
# Finite-time L² control from the exponential weight

Lebesgue measure on `[0, T]` is bounded by `exp T` times the actual weighted
time measure. This gives local square integrability and the precise estimate
used in the final existence argument, without a global energy ceiling.

The restriction map is mathlib's genuine continuous linear map between the
two L² spaces for dominated measures. Its representative and norm formulas
identify it with restriction of the original path. Consequently convergence
in the weighted Hilbert space implies convergence in ordinary L² on every
finite time interval, and the corresponding squared integrals tend to zero.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped ENNReal MeasureTheory Topology

/-- On `[0, T]`, ordinary Lebesgue measure is bounded by `exp T` times
the exponentially weighted time measure. The statement also covers an
empty interval when `T < 0`. -/
theorem restrict_Icc_le_exp_smul_weightedTimeVolume (T : ℝ) :
    (volume : Measure ℝ).restrict (Icc (0 : ℝ) T) ≤
      ENNReal.ofReal (Real.exp T) • weightedTimeVolume := by
  classical
  have hsubset : Icc (0 : ℝ) T ⊆ Ici (0 : ℝ) := fun _ ht => ht.1
  have hdensity : (Icc (0 : ℝ) T).indicator (1 : ℝ → ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp T) • (fun t => ENNReal.ofReal (timeWeight t)) := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · rw [Set.indicator_of_mem ht]
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp T) * ENNReal.ofReal (timeWeight t)
      have hreal : (1 : ℝ) ≤ Real.exp T * timeWeight t := by
        calc
          (1 : ℝ) = Real.exp T * Real.exp (-T) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ Real.exp T * timeWeight t :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (neg_le_neg ht.2)) (Real.exp_pos T).le
      simpa only [ENNReal.ofReal_one, ENNReal.ofReal_mul (Real.exp_pos T).le] using
        ENNReal.ofReal_le_ofReal hreal
    · rw [Set.indicator_of_notMem ht]
      exact zero_le _
  calc
    (volume : Measure ℝ).restrict (Icc (0 : ℝ) T) =
        (volume.restrict (Ici (0 : ℝ))).withDensity
          ((Icc (0 : ℝ) T).indicator (1 : ℝ → ℝ≥0∞)) := by
      rw [withDensity_indicator_one measurableSet_Icc,
        Measure.restrict_restrict_of_subset hsubset]
    _ ≤ (volume.restrict (Ici (0 : ℝ))).withDensity
        (ENNReal.ofReal (Real.exp T) • (fun t => ENNReal.ofReal (timeWeight t))) :=
      withDensity_mono (Filter.Eventually.of_forall hdensity)
    _ = ENNReal.ofReal (Real.exp T) • weightedTimeVolume := by
      rw [withDensity_smul' _ _ ENNReal.ofReal_ne_top]
      rfl

/-- The weighted membership hypothesis gives strong measurability for
ordinary Lebesgue measure on the source half-line. This uses the proved
equality of null sets, with no continuity assumption on the path. -/
theorem aestronglyMeasurable_Ici_of_weighted_memLp {d : ℕ}
    (u : ℝ → VelocityL2 d) (hu : MemLp u 2 weightedTimeVolume) :
    AEStronglyMeasurable u (volume.restrict (Ici (0 : ℝ))) := by
  rcases hu.aestronglyMeasurable with ⟨f, hf, huf⟩
  exact ⟨f, hf, weightedTimeVolume_ae_iff.mp huf⟩

/-- Every weighted square-integrable path is square integrable on each
finite nonnegative time interval. -/
theorem memLp_Icc_of_weighted_memLp {d : ℕ} (u : ℝ → VelocityL2 d)
    (hu : MemLp u 2 weightedTimeVolume) (T : ℝ) :
    MemLp u 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  hu.of_measure_le_smul ENNReal.ofReal_ne_top
    (restrict_Icc_le_exp_smul_weightedTimeVolume T)

/-- In particular, the squared spatial L² norm is genuinely integrable
on a finite interval, even without a uniform energy bound. -/
theorem norm_sq_integrableOn_Icc_of_weighted_memLp {d : ℕ}
    (u : ℝ → VelocityL2 d) (hu : MemLp u 2 weightedTimeVolume) (T : ℝ) :
    IntegrableOn (fun t => ‖u t‖ ^ 2) (Icc (0 : ℝ) T) := by
  have hlocal := memLp_Icc_of_weighted_memLp u hu T
  exact (memLp_two_iff_integrable_sq_norm hlocal.aestronglyMeasurable).mp hlocal

/-- The exact finite-horizon comparison from the source existence proof.
It applies to any weighted L² path, including a difference of two paths.
-/
theorem integral_norm_sq_Icc_le_exp_mul_weightedNormSq {d : ℕ}
    (u : ℝ → VelocityL2 d) (hu : MemLp u 2 weightedTimeVolume) (T : ℝ) :
    (∫ t in Icc (0 : ℝ) T, ‖u t‖ ^ 2) ≤ Real.exp T * weightedNormSq u := by
  have hsq : Integrable (fun t => ‖u t‖ ^ 2) weightedTimeVolume :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hscaled : Integrable (fun t => ‖u t‖ ^ 2)
      (ENNReal.ofReal (Real.exp T) • weightedTimeVolume) :=
    hsq.smul_measure ENNReal.ofReal_ne_top
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal (timeWeight t)) :=
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hreal (t : ℝ) : (ENNReal.ofReal (timeWeight t)).toReal = timeWeight t :=
    ENNReal.toReal_ofReal (Real.exp_pos (-t)).le
  have hformula : (∫ t, ‖u t‖ ^ 2 ∂weightedTimeVolume) = weightedNormSq u := by
    simpa only [weightedTimeVolume, weightedNormSq, hreal, smul_eq_mul] using
      (integral_withDensity_eq_integral_toReal_smul hw
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
        (fun t => ‖u t‖ ^ 2) (μ := volume.restrict (Ici (0 : ℝ))))
  calc
    (∫ t in Icc (0 : ℝ) T, ‖u t‖ ^ 2) ≤
        ∫ t, ‖u t‖ ^ 2 ∂ENNReal.ofReal (Real.exp T) • weightedTimeVolume :=
      integral_mono_measure (restrict_Icc_le_exp_smul_weightedTimeVolume T)
        (Filter.Eventually.of_forall fun t => sq_nonneg ‖u t‖) hscaled
    _ = Real.exp T * weightedNormSq u := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos T).le,
        smul_eq_mul, hformula]

/-- Ordinary, unweighted L² on a finite source time interval. -/
abbrev LocalVelocityL2 (d : ℕ) (T : ℝ) :=
  Lp (VelocityL2 d) 2 (volume.restrict (Icc (0 : ℝ) T))

/-- The actual continuous linear restriction map, supplied by domination
of the local measure by a finite multiple of the weighted measure. -/
def weightedToLocalL2 (d : ℕ) (T : ℝ) :
    WeightedVelocityL2 d →L[ℝ] LocalVelocityL2 d T :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (restrict_Icc_le_exp_smul_weightedTimeVolume T)

/-- The restriction map represents the same path for a.e. time in `[0, T]`.
-/
theorem weightedToLocalL2_coeFn_ae {d : ℕ} (T : ℝ) (v : WeightedVelocityL2 d) :
    (weightedToLocalL2 d T v : ℝ → VelocityL2 d) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (restrict_Icc_le_exp_smul_weightedTimeVolume T) v

/-- The ordinary local Hilbert norm is the actual squared-norm integral
of the original weighted representative on the finite interval. -/
theorem weightedToLocalL2_norm_sq {d : ℕ} (T : ℝ) (v : WeightedVelocityL2 d) :
    ‖weightedToLocalL2 d T v‖ ^ 2 = ∫ t in Icc (0 : ℝ) T, ‖v t‖ ^ 2 := by
  calc
    ‖weightedToLocalL2 d T v‖ ^ 2 =
        ∫ t in Icc (0 : ℝ) T, ‖weightedToLocalL2 d T v t‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using
        (MeasureTheory.L2.inner_def (𝕜 := ℝ)
          (weightedToLocalL2 d T v) (weightedToLocalL2 d T v))
    _ = ∫ t in Icc (0 : ℝ) T, ‖v t‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [weightedToLocalL2_coeFn_ae T v] with t ht
      rw [ht]

/-- The local restriction satisfies the exact squared-norm comparison. -/
theorem weightedToLocalL2_norm_sq_le {d : ℕ} (T : ℝ) (v : WeightedVelocityL2 d) :
    ‖weightedToLocalL2 d T v‖ ^ 2 ≤ Real.exp T * ‖v‖ ^ 2 := by
  rw [weightedToLocalL2_norm_sq, weightedVelocityL2_norm_sq]
  exact integral_norm_sq_Icc_le_exp_mul_weightedNormSq
    (v : ℝ → VelocityL2 d) (Lp.memLp v) T

/-- Differences of local classes have the integral of the pointwise
representative difference as their squared norm. -/
theorem weightedToLocalL2_sub_norm_sq {d : ℕ} (T : ℝ)
    (v w : WeightedVelocityL2 d) :
    ‖weightedToLocalL2 d T v - weightedToLocalL2 d T w‖ ^ 2 =
      ∫ t in Icc (0 : ℝ) T, ‖v t - w t‖ ^ 2 := by
  calc
    ‖weightedToLocalL2 d T v - weightedToLocalL2 d T w‖ ^ 2 =
        ∫ t in Icc (0 : ℝ) T,
          ‖(weightedToLocalL2 d T v - weightedToLocalL2 d T w) t‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using
        (MeasureTheory.L2.inner_def (𝕜 := ℝ)
          (weightedToLocalL2 d T v - weightedToLocalL2 d T w)
          (weightedToLocalL2 d T v - weightedToLocalL2 d T w))
    _ = ∫ t in Icc (0 : ℝ) T, ‖v t - w t‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (weightedToLocalL2 d T v) (weightedToLocalL2 d T w),
        weightedToLocalL2_coeFn_ae T v, weightedToLocalL2_coeFn_ae T w] with t ht hv hw
      rw [ht, Pi.sub_apply, hv, hw]

/-- Weighted L² convergence implies convergence in the actual ordinary
L² space on every finite interval. This holds for arbitrary filters. -/
theorem weightedToLocalL2_tendsto {d : ℕ} {ι : Type*} {l : Filter ι}
    {v : ι → WeightedVelocityL2 d} {w : WeightedVelocityL2 d}
    (hv : Tendsto v l (𝓝 w)) (T : ℝ) :
    Tendsto (fun n => weightedToLocalL2 d T (v n)) l (𝓝 (weightedToLocalL2 d T w)) :=
  ((weightedToLocalL2 d T).continuous.tendsto w).comp hv

/-- Equivalently, the finite-horizon squared integrals of the velocity
differences tend to zero under weighted Hilbert-space convergence. -/
theorem integral_sub_norm_sq_Icc_tendsto_zero {d : ℕ} {ι : Type*} {l : Filter ι}
    {v : ι → WeightedVelocityL2 d} {w : WeightedVelocityL2 d}
    (hv : Tendsto v l (𝓝 w)) (T : ℝ) :
    Tendsto (fun n => ∫ t in Icc (0 : ℝ) T, ‖v n t - w t‖ ^ 2) l (𝓝 0) := by
  have hlocal := weightedToLocalL2_tendsto hv T
  have hconst : Tendsto (fun _ : ι => weightedToLocalL2 d T w) l
      (𝓝 (weightedToLocalL2 d T w)) := tendsto_const_nhds
  have hnorm : Tendsto
      (fun n => ‖weightedToLocalL2 d T (v n) - weightedToLocalL2 d T w‖ ^ 2)
      l (𝓝 0) := by
    simpa using (hlocal.sub hconst).norm.pow 2
  simpa only [weightedToLocalL2_sub_norm_sq] using hnorm

end AdmissibleEuler

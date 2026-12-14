module

public import AdmissibleEuler.SubsolutionBlend
public import AdmissibleEuler.TimeSeparatedTests
public import AdmissibleEuler.TemporalPrimitive
public import AdmissibleEuler.WeakRepresentative
public import AdmissibleEuler.GalerkinSubsolution
public import AdmissibleEuler.TimeTranslationTests
public import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time traces for restarting and splicing subsolutions

Source Lemma 3 restarts the construction at a positive time and glues the
continuation to the original prefix. The weak equation must retain the
actual velocity trace at that time. Multiplying an original source test
by a smooth scalar time function gives a scalar distributional derivative
for its pairing with the weakly continuous velocity. The existing scalar
primitive theorem identifies this pairing almost everywhere; continuity
then gives the identity at every nonnegative time, including zero.

All time integrability follows from the actual source subsolution fields.
The spatial moment remains a genuine signed measure, with no density
or norm continuity assumption. The same source trace cancels the boundary terms in the actual splice.
The completed Galerkin construction then supplies a continuation with the
energy ceiling at the restart time, preserving the original prefix.
Variable-scale smoothing is a separate construction.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ContDiff BigOperators

/-- The actual spatial pairing of a velocity path with a time-dependent
source test, retaining the chosen time and its trace. -/
def subsolutionTestPairing {d : ℕ} (v : ℝ → SolenoidalL2 d)
    (φ : ℝ → Torus d → SpatialVector d) (t : ℝ) : ℝ :=
  ∫ x : Torus d, inner ℝ ((v t : VelocityL2 d) x) (φ t x) ∂torusVolume d

/-- The literal time integrand of the source subsolution residual. -/
def subsolutionTestIntegrand {d : ℕ} (v : ℝ → SolenoidalL2 d)
    (V : ℝ → MatrixSignedMeasure d) (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsSmoothVectorTest φ) (t : ℝ) : ℝ :=
  (∫ x : Torus d, inner ℝ ((v t : VelocityL2 d) x)
    (timeDerivative φ t x) ∂torusVolume d) +
  matrixMeasurePairing (V t)
    (operatorTestField (spatialDerivative (φ t))
      (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))

private theorem inner_continuousOn_of_weak_and_strong
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u b : ℝ → H} {s : Set ℝ} {C : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ H (u t)) s)
    (hb : ContinuousOn b s) (hbound : ∀ t ∈ s, ‖u t‖ ≤ C) :
    ContinuousOn (fun t => inner ℝ (u t) (b t)) s := by
  intro t ht
  change Tendsto (fun r => inner ℝ (u r) (b r)) (𝓝[s] t)
    (𝓝 (inner ℝ (u t) (b t)))
  have hfixed : Tendsto (fun r => inner ℝ (u r) (b t)) (𝓝[s] t)
      (𝓝 (inner ℝ (u t) (b t))) := by
    have h := (AllTimeBound.pairings_continuousOn_of_weak_continuousOn hu (b t)) t ht
    change Tendsto (fun r => inner ℝ (b t) (u r)) (𝓝[s] t)
      (𝓝 (inner ℝ (b t) (u t))) at h
    simpa only [real_inner_comm] using h
  have hsmall : Tendsto (fun r => inner ℝ (u r) (b r - b t)) (𝓝[s] t) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun r => C * ‖b r - b t‖)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (norm_inner_le_norm (u r) (b r - b t)).trans
        (mul_le_mul_of_nonneg_right (hbound r hr) (norm_nonneg _))
    · simpa only [sub_self, norm_zero, mul_zero] using
        (((hb t ht).sub_const (b t)).norm.const_mul C)
  have heq : (fun r => inner ℝ (u r) (b t) + inner ℝ (u r) (b r - b t)) =
      (fun r => inner ℝ (u r) (b r)) := by
    funext r
    rw [inner_sub_right]
    ring
  have hsum := hfixed.add hsmall
  simpa only [heq, add_zero] using hsum

/-- The original weak continuity and energy bound make the actual
pairing with a time-dependent smooth test continuous on the closed half-line.
The test is embedded into the genuine spatial L² space. -/
theorem IsSubsolution.testPairing_continuousOn {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    ContinuousOn (subsolutionTestPairing v φ) (Ici (0 : ℝ)) := by
  let b : ℝ → VelocityL2 d := fun t =>
    ContinuousMap.toLp 2 (torusVolume d) ℝ (timeVectorField φ hφ.1.continuous t)
  have hb : Continuous b :=
    (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
      (timeVectorField φ hφ.1.continuous).continuous
  have hbound (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      ‖(v t : VelocityL2 d)‖ ≤ E + 1 := by
    have hK := h.kineticEnergy_le t ht
    change (1 / 2 : ℝ) * ‖(v t : VelocityL2 d)‖ ^ 2 ≤ E at hK
    nlinarith [sq_nonneg (‖(v t : VelocityL2 d)‖ - 1)]
  have hc := inner_continuousOn_of_weak_and_strong
    (solenoidal_weak_continuousOn_inclusion h.weakly_continuous) hb.continuousOn hbound
  have heq : subsolutionTestPairing v φ =
      fun t => inner ℝ (v t : VelocityL2 d) (b t) := by
    funext t
    exact (inner_continuousFieldL2_eq_integral (v t : VelocityL2 d)
      (timeVectorField φ hφ.1.continuous t)
      (timeVectorField φ hφ.1.continuous t).continuous).symm
  rw [heq]
  exact hc

private theorem timeSmul_isSmoothVectorTest {d : ℕ}
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    IsSmoothVectorTest (fun t x => ψ t • φ t x) := by
  refine ⟨(hψ.comp contDiff_fst).smul hφ.1, ?_⟩
  obtain ⟨T, hT, hzero⟩ := hφ.2
  refine ⟨T, hT, ?_⟩
  intro t ht x
  change ψ t • φ t x = 0
  rw [hzero t ht x, smul_zero]

private theorem timeSmul_isDivergenceFreeTest {d : ℕ}
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ) :
    IsDivergenceFreeTest (fun t x => ψ t • φ t x) := by
  refine ⟨timeSmul_isSmoothVectorTest ψ hψ φ hφ.1, ?_⟩
  intro t ht x
  rw [spatialDivergence_const_smul (φ t) (hφ.1.1.contDiff_space t),
    hφ.2 t ht x, mul_zero]

private theorem timeDerivative_timeSmul {d : ℕ}
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ)
    (t : ℝ) (x : Torus d) :
    timeDerivative (fun s y => ψ s • φ s y) t x =
      deriv ψ t • φ t x + ψ t • timeDerivative φ t x := by
  have h := ((((hψ.differentiable (by simp)) t).hasDerivAt).smul
    (timeDerivative_hasDerivAt φ hφ t x)).deriv
  change deriv (fun s : ℝ => ψ s • φ s x) t =
    ψ t • timeDerivative φ t x + deriv ψ t • φ t x at h
  change deriv (fun s : ℝ => ψ s • φ s x) t =
    deriv ψ t • φ t x + ψ t • timeDerivative φ t x
  exact h.trans (add_comm _ _)

private theorem operatorTestField_const_smul {d : ℕ}
    (A : Torus d → SpatialVector d →L[ℝ] SpatialVector d)
    (hA : Continuous A) (c : ℝ) :
    operatorTestField (fun x => c • A x) (hA.const_smul c) =
      c • operatorTestField A hA := by
  funext i j
  ext x
  change inner ℝ (EuclideanSpace.single i (1 : ℝ))
      ((c • A x) (EuclideanSpace.single j (1 : ℝ))) =
    c * inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (A x (EuclideanSpace.single j (1 : ℝ)))
  rw [ContinuousLinearMap.smul_apply, real_inner_smul_right]

/-- Multiplying an original source test by a scalar smooth time function
gives the exact scalar distributional identity for its time-dependent
velocity pairing. No extra vanishing condition is imposed at time zero. -/
theorem IsSubsolution.testPairing_weakForm {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    (∫ t in Ici (0 : ℝ), subsolutionTestPairing v φ t * deriv ψ t +
      subsolutionTestIntegrand v V φ hφ.1 t * ψ t) +
      subsolutionTestPairing v φ 0 * ψ 0 = 0 := by
  have htest := timeSmul_isDivergenceFreeTest ψ hψ φ hφ
  have heq := h.equation (fun t x => ψ t • φ t x) htest
  have hlinear (t : ℝ) :
      (∫ x : Torus d, inner ℝ ((v t : VelocityL2 d) x)
        (timeDerivative (fun s y => ψ s • φ s y) t x) ∂torusVolume d) =
        deriv ψ t * subsolutionTestPairing v φ t +
          ψ t * ∫ x : Torus d, inner ℝ ((v t : VelocityL2 d) x)
            (timeDerivative φ t x) ∂torusVolume d := by
    simp_rw [timeDerivative_timeSmul ψ hψ φ hφ.1.1,
      inner_add_right, real_inner_smul_right]
    have hc : Continuous (φ t) :=
      hφ.1.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hdt : Continuous (timeDerivative φ t) :=
      (timeDerivative_joint_continuous φ hφ.1.1).comp
        (continuous_const.prodMk continuous_id)
    rw [integral_add
      ((velocity_inner_continuous_integrable (v t : VelocityL2 d) (φ t) hc).const_mul
        (deriv ψ t))
      ((velocity_inner_continuous_integrable (v t : VelocityL2 d)
        (timeDerivative φ t) hdt).const_mul (ψ t)), integral_const_mul, integral_const_mul]
    rfl
  have hmatrix (t : ℝ) :
      operatorTestField (spatialDerivative (fun x => ψ t • φ t x))
        (spatialDerivative_continuous _ (htest.1.1.contDiff_space t)) =
        ψ t • operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.1.contDiff_space t)) := by
    funext i j
    ext x
    change inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (spatialDerivative (fun y => ψ t • φ t y) x (EuclideanSpace.single j (1 : ℝ))) =
      ψ t * inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (spatialDerivative (φ t) x (EuclideanSpace.single j (1 : ℝ)))
    rw [spatialDerivative_const_smul (φ t) (hφ.1.1.contDiff_space t) (ψ t) x,
      ContinuousLinearMap.smul_apply, real_inner_smul_right]
  have hres : subsolutionResidual u₀ v V (fun t x => ψ t • φ t x) htest.1 =
      (∫ t in Ici (0 : ℝ), subsolutionTestPairing v φ t * deriv ψ t +
        subsolutionTestIntegrand v V φ hφ.1 t * ψ t) +
        subsolutionTestPairing v φ 0 * ψ 0 := by
    unfold subsolutionResidual
    congr 1
    · apply integral_congr_ae
      filter_upwards with t
      rw [hlinear t, hmatrix t, matrixMeasurePairing_smul]
      dsimp only [subsolutionTestIntegrand]
      ring
    · rw [← h.initial_eq]
      simp_rw [real_inner_smul_right]
      rw [integral_const_mul]
      change ψ 0 * subsolutionTestPairing v φ 0 = _
      ring
  rw [hres] at heq
  exact heq

/-- Every source subsolution has the actual finite-prefix weak equation
at each nonnegative endpoint. The velocity trace is its original weakly
continuous value; no exceptional-time restriction is introduced. -/
theorem IsSubsolution.prefix_equation {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ)
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in (0 : ℝ)..a, subsolutionTestIntegrand v V φ hφ.1 t) =
      subsolutionTestPairing v φ a - subsolutionTestPairing v φ 0 := by
  let f : ℝ → ℝ := subsolutionTestPairing v φ
  let g : ℝ → ℝ := subsolutionTestIntegrand v V φ hφ.1
  have hfcont : ContinuousOn f (Ici (0 : ℝ)) := h.testPairing_continuousOn φ hφ.1
  have hf (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable f volume 0 T := by
    have hc : ContinuousOn f (uIcc (0 : ℝ) T) := by
      simpa only [uIcc_of_le hT] using
        (hfcont.mono (show Icc (0 : ℝ) T ⊆ Ici (0 : ℝ) from fun _ ht => ht.1))
    exact hc.intervalIntegrable
  have hg (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((h.weakForm_time_integrable φ hφ.1).mono_set (fun _ ht => ht.1))
  have hae : f =ᵐ[volume.restrict (Ici (0 : ℝ))] TemporalPrimitive.primitive (f 0) g :=
    TemporalPrimitive.ae_eq_primitive_of_halfLineWeak (f 0) hf hg
      (fun ψ hψ _hcut => h.testPairing_weakForm φ hφ ψ hψ)
  have heq := WeakPath.eq_on_Ici_of_continuousOn_of_ae_eq hfcont
    (TemporalPrimitive.primitive_continuousOn_Ici (f 0) hg) hae a ha
  change f a = f 0 + ∫ t in (0 : ℝ)..a, g t at heq
  change (∫ t in (0 : ℝ)..a, g t) = f a - f 0
  linarith

/-- Preserve a path up to time `a` and place the continuation in elapsed
time after `a`. At the join, the original trace is retained. -/
def timeSplice {A : Type*} (a : ℝ) (v w : ℝ → A) (t : ℝ) : A :=
  if t ≤ a then v t else w (t - a)

private theorem continuousOn_timeSplice {A : Type*} [TopologicalSpace A]
    (a : ℝ) (v w : ℝ → A)
    (hv : ContinuousOn v (Ici (0 : ℝ)))
    (hw : ContinuousOn w (Ici (0 : ℝ))) (hzero : w 0 = v a) :
    ContinuousOn (timeSplice a v w) (Ici (0 : ℝ)) := by
  apply ContinuousOn.if
  · intro t ht
    have hta : t = a := by
      have hfront := ht.2
      change t ∈ frontier (Iic a) at hfront
      simpa only [frontier_Iic, mem_singleton_iff] using hfront
    subst t
    simpa only [sub_self] using hzero.symm
  · exact hv.mono inter_subset_left
  · have hset : {t : ℝ | ¬t ≤ a} = Ioi a := by
      ext t
      simp only [mem_setOf_eq, mem_Ioi, not_le]
    rw [hset, closure_Ioi]
    exact hw.comp (continuous_id.sub continuous_const).continuousOn
      (fun t ht => sub_nonneg.mpr ht.2)

private theorem ae_timeSplice (a : ℝ) {p q : ℝ → Prop}
    (hp : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), p t)
    (hq : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), q t) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), if t ≤ a then p t else q (t - a) := by
  have hqtail : ∀ᵐ t ∂volume.restrict (Ici a), q (t - a) :=
    (measurePreserving_timeSubtract_Ici a).quasiMeasurePreserving.tendsto_ae.eventually hq
  have hqglobal : ∀ᵐ t ∂volume, t ∈ Ici a → q (t - a) :=
    (ae_restrict_iff' measurableSet_Ici).mp hqtail
  filter_upwards [hp, ae_restrict_of_ae hqglobal] with t hpt hqt
  by_cases ht : t ≤ a
  · simpa only [if_pos ht] using hpt
  · simpa only [if_neg ht] using hqt (le_of_lt (lt_of_not_ge ht))

private theorem weaklyMeasurableMoment_timeSplice {d : ℕ}
    (a : ℝ) {V W : ℝ → MatrixSignedMeasure d}
    (hV : IsWeaklyMeasurableMoment V) (hW : IsWeaklyMeasurableMoment W) :
    IsWeaklyMeasurableMoment (timeSplice a V W) := by
  intro i j f
  rcases hV i j f with ⟨fV, hfV, heqV⟩
  rcases hW i j f with ⟨fW, hfW, heqW⟩
  refine ⟨timeSplice a fV fW, ?_, ?_⟩
  · exact hfV.piecewise measurableSet_Iic (hfW.comp (measurable_id.sub_const a))
  · filter_upwards [ae_timeSplice a heqV heqW] with t ht
    by_cases hta : t ≤ a
    · simpa only [timeSplice, if_pos hta] using ht
    · simpa only [timeSplice, if_neg hta] using ht

private theorem integral_timeSplice_Ici (a : ℝ) (ha : 0 ≤ a)
    (f g : ℝ → ℝ) (hf : IntegrableOn f (Ici (0 : ℝ)))
    (hg : IntegrableOn g (Ici (0 : ℝ))) :
    (∫ t in Ici (0 : ℝ), timeSplice a f g t) =
      (∫ t in (0 : ℝ)..a, f t) + ∫ t in Ici (0 : ℝ), g t := by
  have hpre : IntegrableOn (timeSplice a f g) (Icc (0 : ℝ) a) :=
    (hf.mono_set (fun _ ht => ht.1)).congr_fun
      (fun t ht => by simp only [timeSplice, if_pos ht.2]) measurableSet_Icc
  have hgshift : IntegrableOn (fun t => g (t - a)) (Ici a) :=
    (integrableOn_Ici_timeSubtract_iff g a).mpr hg
  have htail : IntegrableOn (timeSplice a f g) (Ioi a) :=
    (hgshift.mono_set Ioi_subset_Ici_self).congr_fun
      (fun t ht => by simp only [timeSplice, if_neg (not_le_of_gt ht)]) measurableSet_Ioi
  have hunion : Icc (0 : ℝ) a ∪ Ioi a = Ici (0 : ℝ) := by
    ext t
    constructor
    · rintro (ht | ht)
      · exact ht.1
      · exact ha.trans ht.le
    · intro ht
      by_cases hta : t ≤ a
      · exact Or.inl ⟨ht, hta⟩
      · exact Or.inr (lt_of_not_ge hta)
  have hdis : Disjoint (Icc (0 : ℝ) a) (Ioi a) := by
    apply Set.disjoint_left.mpr
    intro t ht hta
    exact (not_lt_of_ge ht.2) hta
  calc
    (∫ t in Ici (0 : ℝ), timeSplice a f g t) =
        (∫ t in Icc (0 : ℝ) a, timeSplice a f g t) +
          ∫ t in Ioi a, timeSplice a f g t := by
      rw [← hunion]
      exact setIntegral_union hdis measurableSet_Ioi hpre htail
    _ = (∫ t in Icc (0 : ℝ) a, f t) + ∫ t in Ioi a, g (t - a) := by
      congr 1
      · apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        simp only [timeSplice, if_pos ht.2]
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simp only [timeSplice, if_neg (not_le_of_gt ht)]
    _ = (∫ t in (0 : ℝ)..a, f t) + ∫ t in Ici a, g (t - a) := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ha,
        integral_Ici_eq_integral_Ioi]
    _ = _ := by rw [integral_Ici_timeSubtract g a hg]

private theorem splice_subsolution_equation {d : ℕ}
    {u₀ : SolenoidalL2 d} {E F : ℝ} {a : ℝ}
    {v w : ℝ → SolenoidalL2 d} {V W : ℝ → MatrixSignedMeasure d}
    (hv : IsSubsolution u₀ E v V) (hw : IsSubsolution (v a) F w W)
    (ha : 0 ≤ a) (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsDivergenceFreeTest φ) :
    subsolutionResidual u₀ (timeSplice a v w) (timeSplice a V W) φ hφ.1 = 0 := by
  let φa : ℝ → Torus d → SpatialVector d := fun s x => φ (s + a) x
  have hφa : IsDivergenceFreeTest φa := hφ.timeTranslate ha
  let f : ℝ → ℝ := subsolutionTestIntegrand v V φ hφ.1
  let g : ℝ → ℝ := subsolutionTestIntegrand w W φa hφa.1
  have hspliced (t : ℝ) :
      subsolutionTestIntegrand (timeSplice a v w) (timeSplice a V W) φ hφ.1 t =
        timeSplice a f g t := by
    by_cases ht : t ≤ a
    · simp only [subsolutionTestIntegrand, timeSplice, if_pos ht, f]
    · simp only [subsolutionTestIntegrand, timeSplice, if_neg ht, g, φa,
        timeDerivative_timeTranslate φ hφ.1.1, sub_add_cancel]
      apply congrArg (fun A : MatrixTestField d =>
        (∫ x : Torus d, inner ℝ ((w (t - a) : VelocityL2 d) x)
          (timeDerivative φ t x) ∂torusVolume d) + matrixMeasurePairing (W (t - a)) A)
      funext i j
      ext x
      change inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (spatialDerivative (φ t) x (EuclideanSpace.single j (1 : ℝ))) =
        inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (spatialDerivative (fun y => φ (t - a + a) y) x
            (EuclideanSpace.single j (1 : ℝ)))
      rw [sub_add_cancel]
  have hsplit :
      (∫ t in Ici (0 : ℝ),
        subsolutionTestIntegrand (timeSplice a v w) (timeSplice a V W) φ hφ.1 t) =
        (∫ t in (0 : ℝ)..a, f t) + ∫ t in Ici (0 : ℝ), g t := by
    simp_rw [hspliced]
    exact integral_timeSplice_Ici a ha f g
      (hv.weakForm_time_integrable φ hφ.1) (hw.weakForm_time_integrable φa hφa.1)
  have hprefix : (∫ t in (0 : ℝ)..a, f t) =
      subsolutionTestPairing v φ a - subsolutionTestPairing v φ 0 :=
    hv.prefix_equation φ hφ ha
  have hrestart : (∫ t in Ici (0 : ℝ), g t) + subsolutionTestPairing v φ a = 0 := by
    simpa only [subsolutionResidual, g, subsolutionTestIntegrand, φa,
      subsolutionTestPairing, zero_add] using hw.equation φa hφa
  have hinit : subsolutionTestPairing v φ 0 =
      ∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d := by
    simp only [subsolutionTestPairing, hv.initial_eq]
  change (∫ t in Ici (0 : ℝ),
    subsolutionTestIntegrand (timeSplice a v w) (timeSplice a V W) φ hφ.1 t) +
      (∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d) = 0
  rw [hsplit, hprefix, ← hinit]
  linarith

/-- A subsolution continuation can be spliced at any nonnegative time
where its initial datum is the original actual velocity trace. Its energy
ceiling may be lower. Every original source test and all measure-valued
fields are retained; no additional time trace premise is assumed. -/
theorem IsSubsolution.splice {d : ℕ}
    {u₀ : SolenoidalL2 d} {E F : ℝ} {a : ℝ}
    {v w : ℝ → SolenoidalL2 d} {V W : ℝ → MatrixSignedMeasure d}
    (hv : IsSubsolution u₀ E v V) (hw : IsSubsolution (v a) F w W)
    (ha : 0 ≤ a) (hFE : F ≤ E) :
    IsSubsolution u₀ E (timeSplice a v w) (timeSplice a V W) := by
  refine
    { initial_energy_le := hv.initial_energy_le
      weakly_continuous := ?_
      initial_eq := ?_
      symmetric := ?_
      weakly_measurable := weaklyMeasurableMoment_timeSplice a hv.weakly_measurable
        hw.weakly_measurable
      equation := fun φ hφ => splice_subsolution_equation hv hw ha φ hφ
      positive_defect := ?_
      trace_bound := ?_ }
  · have hc := continuousOn_timeSplice a
      (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t))
      (fun t => toWeakSpace ℝ (SolenoidalL2 d) (w t))
      hv.weakly_continuous hw.weakly_continuous
      (congrArg (toWeakSpace ℝ (SolenoidalL2 d)) hw.initial_eq)
    change ContinuousOn (fun t => if t ≤ a then toWeakSpace ℝ (SolenoidalL2 d) (v t)
      else toWeakSpace ℝ (SolenoidalL2 d) (w (t - a))) (Ici (0 : ℝ)) at hc
    simpa only [timeSplice, apply_ite] using hc
  · simp only [timeSplice, if_pos ha, hv.initial_eq]
  · intro t ht i j
    by_cases hta : t ≤ a
    · simpa only [timeSplice, if_pos hta] using hv.symmetric t ht i j
    · simpa only [timeSplice, if_neg hta] using
        hw.symmetric (t - a) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hta))) i j
  · filter_upwards [ae_timeSplice a hv.positive_defect hw.positive_defect] with t ht
    by_cases hta : t ≤ a
    · simpa only [timeSplice, if_pos hta] using ht
    · simpa only [timeSplice, if_neg hta] using ht
  · filter_upwards [ae_timeSplice a hv.trace_bound hw.trace_bound] with t ht
    by_cases hta : t ≤ a
    · simpa only [timeSplice, if_pos hta] using ht
    · simp only [if_neg hta] at ht
      simpa only [timeSplice, if_neg hta] using ht.trans hFE

/-- Lemma 3's restart is constructed by the completed Galerkin existence
theorem, then spliced with the original prefix. The tail has the actual
energy ceiling at the restart time, at every velocity time and almost
every moment time. This is the source of the strict gap when E[v(a)]<E.
-/
theorem IsSubsolution.exists_spliced_restart {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d),
      IsSubsolution u₀ E w W ∧
      (∀ t ∈ Icc (0 : ℝ) a, w t = v t ∧ W t = V t) ∧
      (∀ t : ℝ, a ≤ t → kineticEnergy (w t : VelocityL2 d) ≤
        kineticEnergy (v a : VelocityL2 d)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi a),
        (1 / 2 : ℝ) * (∑ i : Fin d, W t i i univ) ≤
          kineticEnergy (v a : VelocityL2 d) := by
  obtain ⟨w, W, hw⟩ := exists_subsolution_initial_energy (v a)
  refine ⟨timeSplice a v w, timeSplice a V W,
    h.splice hw ha (h.kineticEnergy_le a ha), ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨if_pos ht.2, if_pos ht.2⟩
  · intro t ht
    by_cases hta : t ≤ a
    · have htaeq : t = a := le_antisymm hta ht
      subst t
      simp [timeSplice]
    · simpa only [timeSplice, if_neg hta] using
        hw.kineticEnergy_le (t - a) (sub_nonneg.mpr ht)
  · have htail : ∀ᵐ t ∂volume.restrict (Ici a),
        (1 / 2 : ℝ) * (∑ i : Fin d, W (t - a) i i univ) ≤
          kineticEnergy (v a : VelocityL2 d) :=
      (measurePreserving_timeSubtract_Ici a).quasiMeasurePreserving.tendsto_ae.eventually
        hw.trace_bound
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self htail] with t ht htr
    simpa only [timeSplice, if_neg (not_le_of_gt ht)] using htr


end AdmissibleEuler

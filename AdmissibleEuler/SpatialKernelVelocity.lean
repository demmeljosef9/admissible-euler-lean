module

public import AdmissibleEuler.ScaledSpatialKernelContinuity
public import AdmissibleEuler.SpatialIntegrals
public import AdmissibleEuler.WeakPath
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A continuous representative of the actual spatial velocity average

The spatial smoothing of an actual `VelocityL2` element is defined through
its Hilbert pairings with `K_r(x,·) e_i`. These continuous test classes give
a continuous Euclidean-valued field, without choosing a jointly measurable
representative of a time-dependent velocity.

The resulting `L²` class is identified with the genuine Bochner average
of torus translations against the fixed spatial bump. First, continuous
fields give the identity through Haar translation and the continuous-map
integral; density and continuity extend it to all `L²` classes. Then the
full-lattice periodization integral, applied to a continuous compactly
supported Hilbert-valued field, identifies the torus average with the
Euclidean one. Every positive radius is allowed.

This module treats one fixed spatial smoothing step. Identifying the
subsequent time average with the existing `variableScaleVelocity` remains
a separate source-time integration argument.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter TorusPeriodization
open scoped Topology ContDiff BigOperators

variable {d : ℕ}

/-- The actual continuous vector test `K_r(x,·) e_i`. -/
def spatialKernelVelocityTest (r : Ioi (0 : ℝ)) (x : Torus d) (i : Fin d) :
    C(Torus d, SpatialVector d) where
  toFun y := translatedSpatialKernelMap d r x y • EuclideanSpace.single i (1 : ℝ)
  continuous_toFun := (translatedSpatialKernelMap d r x).continuous.smul continuous_const

/-- The same spatial kernel test in the actual Euclidean-valued `L²` space. -/
def spatialKernelVelocityTestL2 (r : Ioi (0 : ℝ)) (x : Torus d) (i : Fin d) :
    VelocityL2 d :=
  ContinuousMap.toLp 2 (torusVolume d) ℝ (spatialKernelVelocityTest r x i)

private theorem spatialKernelVelocityTest_continuous (i : Fin d) :
    Continuous (fun p : Ioi (0 : ℝ) × Torus d => spatialKernelVelocityTest p.1 p.2 i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Ioi (0 : ℝ) × Torus d) × Torus d =>
    translatedSpatialKernel d (p.1.1 : ℝ) p.1.2 p.2 • EuclideanSpace.single i (1 : ℝ))
  exact (translatedSpatialKernel_positiveRadius_continuous d).smul continuous_const

/-- The actual test class depends strongly continuously on positive radius
and center. -/
theorem spatialKernelVelocityTestL2_continuous (i : Fin d) :
    Continuous (fun p : Ioi (0 : ℝ) × Torus d => spatialKernelVelocityTestL2 p.1 p.2 i) :=
  (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
    (spatialKernelVelocityTest_continuous i)

/-- The pointwise spatial smoothing, defined by genuine Hilbert pairings.
Its values lie in the actual Euclidean vector space. -/
def spatialKernelVelocity (u : VelocityL2 d) (r : Ioi (0 : ℝ)) (x : Torus d) :
    SpatialVector d :=
  WithLp.toLp 2 (fun i => inner ℝ u (spatialKernelVelocityTestL2 r x i))

/-- The spatially smoothed field is jointly continuous in the strong `L²`
input, positive radius and spatial center. -/
theorem spatialKernelVelocity_joint_continuous :
    Continuous (fun p : VelocityL2 d × (Ioi (0 : ℝ) × Torus d) =>
      spatialKernelVelocity p.1 p.2.1 p.2.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  apply continuous_pi
  intro i
  exact continuous_fst.inner ((spatialKernelVelocityTestL2_continuous i).comp continuous_snd)

private theorem inner_continuous_weak_bounded_strong
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace X] {u b : X → H} {C : ℝ}
    (hu : Continuous (fun x => toWeakSpace ℝ H (u x)))
    (hb : Continuous b) (hbound : ∀ x, ‖u x‖ ≤ C) :
    Continuous (fun x => inner ℝ (u x) (b x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun q => inner ℝ (u q) (b q)) (𝓝 x) (𝓝 (inner ℝ (u x) (b x)))
  have hfixed : Tendsto (fun q => inner ℝ (u q) (b x)) (𝓝 x)
      (𝓝 (inner ℝ (u x) (b x))) := by
    have heval : Continuous (fun z : WeakSpace ℝ H =>
        (innerSL ℝ (b x)) ((toWeakSpace ℝ H).symm z)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (b x))
    have ht := (heval.comp hu).tendsto x
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply,
      innerSL_apply_apply, real_inner_comm] using ht
  have hsmall : Tendsto (fun q => inner ℝ (u q) (b q - b x)) (𝓝 x) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun q => C * ‖b q - b x‖)
    · exact Eventually.of_forall fun q =>
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hbound q) (norm_nonneg _))
    · simpa only [sub_self, norm_zero, mul_zero] using
        (((hb.tendsto x).sub_const (b x)).norm.const_mul C)
  have heq : (fun q => inner ℝ (u q) (b x) + inner ℝ (u q) (b q - b x)) =
      (fun q => inner ℝ (u q) (b q)) := by
    funext q
    rw [inner_sub_right]
    abel
  simpa only [heq, add_zero] using hfixed.add hsmall

/-- Positive-radius smoothing turns a bounded weakly continuous family
of actual `L²` inputs into a continuous pointwise field. Radius and center
may vary continuously with the same arbitrary parameter. -/
theorem spatialKernelVelocity_continuous_of_weak_bounded
    {X : Type*} [TopologicalSpace X]
    (u : X → VelocityL2 d) (r : X → Ioi (0 : ℝ)) (x : X → Torus d)
    (hu : Continuous (fun p => toWeakSpace ℝ (VelocityL2 d) (u p)))
    (hr : Continuous r) (hx : Continuous x) (C : ℝ) (hC : ∀ p, ‖u p‖ ≤ C) :
    Continuous (fun p => spatialKernelVelocity (u p) (r p) (x p)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  apply continuous_pi
  intro i
  change Continuous (fun p : X => inner ℝ (u p)
    (spatialKernelVelocityTestL2 (r p) (x p) i))
  have hcomp := (spatialKernelVelocityTestL2_continuous (d := d) i).comp (hr.prodMk hx)
  have ht : Continuous (fun p : X => spatialKernelVelocityTestL2 (r p) (x p) i) := by
    simpa only [Function.comp_def] using hcomp
  exact inner_continuous_weak_bounded_strong (H := VelocityL2 d) (u := u)
    (b := fun p => spatialKernelVelocityTestL2 (r p) (x p) i) hu ht hC

private theorem spatialKernelVelocity_continuous (r : Ioi (0 : ℝ)) (u : VelocityL2 d) :
    Continuous (spatialKernelVelocity u r) := by
  have hp : Continuous (fun x : Torus d => (u, (r, x))) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hc := (spatialKernelVelocity_joint_continuous (d := d)).comp hp
  simpa only [Function.comp_def] using hc

/-- The same pointwise field as a continuous spatial function. -/
def spatialKernelVelocityMap (r : Ioi (0 : ℝ)) (u : VelocityL2 d) :
    C(Torus d, SpatialVector d) where
  toFun := spatialKernelVelocity u r
  continuous_toFun := by exact spatialKernelVelocity_continuous r u

/-- Joint pointwise continuity on the compact torus gives continuity in
the uniform norm of continuous representatives. -/
theorem spatialKernelVelocityMap_continuous (r : Ioi (0 : ℝ)) :
    Continuous (spatialKernelVelocityMap (d := d) r) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : VelocityL2 d × Torus d => spatialKernelVelocity p.1 r p.2)
  have hp : Continuous (fun p : VelocityL2 d × Torus d => (p.1, (r, p.2))) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hc := (spatialKernelVelocity_joint_continuous (d := d)).comp hp
  simpa only [Function.comp_def] using hc

/-- The actual `L²` class represented by the continuous kernel field. -/
def spatialKernelVelocityL2 (r : Ioi (0 : ℝ)) (u : VelocityL2 d) : VelocityL2 d :=
  ContinuousMap.toLp 2 (torusVolume d) ℝ (spatialKernelVelocityMap r u)

private theorem spatialKernelVelocityL2_continuous (r : Ioi (0 : ℝ)) :
    Continuous (spatialKernelVelocityL2 (d := d) r) :=
  (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
    (spatialKernelVelocityMap_continuous r)

private theorem inner_spatialKernelVelocityTest (r : Ioi (0 : ℝ))
    (x y : Torus d) (i : Fin d) (v : SpatialVector d) :
    inner ℝ v (spatialKernelVelocityTest r x i y) =
      translatedSpatialKernel d (r : ℝ) x y * v i := by
  change inner ℝ v
    (translatedSpatialKernel d (r : ℝ) x y • EuclideanSpace.single i (1 : ℝ)) = _
  simp [inner_smul_right, EuclideanSpace.inner_single_right]

/-- The pairing definition equals the ordinary coordinate kernel integral
for the fixed `L²` representative, with genuine coordinate integrability. -/
theorem spatialKernelVelocity_coordinate_integral (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (x : Torus d) (i : Fin d) :
    Integrable (fun y : Torus d => translatedSpatialKernel d (r : ℝ) x y * u y i)
      (torusVolume d) ∧
    spatialKernelVelocity u r x i =
      ∫ y : Torus d, translatedSpatialKernel d (r : ℝ) x y * u y i ∂torusVolume d := by
  have hi := velocity_inner_continuous_integrable u
    (spatialKernelVelocityTest r x i) (spatialKernelVelocityTest r x i).continuous
  have heq := inner_continuousFieldL2_eq_integral u
    (spatialKernelVelocityTest r x i) (spatialKernelVelocityTest r x i).continuous
  simp only [inner_spatialKernelVelocityTest] at hi heq
  exact ⟨hi, heq⟩

private def torusSpatialVelocityAverage (r : Ioi (0 : ℝ)) (u : VelocityL2 d) : VelocityL2 d :=
  ∫ y : Torus d, periodizedSpatialKernel d (r : ℝ) y • torusVelocityTranslation y u
    ∂torusVolume d

private theorem torusSpatialVelocityIntegrand_continuous
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) :
    Continuous (fun y : Torus d =>
      periodizedSpatialKernel d (r : ℝ) y • torusVelocityTranslation y u) :=
  (periodizedSpatialKernel_continuous d r.property).smul
    (torusVelocityTranslation_joint_continuous.comp (continuous_id.prodMk continuous_const))

private theorem torusSpatialVelocityIntegrand_integrable
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) :
    Integrable (fun y : Torus d =>
      periodizedSpatialKernel d (r : ℝ) y • torusVelocityTranslation y u) (torusVolume d) :=
  integrableOn_univ.mp
    ((torusSpatialVelocityIntegrand_continuous r u).continuousOn.integrableOn_compact isCompact_univ)

private theorem torusSpatialVelocityAverage_continuous (r : Ioi (0 : ℝ)) :
    Continuous (torusSpatialVelocityAverage (d := d) r) := by
  apply continuous_iff_continuousAt.mpr
  intro u₀
  have hopen : IsOpen {u : VelocityL2 d | ‖u‖ < ‖u₀‖ + 1} :=
    isOpen_lt continuous_norm continuous_const
  have hpoint : ‖u₀‖ < ‖u₀‖ + 1 := by linarith
  have hnear : ∀ᶠ u : VelocityL2 d in 𝓝 u₀, ‖u‖ < ‖u₀‖ + 1 :=
    hopen.mem_nhds hpoint
  change ContinuousAt (fun u : VelocityL2 d =>
    ∫ y : Torus d, periodizedSpatialKernel d (r : ℝ) y • torusVelocityTranslation y u
      ∂torusVolume d) u₀
  apply continuousAt_of_dominated
    (Eventually.of_forall fun u => (torusSpatialVelocityIntegrand_integrable r u).aestronglyMeasurable)
    (bound := fun y => periodizedSpatialKernel d (r : ℝ) y * (‖u₀‖ + 1))
  · filter_upwards [hnear] with u hu
    apply Eventually.of_forall
    intro y
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (periodizedSpatialKernel_nonneg d r.property y), torusVelocityTranslation_norm]
    exact mul_le_mul_of_nonneg_left hu.le (periodizedSpatialKernel_nonneg d r.property y)
  · exact (periodizedSpatialKernel_integrable d r.property).mul_const _
  · apply Eventually.of_forall
    intro y
    exact ((torusVelocityTranslation y).continuous.const_smul
      (periodizedSpatialKernel d (r : ℝ) y)).continuousAt

private def translatedContinuousField (f : C(Torus d, SpatialVector d)) (y : Torus d) :
    C(Torus d, SpatialVector d) :=
  ⟨fun x => f (y + x), f.continuous.comp (continuous_const.add continuous_id)⟩

private theorem translatedContinuousField_continuous (f : C(Torus d, SpatialVector d)) :
    Continuous (translatedContinuousField f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_fst.add continuous_snd)

private theorem torusVelocityTranslation_continuousField
    (f : C(Torus d, SpatialVector d)) (y : Torus d) :
    torusVelocityTranslation y (ContinuousMap.toLp 2 (torusVolume d) ℝ f) =
      ContinuousMap.toLp 2 (torusVolume d) ℝ (translatedContinuousField f y) := by
  apply Lp.ext
  filter_upwards [torusVelocityTranslation_coeFn_ae y (ContinuousMap.toLp 2 (torusVolume d) ℝ f),
    (measurePreserving_torusTranslate y).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℝ) f),
    ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℝ)
      (translatedContinuousField f y)] with x ht hf hg
  rw [ht, hf, hg]
  rfl

private theorem spatialKernelVelocity_continuousField_coordinate
    (r : Ioi (0 : ℝ)) (f : C(Torus d, SpatialVector d)) (x : Torus d) (i : Fin d) :
    spatialKernelVelocity (ContinuousMap.toLp 2 (torusVolume d) ℝ f) r x i =
      ∫ y : Torus d, periodizedSpatialKernel d (r : ℝ) y * f (y + x) i ∂torusVolume d := by
  rw [(spatialKernelVelocity_coordinate_integral
    (ContinuousMap.toLp 2 (torusVolume d) ℝ f) r x i).2]
  calc
    _ = ∫ y : Torus d, translatedSpatialKernel d (r : ℝ) x y * f y i ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℝ) f]
        with y hy
      rw [hy]
    _ = ∫ y : Torus d, translatedSpatialKernel d (r : ℝ) x (x + y) * f (x + y) i
        ∂torusVolume d :=
      (torus_integral_translate (fun y => translatedSpatialKernel d (r : ℝ) x y * f y i) x).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      have hsub : (x + y) - x = y := by abel
      change periodizedSpatialKernel d (r : ℝ) ((x + y) - x) * f (x + y) i =
        periodizedSpatialKernel d (r : ℝ) y * f (y + x) i
      rw [hsub, add_comm x y]

private theorem spatialKernelVelocityL2_eq_torusAverage_continuousField
    (r : Ioi (0 : ℝ)) (f : C(Torus d, SpatialVector d)) :
    spatialKernelVelocityL2 r (ContinuousMap.toLp 2 (torusVolume d) ℝ f) =
      torusSpatialVelocityAverage r (ContinuousMap.toLp 2 (torusVolume d) ℝ f) := by
  let G : Torus d → C(Torus d, SpatialVector d) := fun y =>
    periodizedSpatialKernel d (r : ℝ) y • translatedContinuousField f y
  have hG : Continuous G :=
    (periodizedSpatialKernel_continuous d r.property).smul
      (translatedContinuousField_continuous f)
  have hI : Integrable G (torusVolume d) :=
    integrableOn_univ.mp (hG.continuousOn.integrableOn_compact isCompact_univ)
  have hField : spatialKernelVelocityMap r (ContinuousMap.toLp 2 (torusVolume d) ℝ f) =
      ∫ y : Torus d, G y ∂torusVolume d := by
    apply ContinuousMap.ext
    intro x
    ext i
    have hEval : (∫ y : Torus d, G y ∂torusVolume d) x =
        ∫ y : Torus d, G y x ∂torusVolume d := ContinuousMap.integral_apply hI x
    have hCoord := (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).integral_comp_comm
      ((ContinuousMap.evalCLM ℝ x).integrable_comp hI)
    change spatialKernelVelocity (ContinuousMap.toLp 2 (torusVolume d) ℝ f) r x i = _
    rw [hEval]
    change _ = (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ)
      (∫ y : Torus d, G y x ∂torusVolume d)
    calc
      _ = ∫ y : Torus d, G y x i ∂torusVolume d :=
        spatialKernelVelocity_continuousField_coordinate r f x i
      _ = (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ)
          (∫ y : Torus d, G y x ∂torusVolume d) := hCoord
  unfold spatialKernelVelocityL2 torusSpatialVelocityAverage
  rw [hField, ← (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).integral_comp_comm hI]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change ContinuousMap.toLp 2 (torusVolume d) ℝ
    (periodizedSpatialKernel d (r : ℝ) y • translatedContinuousField f y) = _
  rw [map_smul, ← torusVelocityTranslation_continuousField f y]

private theorem spatialKernelVelocityL2_eq_torusAverage
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) :
    spatialKernelVelocityL2 r u = torusSpatialVelocityAverage r u := by
  have hd : DenseRange (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ) :=
    ContinuousMap.toLp_denseRange (SpatialVector d) (torusVolume d) ℝ (by norm_num)
  apply hd.induction_on
    (p := fun w : VelocityL2 d => spatialKernelVelocityL2 r w = torusSpatialVelocityAverage r w) u
  · exact isClosed_eq (spatialKernelVelocityL2_continuous r)
      (torusSpatialVelocityAverage_continuous r)
  · intro f
    exact spatialKernelVelocityL2_eq_torusAverage_continuousField r f

/-- The exact spatial integrand used by the source translation average. -/
def spatialTranslationIntegrand (r : ℝ) (u : VelocityL2 d) (z : SpatialVector d) : VelocityL2 d :=
  (smoothingSpatialBump d).normed volume z •
    torusVelocityTranslation (torusProjection d (r • z)) u

/-- The actual Bochner average of `L²` translations against the fixed
normalized spatial bump. -/
def spatialTranslationAverage (r : ℝ) (u : VelocityL2 d) : VelocityL2 d :=
  ∫ z : SpatialVector d, spatialTranslationIntegrand r u z

private theorem spatialTranslationIntegrand_continuous (r : ℝ) (u : VelocityL2 d) :
    Continuous (spatialTranslationIntegrand r u) := by
  have hb : ContDiff ℝ ∞ ((smoothingSpatialBump d).normed
      (volume : Measure (SpatialVector d))) := (smoothingSpatialBump d).contDiff_normed
  have hp : Continuous (fun z : SpatialVector d => (r • z, u)) :=
    (continuous_id.const_smul r).prodMk continuous_const
  have hcomp := (torusVelocityTranslation_spatial_joint_continuous (d := d)).comp hp
  have ht : Continuous (fun z : SpatialVector d =>
      torusVelocityTranslation (torusProjection d (r • z)) u) := by
    simpa only [Function.comp_def] using hcomp
  unfold spatialTranslationIntegrand
  exact hb.continuous.smul ht

/-- Strong continuity of torus translations and the compact bump prove
genuine Bochner integrability before any averaging identity is used. -/
theorem spatialTranslationIntegrand_integrable (r : ℝ) (u : VelocityL2 d) :
    Integrable (spatialTranslationIntegrand r u) (volume : Measure (SpatialVector d)) := by
  have hm : AEStronglyMeasurable (spatialTranslationIntegrand r u)
      (volume : Measure (SpatialVector d)) :=
    (spatialTranslationIntegrand_continuous r u).aestronglyMeasurable
  refine ((smoothingSpatialBump d).integrable_normed.mul_const ‖u‖).mono' hm ?_
  apply Eventually.of_forall
  intro z
  simp only [spatialTranslationIntegrand, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ((smoothingSpatialBump d).nonneg_normed z), torusVelocityTranslation_norm, le_refl]

/-- Every fixed Hilbert pairing commutes with the genuine spatial average. -/
theorem spatialTranslationAverage_inner (r : ℝ) (u g : VelocityL2 d) :
    inner ℝ g (spatialTranslationAverage r u) =
      ∫ z : SpatialVector d, (smoothingSpatialBump d).normed volume z *
        inner ℝ g (torusVelocityTranslation (torusProjection d (r • z)) u) := by
  have hi := spatialTranslationIntegrand_integrable r u
  have heq := (innerSL ℝ g).integral_comp_comm hi
  simpa only [spatialTranslationAverage, spatialTranslationIntegrand,
    innerSL_apply_apply, inner_smul_right] using heq.symm

/-- Spatial averaging contracts the actual Euclidean-valued `L²` norm. -/
theorem spatialTranslationAverage_norm_le (r : ℝ) (u : VelocityL2 d) :
    ‖spatialTranslationAverage r u‖ ≤ ‖u‖ := by
  unfold spatialTranslationAverage
  calc
    _ ≤ ∫ z : SpatialVector d, ‖spatialTranslationIntegrand r u z‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ z : SpatialVector d, (smoothingSpatialBump d).normed volume z * ‖u‖ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      simp only [spatialTranslationIntegrand, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ((smoothingSpatialBump d).nonneg_normed z), torusVelocityTranslation_norm]
    _ = ‖u‖ := by rw [integral_mul_const, (smoothingSpatialBump d).integral_normed, one_mul]

private def scaledSpatialVelocityIntegrand (r : Ioi (0 : ℝ)) (u : VelocityL2 d)
    (z : SpatialVector d) : VelocityL2 d :=
  scaledSpatialKernel d (r : ℝ) z • torusVelocityTranslation (torusProjection d z) u

private theorem scaledSpatialVelocityIntegrand_continuous
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) :
    Continuous (scaledSpatialVelocityIntegrand r u) :=
  (scaledSpatialKernel_contDiff d (r : ℝ)).continuous.smul
    (torusVelocityTranslation_spatial_joint_continuous.comp
      (continuous_id.prodMk continuous_const))

private theorem scaledSpatialVelocityIntegrand_hasCompactSupport
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) :
    HasCompactSupport (scaledSpatialVelocityIntegrand r u) :=
  (scaledSpatialKernel_hasCompactSupport d r.property).smul_right

private theorem periodize_scaledSpatialVelocityIntegrand
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) (y : Torus d) :
    periodize (scaledSpatialVelocityIntegrand r u) y =
      periodizedSpatialKernel d (r : ℝ) y • torusVelocityTranslation y u := by
  change (∑ᶠ n : Fin d → ℤ,
      scaledSpatialKernel d (r : ℝ) (torusRepresentative y + integerShift d n) •
        torusVelocityTranslation (torusProjection d (torusRepresentative y + integerShift d n)) u) =
    (∑ᶠ n : Fin d → ℤ,
      scaledSpatialKernel d (r : ℝ) (torusRepresentative y + integerShift d n)) •
        torusVelocityTranslation y u
  simp only [map_add, torusProjection_representative, torusProjection_integerShift, add_zero]
  exact (finsum_smul'
    (periodicSum_hasFiniteSupport (scaledSpatialKernel_hasCompactSupport d r.property)
      (torusRepresentative y)) (torusVelocityTranslation y u)).symm

private theorem integral_scaledSpatialVelocityIntegrand
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) :
    (∫ z : SpatialVector d, scaledSpatialVelocityIntegrand r u z) =
      spatialTranslationAverage (r : ℝ) u := by
  have hd : Module.finrank ℝ (SpatialVector d) = d := finrank_euclideanSpace_fin
  calc
    _ = ((r : ℝ) ^ d)⁻¹ •
        ∫ z : SpatialVector d, spatialTranslationIntegrand (r : ℝ) u ((r : ℝ)⁻¹ • z) := by
      rw [← integral_smul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      simp only [scaledSpatialVelocityIntegrand, scaledSpatialKernel, spatialTranslationIntegrand,
        smul_smul, mul_inv_cancel₀ r.property.ne', one_smul]
    _ = ((r : ℝ) ^ d)⁻¹ •
        (((r : ℝ) ^ d) • ∫ z : SpatialVector d, spatialTranslationIntegrand (r : ℝ) u z) := by
      rw [Measure.integral_comp_inv_smul_of_nonneg
        (volume : Measure (SpatialVector d)) (spatialTranslationIntegrand (r : ℝ) u) r.property.le,
        hd]
    _ = spatialTranslationAverage (r : ℝ) u := by
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero d r.property.ne'), one_smul]
      rfl

/-- Full-lattice periodization and the Euclidean Haar Jacobian identify
the continuous kernel representative with the actual Bochner translation
average, for every positive radius and every ambient `L²` velocity. -/
theorem spatialKernelVelocityL2_eq_translationAverage
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) :
    spatialKernelVelocityL2 r u = spatialTranslationAverage (r : ℝ) u := by
  rw [spatialKernelVelocityL2_eq_torusAverage]
  calc
    _ = ∫ y : Torus d, periodize (scaledSpatialVelocityIntegrand r u) y ∂torusVolume d := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => (periodize_scaledSpatialVelocityIntegrand r u y).symm)
    _ = ∫ z : SpatialVector d, scaledSpatialVelocityIntegrand r u z :=
      PeriodizationIntegral.integral_periodize_eq_of_continuous
        (scaledSpatialVelocityIntegrand_continuous r u)
        (scaledSpatialVelocityIntegrand_hasCompactSupport r u)
    _ = spatialTranslationAverage (r : ℝ) u := integral_scaledSpatialVelocityIntegrand r u

/-- The pointwise continuous kernel field is an a.e. representative of the
same actual Bochner average. No joint pointwise representative is assumed. -/
theorem spatialTranslationAverage_coeFn_ae (r : Ioi (0 : ℝ)) (u : VelocityL2 d) :
    (spatialTranslationAverage (r : ℝ) u : Torus d → SpatialVector d) =ᵐ[torusVolume d]
      spatialKernelVelocity u r := by
  rw [← spatialKernelVelocityL2_eq_translationAverage]
  exact ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℝ)
    (spatialKernelVelocityMap r u)

end AdmissibleEuler

module

public import AdmissibleEuler.SpatialVelocityCorrection
public import AdmissibleEuler.TorusL2Translation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The correction as the actual Euclidean translation average

For each coordinate i, the actual Bochner average is
`∫ z, β(z) z_i • T_(rz) u`. Its continuous torus representative is the
Hilbert pairing against the i-th component of the same full-lattice
vector kernel Γ. Continuous spatial fields establish the identity first;
density then extends it to every actual ambient L² class. The full-lattice
periodization integral and the Euclidean Haar scaling Jacobian identify
this torus average with the stated Euclidean average for every r > 0.

Taking the i,j and j,i coordinates gives exactly the already constructed
symmetric matrix correction. The equality is between genuine L² classes
and their a.e. continuous representative; it does not select a jointly
measurable representative of any source time path.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter TorusPeriodization
open scoped Topology ContDiff BigOperators

variable {d : ℕ}

private def weightedVelocityTest (r : Ioi (0 : ℝ)) (x : Torus d) (i j : Fin d) :
    C(Torus d, SpatialVector d) where
  toFun y := translatedWeightedSpatialKernel d (r : ℝ) x y i •
    EuclideanSpace.single j (1 : ℝ)
  continuous_toFun :=
    ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous.comp
      (translatedWeightedSpatialKernelMap d r x).continuous).smul continuous_const

private def weightedVelocityTestL2 (r : Ioi (0 : ℝ)) (x : Torus d) (i j : Fin d) :
    VelocityL2 d :=
  ContinuousMap.toLp 2 (torusVolume d) ℝ (weightedVelocityTest r x i j)

private theorem weightedVelocityTest_continuous (i j : Fin d) :
    Continuous (fun p : Ioi (0 : ℝ) × Torus d => weightedVelocityTest p.1 p.2 i j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hi : Continuous (fun p : (Ioi (0 : ℝ) × Torus d) × Torus d =>
      translatedWeightedSpatialKernel d (p.1.1 : ℝ) p.1.2 p.2 i) :=
    (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous.comp
      (translatedWeightedSpatialKernel_positiveRadius_continuous d)
  exact hi.smul continuous_const

private theorem weightedVelocityTestL2_continuous (i j : Fin d) :
    Continuous (fun p : Ioi (0 : ℝ) × Torus d => weightedVelocityTestL2 p.1 p.2 i j) :=
  (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
    (weightedVelocityTest_continuous i j)

private def weightedVelocityField (u : VelocityL2 d) (r : Ioi (0 : ℝ))
    (i : Fin d) (x : Torus d) : SpatialVector d :=
  WithLp.toLp 2 (fun j => inner ℝ u (weightedVelocityTestL2 r x i j))

private theorem weightedVelocityField_joint_continuous (i : Fin d) :
    Continuous (fun p : VelocityL2 d × (Ioi (0 : ℝ) × Torus d) =>
      weightedVelocityField p.1 p.2.1 i p.2.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  apply continuous_pi
  intro j
  exact continuous_fst.inner
    ((weightedVelocityTestL2_continuous i j).comp continuous_snd)

private theorem weightedVelocityField_continuous (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (i : Fin d) : Continuous (weightedVelocityField u r i) := by
  have hp : Continuous (fun x : Torus d => (u, (r, x))) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hcomp := (weightedVelocityField_joint_continuous (d := d) i).comp hp
  simpa only [Function.comp_def] using hcomp

private def weightedVelocityMap (r : Ioi (0 : ℝ)) (i : Fin d) (u : VelocityL2 d) :
    C(Torus d, SpatialVector d) where
  toFun := weightedVelocityField u r i
  continuous_toFun := weightedVelocityField_continuous u r i

private theorem weightedVelocityMap_continuous (r : Ioi (0 : ℝ)) (i : Fin d) :
    Continuous (weightedVelocityMap (d := d) r i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : VelocityL2 d × Torus d => weightedVelocityField p.1 r i p.2)
  have hp : Continuous (fun p : VelocityL2 d × Torus d => (p.1, (r, p.2))) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hcomp := (weightedVelocityField_joint_continuous (d := d) i).comp hp
  simpa only [Function.comp_def] using hcomp

private def weightedVelocityL2 (r : Ioi (0 : ℝ)) (i : Fin d) (u : VelocityL2 d) : VelocityL2 d :=
  ContinuousMap.toLp 2 (torusVolume d) ℝ (weightedVelocityMap r i u)

private theorem weightedVelocityL2_continuous (r : Ioi (0 : ℝ)) (i : Fin d) :
    Continuous (weightedVelocityL2 (d := d) r i) :=
  (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
    (weightedVelocityMap_continuous r i)

private theorem inner_weightedVelocityTest (r : Ioi (0 : ℝ))
    (x y : Torus d) (i j : Fin d) (v : SpatialVector d) :
    inner ℝ v (weightedVelocityTest r x i j y) =
      translatedWeightedSpatialKernel d (r : ℝ) x y i * v j := by
  change inner ℝ v
    (translatedWeightedSpatialKernel d (r : ℝ) x y i • EuclideanSpace.single j (1 : ℝ)) = _
  simp [inner_smul_right, EuclideanSpace.inner_single_right]

private theorem weightedVelocityField_coordinate_integral (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (x : Torus d) (i j : Fin d) :
    weightedVelocityField u r i x j =
      ∫ y : Torus d, translatedWeightedSpatialKernel d (r : ℝ) x y i * u y j ∂torusVolume d := by
  have heq := inner_continuousFieldL2_eq_integral u
    (weightedVelocityTest r x i j) (weightedVelocityTest r x i j).continuous
  simp only [inner_weightedVelocityTest] at heq
  exact heq

private theorem periodicCoordinate_continuous (r : Ioi (0 : ℝ)) (i : Fin d) :
    Continuous (fun y : Torus d => periodizedWeightedSpatialKernel d (r : ℝ) y i) :=
  (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous.comp
    ((periodizedWeightedSpatialKernel_positiveRadius_continuous d).comp
      (continuous_const.prodMk continuous_id))

private def torusWeightedAverage (r : Ioi (0 : ℝ)) (i : Fin d) (u : VelocityL2 d) : VelocityL2 d :=
  ∫ y : Torus d, periodizedWeightedSpatialKernel d (r : ℝ) y i • torusVelocityTranslation y u
    ∂torusVolume d

private theorem torusWeightedIntegrand_continuous
    (r : Ioi (0 : ℝ)) (i : Fin d) (u : VelocityL2 d) :
    Continuous (fun y : Torus d =>
      periodizedWeightedSpatialKernel d (r : ℝ) y i • torusVelocityTranslation y u) :=
  (periodicCoordinate_continuous r i).smul
    ((torusVelocityTranslation_joint_continuous (d := d)).comp
      (continuous_id.prodMk continuous_const))

private theorem torusWeightedIntegrand_integrable
    (r : Ioi (0 : ℝ)) (i : Fin d) (u : VelocityL2 d) :
    Integrable (fun y : Torus d =>
      periodizedWeightedSpatialKernel d (r : ℝ) y i • torusVelocityTranslation y u)
      (torusVolume d) :=
  integrableOn_univ.mp
    ((torusWeightedIntegrand_continuous r i u).continuousOn.integrableOn_compact isCompact_univ)

private theorem torusWeightedAverage_continuous (r : Ioi (0 : ℝ)) (i : Fin d) :
    Continuous (torusWeightedAverage (d := d) r i) := by
  apply continuous_iff_continuousAt.mpr
  intro u₀
  have hopen : IsOpen {u : VelocityL2 d | ‖u‖ < ‖u₀‖ + 1} :=
    isOpen_lt continuous_norm continuous_const
  have hpoint : ‖u₀‖ < ‖u₀‖ + 1 := by linarith
  have hnear : ∀ᶠ u : VelocityL2 d in 𝓝 u₀, ‖u‖ < ‖u₀‖ + 1 := hopen.mem_nhds hpoint
  change ContinuousAt (fun u : VelocityL2 d =>
    ∫ y : Torus d, periodizedWeightedSpatialKernel d (r : ℝ) y i • torusVelocityTranslation y u
      ∂torusVolume d) u₀
  apply continuousAt_of_dominated
    (Eventually.of_forall fun u => (torusWeightedIntegrand_integrable r i u).aestronglyMeasurable)
    (bound := fun y => ‖periodizedWeightedSpatialKernel d (r : ℝ) y i‖ * (‖u₀‖ + 1))
  · filter_upwards [hnear] with u hu
    apply Eventually.of_forall
    intro y
    rw [norm_smul, torusVelocityTranslation_norm]
    exact mul_le_mul_of_nonneg_left hu.le (norm_nonneg _)
  · have hi : Integrable (fun y : Torus d =>
        periodizedWeightedSpatialKernel d (r : ℝ) y i) (torusVolume d) :=
      integrableOn_univ.mp
        ((periodicCoordinate_continuous r i).continuousOn.integrableOn_compact isCompact_univ)
    exact hi.norm.mul_const _
  · apply Eventually.of_forall
    intro y
    exact ((torusVelocityTranslation y).continuous.const_smul
      (periodizedWeightedSpatialKernel d (r : ℝ) y i)).continuousAt

private def translatedField (f : C(Torus d, SpatialVector d)) (y : Torus d) :
    C(Torus d, SpatialVector d) :=
  ⟨fun x => f (y + x), f.continuous.comp (continuous_const.add continuous_id)⟩

private theorem translatedField_continuous (f : C(Torus d, SpatialVector d)) :
    Continuous (translatedField f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_fst.add continuous_snd)

private theorem translation_continuousField (f : C(Torus d, SpatialVector d)) (y : Torus d) :
    torusVelocityTranslation y (ContinuousMap.toLp 2 (torusVolume d) ℝ f) =
      ContinuousMap.toLp 2 (torusVolume d) ℝ (translatedField f y) := by
  apply Lp.ext
  filter_upwards [torusVelocityTranslation_coeFn_ae y (ContinuousMap.toLp 2 (torusVolume d) ℝ f),
    (measurePreserving_torusTranslate y).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℝ) f),
    ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℝ)
      (translatedField f y)] with x ht hf hg
  rw [ht, hf, hg]
  rfl

private theorem weightedVelocity_continuousField_coordinate (r : Ioi (0 : ℝ))
    (f : C(Torus d, SpatialVector d)) (x : Torus d) (i j : Fin d) :
    weightedVelocityField (ContinuousMap.toLp 2 (torusVolume d) ℝ f) r i x j =
      ∫ y : Torus d, periodizedWeightedSpatialKernel d (r : ℝ) y i * f (y + x) j
        ∂torusVolume d := by
  rw [weightedVelocityField_coordinate_integral]
  calc
    _ = ∫ y : Torus d, translatedWeightedSpatialKernel d (r : ℝ) x y i * f y j
        ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℝ) f]
        with y hy
      rw [hy]
    _ = ∫ y : Torus d, translatedWeightedSpatialKernel d (r : ℝ) x (x + y) i * f (x + y) j
        ∂torusVolume d :=
      (torus_integral_translate
        (fun y => translatedWeightedSpatialKernel d (r : ℝ) x y i * f y j) x).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      have hsub : (x + y) - x = y := by abel
      change periodizedWeightedSpatialKernel d (r : ℝ) ((x + y) - x) i * f (x + y) j =
        periodizedWeightedSpatialKernel d (r : ℝ) y i * f (y + x) j
      rw [hsub, add_comm x y]

private theorem weightedVelocityL2_eq_torusAverage_continuousField
    (r : Ioi (0 : ℝ)) (i : Fin d) (f : C(Torus d, SpatialVector d)) :
    weightedVelocityL2 r i (ContinuousMap.toLp 2 (torusVolume d) ℝ f) =
      torusWeightedAverage r i (ContinuousMap.toLp 2 (torusVolume d) ℝ f) := by
  let G : Torus d → C(Torus d, SpatialVector d) := fun y =>
    periodizedWeightedSpatialKernel d (r : ℝ) y i • translatedField f y
  have hG : Continuous G :=
    (periodicCoordinate_continuous r i).smul (translatedField_continuous f)
  have hI : Integrable G (torusVolume d) :=
    integrableOn_univ.mp (hG.continuousOn.integrableOn_compact isCompact_univ)
  have hField : weightedVelocityMap r i (ContinuousMap.toLp 2 (torusVolume d) ℝ f) =
      ∫ y : Torus d, G y ∂torusVolume d := by
    apply ContinuousMap.ext
    intro x
    ext j
    have hEval : (∫ y : Torus d, G y ∂torusVolume d) x =
        ∫ y : Torus d, G y x ∂torusVolume d := ContinuousMap.integral_apply hI x
    have hCoord := (EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ).integral_comp_comm
      ((ContinuousMap.evalCLM ℝ x).integrable_comp hI)
    change weightedVelocityField (ContinuousMap.toLp 2 (torusVolume d) ℝ f) r i x j = _
    rw [hEval]
    change _ = (EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ)
      (∫ y : Torus d, G y x ∂torusVolume d)
    calc
      _ = ∫ y : Torus d, periodizedWeightedSpatialKernel d (r : ℝ) y i * f (y + x) j
          ∂torusVolume d := weightedVelocity_continuousField_coordinate r f x i j
      _ = ∫ y : Torus d, (EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ) (G y x)
          ∂torusVolume d := rfl
      _ = _ := hCoord
  unfold weightedVelocityL2 torusWeightedAverage
  rw [hField, ← (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).integral_comp_comm hI]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change ContinuousMap.toLp 2 (torusVolume d) ℝ
    (periodizedWeightedSpatialKernel d (r : ℝ) y i • translatedField f y) = _
  rw [map_smul, ← translation_continuousField f y]

private theorem weightedVelocityL2_eq_torusAverage
    (r : Ioi (0 : ℝ)) (i : Fin d) (u : VelocityL2 d) :
    weightedVelocityL2 r i u = torusWeightedAverage r i u := by
  have hd : DenseRange (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ) :=
    ContinuousMap.toLp_denseRange (SpatialVector d) (torusVolume d) ℝ (by norm_num)
  apply hd.induction_on
    (p := fun w : VelocityL2 d => weightedVelocityL2 r i w = torusWeightedAverage r i w) u
  · exact isClosed_eq (weightedVelocityL2_continuous r i) (torusWeightedAverage_continuous r i)
  · intro f
    exact weightedVelocityL2_eq_torusAverage_continuousField r i f

/-- The literal spatial correction integrand, retaining the original
Euclidean coordinate z_i in the genuine L²-valued translation. -/
def weightedSpatialTranslationIntegrand (r : ℝ) (u : VelocityL2 d) (i : Fin d)
    (z : SpatialVector d) : VelocityL2 d :=
  ((smoothingSpatialBump d).normed volume z * z i) •
    torusVelocityTranslation (torusProjection d (r • z)) u

/-- The actual L²-valued Euclidean average for one coordinate of the
source tensor correction. -/
def weightedSpatialTranslationAverage (r : ℝ) (u : VelocityL2 d) (i : Fin d) : VelocityL2 d :=
  ∫ z : SpatialVector d, weightedSpatialTranslationIntegrand r u i z

private theorem spatialBump_coordinate_hasCompactSupport (i : Fin d) :
    HasCompactSupport (fun z : SpatialVector d => (smoothingSpatialBump d).normed volume z * z i) := by
  have hb : HasCompactSupport ((smoothingSpatialBump d).normed
      (volume : Measure (SpatialVector d))) := by
    change IsCompact (tsupport ((smoothingSpatialBump d).normed volume))
    rw [(smoothingSpatialBump d).tsupport_normed_eq]
    exact isCompact_closedBall _ _
  exact hb.mul_right

private theorem weightedSpatialTranslationIntegrand_continuous
    (r : ℝ) (u : VelocityL2 d) (i : Fin d) :
    Continuous (weightedSpatialTranslationIntegrand r u i) := by
  have hb : ContDiff ℝ ∞ ((smoothingSpatialBump d).normed
      (volume : Measure (SpatialVector d))) := (smoothingSpatialBump d).contDiff_normed
  have hp : Continuous (fun z : SpatialVector d => (r • z, u)) :=
    (continuous_id.const_smul r).prodMk continuous_const
  have hcomp := (torusVelocityTranslation_spatial_joint_continuous (d := d)).comp hp
  have ht : Continuous (fun z : SpatialVector d =>
      torusVelocityTranslation (torusProjection d (r • z)) u) := by
    simpa only [Function.comp_def] using hcomp
  have hc : Continuous (fun z : SpatialVector d =>
      (smoothingSpatialBump d).normed volume z * z i) :=
    hb.continuous.mul (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous
  have hsmul := hc.smul ht
  change Continuous (fun z : SpatialVector d =>
    ((smoothingSpatialBump d).normed volume z * z i) •
      torusVelocityTranslation (torusProjection d (r • z)) u)
  exact hsmul

/-- The source weighted translation average is genuinely Bochner integrable
for every real spatial scale, from compact support and strong translations. -/
theorem weightedSpatialTranslationIntegrand_integrable
    (r : ℝ) (u : VelocityL2 d) (i : Fin d) :
    Integrable (weightedSpatialTranslationIntegrand r u i) (volume : Measure (SpatialVector d)) :=
  (weightedSpatialTranslationIntegrand_continuous r u i).integrable_of_hasCompactSupport
    (spatialBump_coordinate_hasCompactSupport i).smul_right

/-- Every fixed Hilbert pairing commutes with the actual weighted translation average. -/
theorem weightedSpatialTranslationAverage_inner (r : ℝ) (u g : VelocityL2 d) (i : Fin d) :
    inner ℝ g (weightedSpatialTranslationAverage r u i) =
      ∫ z : SpatialVector d, ((smoothingSpatialBump d).normed volume z * z i) *
        inner ℝ g (torusVelocityTranslation (torusProjection d (r • z)) u) := by
  have heq := (innerSL ℝ g).integral_comp_comm (weightedSpatialTranslationIntegrand_integrable r u i)
  simpa only [weightedSpatialTranslationAverage, weightedSpatialTranslationIntegrand,
    innerSL_apply_apply, inner_smul_right] using heq.symm

private def scaledWeightedIntegrand (r : Ioi (0 : ℝ)) (u : VelocityL2 d)
    (i : Fin d) (q : SpatialVector d) : VelocityL2 d :=
  weightedSpatialKernel d (r : ℝ) q i • torusVelocityTranslation (torusProjection d q) u

private theorem weightedKernel_coordinate_hasCompactSupport (r : Ioi (0 : ℝ)) (i : Fin d) :
    HasCompactSupport (fun q : SpatialVector d => weightedSpatialKernel d (r : ℝ) q i) := by
  apply (weightedSpatialKernel_hasCompactSupport d r.property).mono
  intro q hq hz
  apply hq
  change weightedSpatialKernel d (r : ℝ) q = 0 at hz
  exact congrArg (fun z : SpatialVector d => z i) hz

private theorem scaledWeightedIntegrand_continuous
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) (i : Fin d) :
    Continuous (scaledWeightedIntegrand r u i) := by
  have hk : Continuous (fun q : SpatialVector d => weightedSpatialKernel d (r : ℝ) q i) :=
    (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous.comp
      (weightedSpatialKernel_contDiff d (r : ℝ)).continuous
  have hp : Continuous (fun q : SpatialVector d => (q, u)) :=
    continuous_id.prodMk continuous_const
  exact hk.smul ((torusVelocityTranslation_spatial_joint_continuous (d := d)).comp hp)

private theorem scaledWeightedIntegrand_hasCompactSupport
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) (i : Fin d) :
    HasCompactSupport (scaledWeightedIntegrand r u i) :=
  (weightedKernel_coordinate_hasCompactSupport r i).smul_right

private theorem periodize_scaledWeightedIntegrand
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) (i : Fin d) (y : Torus d) :
    periodize (scaledWeightedIntegrand r u i) y =
      periodizedWeightedSpatialKernel d (r : ℝ) y i • torusVelocityTranslation y u := by
  have hcoord : periodizedWeightedSpatialKernel d (r : ℝ) y i =
      ∑ᶠ n : Fin d → ℤ,
        weightedSpatialKernel d (r : ℝ) (torusRepresentative y + integerShift d n) i :=
    (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).toAddMonoidHom.map_finsum
      (periodicSum_hasFiniteSupport (weightedSpatialKernel_hasCompactSupport d r.property)
        (torusRepresentative y))
  rw [hcoord]
  change (∑ᶠ n : Fin d → ℤ,
      weightedSpatialKernel d (r : ℝ) (torusRepresentative y + integerShift d n) i •
        torusVelocityTranslation (torusProjection d (torusRepresentative y + integerShift d n)) u) = _
  simp only [map_add, torusProjection_representative, torusProjection_integerShift, add_zero]
  exact (finsum_smul'
    (periodicSum_hasFiniteSupport (weightedKernel_coordinate_hasCompactSupport r i)
      (torusRepresentative y)) (torusVelocityTranslation y u)).symm

private theorem integral_scaledWeightedIntegrand
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) (i : Fin d) :
    (∫ q : SpatialVector d, scaledWeightedIntegrand r u i q) =
      weightedSpatialTranslationAverage (r : ℝ) u i := by
  have hd : Module.finrank ℝ (SpatialVector d) = d := finrank_euclideanSpace_fin
  calc
    _ = ((r : ℝ) ^ d)⁻¹ •
        ∫ q : SpatialVector d, weightedSpatialTranslationIntegrand (r : ℝ) u i ((r : ℝ)⁻¹ • q) := by
      rw [← integral_smul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro q
      have hscale : (r : ℝ) • ((r : ℝ)⁻¹ • q) = q := by
        rw [smul_smul, mul_inv_cancel₀ r.property.ne', one_smul]
      change (((r : ℝ) ^ d)⁻¹ * (smoothingSpatialBump d).normed volume ((r : ℝ)⁻¹ • q) *
        (((r : ℝ)⁻¹ • q) i)) • torusVelocityTranslation (torusProjection d q) u =
        ((r : ℝ) ^ d)⁻¹ •
          (((smoothingSpatialBump d).normed volume ((r : ℝ)⁻¹ • q) * (((r : ℝ)⁻¹ • q) i)) •
            torusVelocityTranslation (torusProjection d ((r : ℝ) • ((r : ℝ)⁻¹ • q))) u)
      rw [hscale, smul_smul]
      congr 1
      ring
    _ = ((r : ℝ) ^ d)⁻¹ •
        (((r : ℝ) ^ d) • ∫ q : SpatialVector d, weightedSpatialTranslationIntegrand (r : ℝ) u i q) := by
      rw [Measure.integral_comp_inv_smul_of_nonneg
        (volume : Measure (SpatialVector d)) (weightedSpatialTranslationIntegrand (r : ℝ) u i)
        r.property.le, hd]
    _ = weightedSpatialTranslationAverage (r : ℝ) u i := by
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero d r.property.ne'), one_smul]
      rfl

private theorem weightedVelocityL2_eq_translationAverage
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) (i : Fin d) :
    weightedVelocityL2 r i u = weightedSpatialTranslationAverage (r : ℝ) u i := by
  rw [weightedVelocityL2_eq_torusAverage]
  calc
    _ = ∫ y : Torus d, periodize (scaledWeightedIntegrand r u i) y ∂torusVolume d := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => (periodize_scaledWeightedIntegrand r u i y).symm)
    _ = ∫ q : SpatialVector d, scaledWeightedIntegrand r u i q :=
      PeriodizationIntegral.integral_periodize_eq_of_continuous
        (scaledWeightedIntegrand_continuous r u i)
        (scaledWeightedIntegrand_hasCompactSupport r u i)
    _ = weightedSpatialTranslationAverage (r : ℝ) u i := integral_scaledWeightedIntegrand r u i

private theorem correction_eq_weightedVelocityField (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (x : Torus d) (i j : Fin d) :
    spatialVelocityCorrection u r x i j =
      weightedVelocityField u r i x j + weightedVelocityField u r j x i := by
  have ht : spatialVelocityCorrectionTest r x i j =
      weightedVelocityTest r x i j + weightedVelocityTest r x j i := by
    apply ContinuousMap.ext
    intro y
    rfl
  change inner ℝ u (ContinuousMap.toLp 2 (torusVolume d) ℝ
      (spatialVelocityCorrectionTest r x i j)) =
    inner ℝ u (ContinuousMap.toLp 2 (torusVolume d) ℝ (weightedVelocityTest r x i j)) +
      inner ℝ u (ContinuousMap.toLp 2 (torusVolume d) ℝ (weightedVelocityTest r x j i))
  rw [ht, map_add, inner_add_right]

/-- The actual symmetric correction is the a.e. continuous representative
of the genuine Euclidean averages of `β(z)(z⊗T_(rz)u + T_(rz)u⊗z)`.
Every positive radius is allowed, and all participating Bochner integrals
have genuine integrability established above. -/
theorem spatialVelocityCorrection_eq_translationAverage_ae
    (r : Ioi (0 : ℝ)) (u : VelocityL2 d) (i j : Fin d) :
    (fun x : Torus d => spatialVelocityCorrection u r x i j) =ᵐ[torusVolume d]
      (fun x : Torus d => (weightedSpatialTranslationAverage (r : ℝ) u i) x j +
        (weightedSpatialTranslationAverage (r : ℝ) u j) x i) := by
  have hi : (weightedSpatialTranslationAverage (r : ℝ) u i : Torus d → SpatialVector d)
      =ᵐ[torusVolume d] weightedVelocityField u r i := by
    rw [← weightedVelocityL2_eq_translationAverage]
    exact ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℝ)
      (weightedVelocityMap r i u)
  have hj : (weightedSpatialTranslationAverage (r : ℝ) u j : Torus d → SpatialVector d)
      =ᵐ[torusVolume d] weightedVelocityField u r j := by
    rw [← weightedVelocityL2_eq_translationAverage]
    exact ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℝ)
      (weightedVelocityMap r j u)
  filter_upwards [hi, hj] with x hxi hxj
  rw [hxi, hxj, correction_eq_weightedVelocityField]

end AdmissibleEuler

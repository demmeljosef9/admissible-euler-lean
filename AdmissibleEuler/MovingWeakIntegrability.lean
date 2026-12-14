module

public import AdmissibleEuler.MovingSubsolutionEquation
public import AdmissibleEuler.VariableScaleMoment
public import AdmissibleEuler.VariableScaleVelocityJensen
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Genuine joint integrability of the moving weak equation

The smoothing parameters use the actual probability measure κ(τ,z)dτdz.
For κ-a.e. parameter, 0 < τ < 1 and the affine time slope 1+hτ is positive.
The pinned product quasi-measure-preservation theorem therefore transfers
source a.e. measurability and variation bounds to the actual joint map
`(t,τ,z) ↦ a + (1+hτ)(t-a)`.

The velocity is the original translated L² class. Each spatial integral
is represented by its actual Hilbert pairing against a continuous test.
Moment terms retain the original finite signed measures, tested under the
inverse spatial translation. Compactness of the fixed kernel support and
the smooth test's finite time window gives a genuine constant majorant on
that window; the integrands vanish beyond it. The source energy and entry
variation bounds supply the remaining factors in that majorant.

The resulting individual term integrability justifies Fubini before the
actual fixed-parameter weak equations are averaged. The exact activation
trace remains the original v(a), with no density assumption on the moment
or joint pointwise representative chosen for the velocity path.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.MovingWeakIntegrability

open MeasureTheory Set Filter MovingSubsolutionEquation
open scoped Topology BigOperators

variable {d : ℕ}

private abbrev SampleDomain (d : ℕ) := ℝ × (ℝ × SpatialVector d)

private def sourceTime (a h : ℝ) (q : SampleDomain d) : ℝ :=
  affineTimeChange a (1 + h * q.2.1) q.1

private def spatialShift (a h : ℝ) (q : SampleDomain d) : Torus d :=
  torusProjection d ((q.1 - a) • (h • q.2.2))

private theorem sourceTime_continuous (a h : ℝ) :
    Continuous (sourceTime (d := d) a h) := by
  change Continuous (fun q : SampleDomain d => a + (1 + h * q.2.1) * (q.1 - a))
  exact continuous_const.add
    ((continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_snd))).mul
      (continuous_fst.sub continuous_const))

private theorem spatialShift_continuous (a h : ℝ) :
    Continuous (spatialShift (d := d) a h) := by
  have hz : Continuous (fun q : SampleDomain d => h • q.2.2) :=
    (continuous_snd.comp continuous_snd).const_smul h
  have hq : Continuous (fun q : SampleDomain d => (q.1 - a) • (h • q.2.2)) :=
    (continuous_fst.sub continuous_const).smul hz
  exact (torusProjection_isOpenQuotientMap d).continuous.comp hq

private theorem kernel_support_ae :
    ∀ᵐ p ∂smoothingKernelVolume d, p ∈ tsupport (smoothingKernel d) := by
  have hm := (smoothingKernel_contDiff d).continuous.measurable.ennreal_ofReal
  rw [smoothingKernelVolume, ae_withDensity_iff hm]
  filter_upwards with p hp
  apply subset_tsupport _
  intro hz
  exact hp (by rw [hz]; simp)

private theorem joint_support_ae (a : ℝ) :
    ∀ᵐ q : SampleDomain d ∂(volume.restrict (Ici a)).prod (smoothingKernelVolume d),
      q.1 ∈ Ici a ∧ q.2 ∈ tsupport (smoothingKernel d) :=
  ((Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict (Ici a)) (ν := smoothingKernelVolume d)).ae
      (ae_restrict_mem measurableSet_Ici)).and
    ((Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Ici a)) (ν := smoothingKernelVolume d)).ae kernel_support_ae)

/-- The actual joint source-time map is nonsingular for restricted source
time and the actual kernel measure. Its positive slopes are derived from
kernel support; no pointwise replacement of source a.e. data is required. -/
theorem quasiMeasurePreserving_sourceTime (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Measure.QuasiMeasurePreserving
      (fun q : ℝ × (ℝ × SpatialVector d) => affineTimeChange a (1 + h * q.2.1) q.1)
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d))
      (volume.restrict (Ici a)) := by
  apply MeasureTheory.QuasiMeasurePreserving.prod_of_left (sourceTime_continuous a h).measurable
  filter_upwards [kernel_support_ae (d := d)] with p hp
  have hτ : 0 < p.1 := (smoothingKernel_tsupport_inside d hp).1.1
  have hc : 0 < 1 + h * p.1 :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hh hτ.le))
  exact quasiMeasurePreserving_affineTimeChange_Ici a hc

private theorem integrable_of_time_cutoff {f : SampleDomain d → ℝ} (a T C : ℝ)
    (hf : AEStronglyMeasurable f ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)))
    (hbound : ∀ᵐ q ∂(volume.restrict (Ici a)).prod (smoothingKernelVolume d),
      q.1 ≤ T → ‖f q‖ ≤ C)
    (hzero : ∀ q : SampleDomain d, T ≤ q.1 → f q = 0) :
    Integrable f ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) := by
  let m : ℝ → ℝ := (Icc a T).indicator (fun _ => C)
  have hconst : IntegrableOn (fun _ : ℝ => C) (Icc a T) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hm : Integrable m (volume.restrict (Ici a)) :=
    (hconst.integrable_indicator measurableSet_Icc).integrableOn
  apply (hm.comp_fst (smoothingKernelVolume d)).mono' hf
  filter_upwards [hbound, joint_support_ae (d := d) a] with q hq hsupport
  by_cases ht : q.1 ≤ T
  · have hmem : q.1 ∈ Icc a T := ⟨hsupport.1, ht⟩
    change ‖f q‖ ≤ (Icc a T).indicator (fun _ => C) q.1
    rw [indicator_of_mem hmem]
    exact hq ht
  · have hout : q.1 ∉ Icc a T := fun hmem => ht hmem.2
    rw [hzero q (le_of_lt (lt_of_not_ge ht)), norm_zero]
    simp only [m, indicator_of_notMem hout, le_refl]

private def sampledVelocity (v : ℝ → SolenoidalL2 d) (a h : ℝ)
    (q : SampleDomain d) : VelocityL2 d :=
  (movingVelocity v a (1 + h * q.2.1) (h • q.2.2) q.1 : VelocityL2 d)

private theorem sampledVelocity_aestronglyMeasurable
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    AEStronglyMeasurable (sampledVelocity v a h)
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) := by
  have hv : AEStronglyMeasurable (fun s => (v s : VelocityL2 d)) (volume.restrict (Ici a)) :=
    WeakPath.aestronglyMeasurable_restrict_of_weak_continuousOn measurableSet_Ici
      ((solenoidal_weak_continuousOn_inclusion hsub.weakly_continuous).mono
        (Ici_subset_Ici.mpr ha))
  have hu : AEStronglyMeasurable (fun q : SampleDomain d => (v (sourceTime a h q) : VelocityL2 d))
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) := by
    change AEStronglyMeasurable
      ((fun s : ℝ => (v s : VelocityL2 d)) ∘
        (fun q : ℝ × (ℝ × SpatialVector d) => affineTimeChange a (1 + h * q.2.1) q.1))
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d))
    exact hv.comp_quasiMeasurePreserving (quasiMeasurePreserving_sourceTime (d := d) a hh)
  have hcomp := (torusVelocityTranslation_joint_continuous (d := d)).comp_aestronglyMeasurable
    ((spatialShift_continuous a h).aestronglyMeasurable.prodMk hu)
  exact hcomp

private theorem sampledVelocity_norm_bound
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    ∀ᵐ q ∂(volume.restrict (Ici a)).prod (smoothingKernelVolume d),
      ‖sampledVelocity v a h q‖ ≤ Real.sqrt (2 * E) := by
  filter_upwards [joint_support_ae (d := d) a] with q hq
  have hτ : 0 < q.2.1 := (smoothingKernel_tsupport_inside d hq.2).1.1
  have hc : 0 ≤ 1 + h * q.2.1 := add_nonneg zero_le_one (mul_nonneg hh hτ.le)
  have hs : 0 ≤ sourceTime a h q := by
    change 0 ≤ a + (1 + h * q.2.1) * (q.1 - a)
    exact add_nonneg ha (mul_nonneg hc (sub_nonneg.mpr hq.1))
  change ‖torusVelocityTranslation (spatialShift a h q)
    (v (sourceTime a h q) : VelocityL2 d)‖ ≤ Real.sqrt (2 * E)
  rw [torusVelocityTranslation_norm]
  apply Real.le_sqrt_of_sq_le
  have hb := hsub.kineticEnergy_le (sourceTime a h q) hs
  change (1 / 2 : ℝ) * ‖(v (sourceTime a h q) : VelocityL2 d)‖ ^ 2 ≤ E at hb
  linarith

private theorem inner_sample_test_integrable
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (g : SampleDomain d → C(Torus d, SpatialVector d)) (hg : Continuous g)
    (T : ℝ) (hzero : ∀ q : SampleDomain d, T ≤ q.1 → g q = 0) :
    Integrable (fun q => inner ℝ (sampledVelocity v a h q)
      (ContinuousMap.toLp 2 (torusVolume d) ℝ (g q)))
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) := by
  let G : SampleDomain d → VelocityL2 d := fun q => ContinuousMap.toLp 2 (torusVolume d) ℝ (g q)
  have hG : Continuous G :=
    (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp hg
  have hcompact : IsCompact ((Icc a T).prod (tsupport (smoothingKernel d))) :=
    isCompact_Icc.prod (smoothingKernel_hasCompactSupport d)
  obtain ⟨D, hD⟩ := hcompact.exists_bound_of_continuousOn hG.continuousOn
  apply integrable_of_time_cutoff a T (Real.sqrt (2 * E) * max D 0)
    ((sampledVelocity_aestronglyMeasurable hsub ha hh).inner hG.aestronglyMeasurable)
  · filter_upwards [sampledVelocity_norm_bound hsub ha hh, joint_support_ae (d := d) a]
      with q hnorm hsupport
    intro ht
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul hnorm ((hD q ⟨⟨hsupport.1, ht⟩, hsupport.2⟩).trans (le_max_left D 0))
        (norm_nonneg _) (Real.sqrt_nonneg _))
  · intro q ht
    change inner ℝ (sampledVelocity v a h q) (ContinuousMap.toLp 2 (torusVolume d) ℝ (g q)) = 0
    rw [hzero q ht, map_zero, inner_zero_right]

private theorem signed_sample_test_integrable
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (ν : ℝ → SignedMeasure (Torus d))
    (hν : ∀ f : C(Torus d, ℝ), AEMeasurable (fun s => signedMeasurePairing (ν s) f)
      (volume.restrict (Ici (0 : ℝ)))) (B : ℝ)
    (hB : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), (ν s).variation.real univ ≤ B)
    (g : SampleDomain d → C(Torus d, ℝ)) (hg : Continuous g)
    (T : ℝ) (hzero : ∀ q : SampleDomain d, T ≤ q.1 → g q = 0) :
    Integrable (fun q => signedMeasurePairing (ν (sourceTime a h q)) (g q))
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) := by
  have hrestrict : (volume : Measure ℝ).restrict (Ici a) ≤ volume.restrict (Ici (0 : ℝ)) :=
    Measure.restrict_mono (Ici_subset_Ici.mpr ha) le_rfl
  have hL (f : C(Torus d, ℝ)) :
      AEMeasurable (fun q : SampleDomain d => signedMeasurePairing (ν (sourceTime a h q)) f)
        ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) := by
    have hp := ((hν f).mono_measure hrestrict).aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sourceTime (d := d) a hh)
    exact hp.aemeasurable
  have hm : AEStronglyMeasurable
      (fun q : SampleDomain d => signedMeasurePairing (ν (sourceTime a h q)) (g q))
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) :=
    (aemeasurable_clm_apply_of_stronglyMeasurable
      (fun q => signedMeasurePairing (ν (sourceTime a h q))) hL hg.stronglyMeasurable).aestronglyMeasurable
  have hvar : ∀ᵐ q : SampleDomain d ∂(volume.restrict (Ici a)).prod (smoothingKernelVolume d),
      (ν (sourceTime a h q)).variation.real univ ≤ B :=
    (quasiMeasurePreserving_sourceTime (d := d) a hh).ae (hB.filter_mono (ae_mono hrestrict))
  have hcompact : IsCompact ((Icc a T).prod (tsupport (smoothingKernel d))) :=
    isCompact_Icc.prod (smoothingKernel_hasCompactSupport d)
  obtain ⟨D, hD⟩ := hcompact.exists_bound_of_continuousOn hg.continuousOn
  apply integrable_of_time_cutoff a T (max D 0 * max B 0) hm
  · filter_upwards [hvar, joint_support_ae (d := d) a] with q hq hsupport
    intro ht
    exact (signedMeasurePairing_norm_le _ _).trans
      (mul_le_mul ((hD q ⟨⟨hsupport.1, ht⟩, hsupport.2⟩).trans (le_max_left D 0))
        (hq.trans (le_max_left B 0)) measureReal_nonneg (le_max_right D 0))
  · intro q ht
    rw [hzero q ht, map_zero]

private def linearTest (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ)
    (q : SampleDomain d) : C(Torus d, SpatialVector d) :=
  timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous φ hφ.1) q.1

private theorem linearTest_continuous (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsSmoothVectorTest φ) : Continuous (linearTest φ hφ) :=
  (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous φ hφ.1)).continuous.comp
    continuous_fst

private def driftTest (h : ℝ) (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsSmoothVectorTest φ) (q : SampleDomain d) : C(Torus d, SpatialVector d) where
  toFun x := spatialDerivative (φ q.1) x (h • q.2.2)
  continuous_toFun := (spatialDerivative_continuous (φ q.1)
    (hφ.1.contDiff_space q.1)).clm_apply continuous_const

private theorem driftTest_continuous (h : ℝ) (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsSmoothVectorTest φ) : Continuous (driftTest h φ hφ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have ht : Continuous (fun p : SampleDomain d × Torus d => p.1.1) :=
    continuous_fst.comp continuous_fst
  have hb : Continuous (fun p : SampleDomain d × Torus d => h • p.1.2.2) :=
    ((continuous_snd.comp continuous_snd).comp continuous_fst).const_smul h
  have hD := (spatialDerivative_joint_continuous φ hφ.1).comp (ht.prodMk continuous_snd)
  exact hD.clm_apply hb

private def principalTest (a h : ℝ) (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsSmoothVectorTest φ) (i j : Fin d) (q : SampleDomain d) : C(Torus d, ℝ) :=
  (1 + h * q.2.1) • translatedMatrixTest (spatialShift a h q)
    (operatorTestField (spatialDerivative (φ q.1))
      (spatialDerivative_continuous (φ q.1) (hφ.1.contDiff_space q.1))) i j

private theorem principalTest_continuous (a h : ℝ) (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsSmoothVectorTest φ) (i j : Fin d) :
    Continuous (principalTest a h φ hφ i j) := by
  have hg : Continuous (fun q : SampleDomain d => translatedMatrixTest (spatialShift a h q)
      (operatorTestField (spatialDerivative (φ q.1))
        (spatialDerivative_continuous (φ q.1) (hφ.1.contDiff_space q.1))) i j) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have ht : Continuous (fun p : SampleDomain d × Torus d => p.1.1) :=
      continuous_fst.comp continuous_fst
    have hx : Continuous (fun p : SampleDomain d × Torus d => p.2 - spatialShift a h p.1) :=
      continuous_snd.sub ((spatialShift_continuous a h).comp continuous_fst)
    have hD := (spatialDerivative_joint_continuous φ hφ.1).comp (ht.prodMk hx)
    change Continuous (fun p : SampleDomain d × Torus d =>
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (spatialDerivative (φ p.1.1) (p.2 - spatialShift a h p.1)
          (EuclideanSpace.single j (1 : ℝ))))
    exact continuous_const.inner (hD.clm_apply continuous_const)
  have hc : Continuous (fun q : SampleDomain d => 1 + h * q.2.1) :=
    continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_snd))
  exact hc.smul hg

/-- The literal velocity/time-test term in the moving equation, for the
same source sampling parameters as the fixed-parameter theorem. -/
def kernelMovingLinearTerm (v : ℝ → SolenoidalL2 d) (a h : ℝ)
    (φ : ℝ → Torus d → SpatialVector d) (q : ℝ × (ℝ × SpatialVector d)) : ℝ :=
  ∫ x : Torus d,
    inner ℝ ((movingVelocity v a (1 + h * q.2.1) (h • q.2.2) q.1 : VelocityL2 d) x)
      (timeDerivative φ q.1 x) ∂torusVolume d

/-- The literal principal moment term, still evaluated on the original
possibly singular signed measures under inverse-translated tests. -/
def kernelMovingPrincipalTerm (V : ℝ → MatrixSignedMeasure d) (a h : ℝ)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ)
    (q : ℝ × (ℝ × SpatialVector d)) : ℝ :=
  (1 + h * q.2.1) * matrixMeasurePairing (V (affineTimeChange a (1 + h * q.2.1) q.1))
    (translatedMatrixTest (torusProjection d ((q.1 - a) • (h • q.2.2)))
      (operatorTestField (spatialDerivative (φ q.1))
        (spatialDerivative_continuous (φ q.1) (hφ.1.contDiff_space q.1))))

/-- The genuine symmetric velocity-density contraction in the same
moving equation. It already includes the drift vector h z. -/
def kernelMovingDriftTerm (v : ℝ → SolenoidalL2 d) (a h : ℝ)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ)
    (q : ℝ × (ℝ × SpatialVector d)) : ℝ :=
  matrixMeasurePairing
    (symmetricDriftDensity (h • q.2.2)
      (movingVelocity v a (1 + h * q.2.1) (h • q.2.2) q.1 : VelocityL2 d))
    (operatorTestField (spatialDerivative (φ q.1))
      (spatialDerivative_continuous (φ q.1) (hφ.1.contDiff_space q.1)))

private theorem linearTerm_integrable
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    Integrable (kernelMovingLinearTerm v a h φ)
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) := by
  obtain ⟨T, _, hT⟩ := hφ.2.timeDerivative
  have hz (q : SampleDomain d) (ht : T ≤ q.1) : linearTest φ hφ q = 0 := by
    apply ContinuousMap.ext
    intro x
    exact hT q.1 ht x
  have hi := inner_sample_test_integrable hsub ha hh (linearTest φ hφ)
    (linearTest_continuous φ hφ) T hz
  apply hi.congr
  apply Eventually.of_forall
  intro q
  exact inner_continuousFieldL2_eq_integral (sampledVelocity v a h q)
    (linearTest φ hφ q) (linearTest φ hφ q).continuous

private theorem principalTerm_integrable
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    Integrable (kernelMovingPrincipalTerm V a h φ hφ)
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) := by
  obtain ⟨T, _, hT⟩ := hφ.2.spatialDerivative
  have hz (i j : Fin d) (q : SampleDomain d) (ht : T ≤ q.1) :
      principalTest a h φ hφ i j q = 0 := by
    apply ContinuousMap.ext
    intro x
    change (1 + h * q.2.1) * inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (spatialDerivative (φ q.1) (x - spatialShift a h q)
        (EuclideanSpace.single j (1 : ℝ))) = 0
    have hzero : spatialDerivative (φ q.1) (x - spatialShift a h q) = 0 :=
      hT q.1 ht (x - spatialShift a h q)
    rw [hzero, ContinuousLinearMap.zero_apply, inner_zero_right, mul_zero]
  have hi (i j : Fin d) : Integrable
      (fun q : SampleDomain d => signedMeasurePairing (V (sourceTime a h q) i j)
        (principalTest a h φ hφ i j q))
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) :=
    signed_sample_test_integrable ha hh (fun s => V s i j) (hsub.weakly_measurable i j)
      (2 * E) (hsub.moment_entry_variation_bound i j) (principalTest a h φ hφ i j)
      (principalTest_continuous a h φ hφ i j) T (hz i j)
  have hsum := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hi i j))
  apply hsum.congr
  apply Eventually.of_forall
  intro q
  simp only [principalTest, map_smul, smul_eq_mul, kernelMovingPrincipalTerm,
    matrixMeasurePairing, Finset.mul_sum, sourceTime, spatialShift]

private theorem driftTerm_integrable
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    Integrable (kernelMovingDriftTerm v a h φ hφ)
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) := by
  obtain ⟨T, _, hT⟩ := hφ.2.spatialDerivative
  have hz (q : SampleDomain d) (ht : T ≤ q.1) : driftTest h φ hφ q = 0 := by
    apply ContinuousMap.ext
    intro x
    change spatialDerivative (φ q.1) x (h • q.2.2) = 0
    have hzero : spatialDerivative (φ q.1) x = 0 := hT q.1 ht x
    rw [hzero, ContinuousLinearMap.zero_apply]
  have hi := inner_sample_test_integrable hsub ha hh (driftTest h φ hφ)
    (driftTest_continuous h φ hφ) T hz
  apply hi.congr
  apply Eventually.of_forall
  intro q
  calc
    _ = ∫ x : Torus d, inner ℝ ((sampledVelocity v a h q) x)
        (spatialDerivative (φ q.1) x (h • q.2.2)) ∂torusVolume d :=
      inner_continuousFieldL2_eq_integral (sampledVelocity v a h q)
        (driftTest h φ hφ q) (driftTest h φ hφ q).continuous
    _ = kernelMovingDriftTerm v a h φ hφ q :=
      (symmetricDriftDensity_pairing_solenoidal (h • q.2.2)
        (movingVelocity v a (1 + h * q.2.1) (h • q.2.2) q.1) (φ q.1)
        (hφ.1.contDiff_space q.1)).symm

/-- The source hypotheses imply genuine joint integrability of each of
the three actual moving-equation terms, separately. Compact test bounds,
the source energy ceiling and actual moment variations provide the
majorants; no joint integrability is assumed. -/
theorem movingTerms_integrable_kernel_product
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    Integrable (kernelMovingLinearTerm v a h φ)
        ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) ∧
      Integrable (kernelMovingPrincipalTerm V a h φ hφ)
        ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) ∧
      Integrable (kernelMovingDriftTerm v a h φ hφ)
        ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) :=
  ⟨linearTerm_integrable hsub ha hh φ hφ, principalTerm_integrable hsub ha hh φ hφ,
    driftTerm_integrable hsub ha hh φ hφ⟩

/-- The literal corrected weak integrand is genuinely integrable jointly
in output time and both source kernel parameters. -/
theorem movingWeakIntegrand_integrable_kernel_product
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    Integrable (fun q : ℝ × (ℝ × SpatialVector d) =>
      movingWeakIntegrand v V a (1 + h * q.2.1) (h • q.2.2) φ hφ q.1)
      ((volume.restrict (Ici a)).prod (smoothingKernelVolume d)) := by
  have hi := movingTerms_integrable_kernel_product hsub ha hh φ hφ
  exact (hi.1.add hi.2.1).sub hi.2.2

/-- Genuine product integrability justifies swapping the actual time
integral and the actual normalized source-kernel integral. -/
theorem movingWeakIntegrand_integral_swap
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    (∫ t in Ici a, ∫ p : ℝ × SpatialVector d,
      movingWeakIntegrand v V a (1 + h * p.1) (h • p.2) φ hφ t ∂smoothingKernelVolume d) =
      ∫ p : ℝ × SpatialVector d,
        (∫ t in Ici a, movingWeakIntegrand v V a (1 + h * p.1) (h • p.2) φ hφ t)
        ∂smoothingKernelVolume d :=
  integral_integral_swap (movingWeakIntegrand_integrable_kernel_product hsub ha hh φ hφ)

/-- Averaging the actual fixed-parameter weak equations is now justified
by genuine Fubini. Kernel normalization retains exactly the original
activation trace, with singular moment measures still permitted. -/
theorem movingWeakEquation_kernel_average
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ) :
    (∫ t in Ici a, ∫ p : ℝ × SpatialVector d,
      movingWeakIntegrand v V a (1 + h * p.1) (h • p.2) φ hφ.1 t ∂smoothingKernelVolume d) +
      subsolutionTestPairing v φ a = 0 := by
  rw [movingWeakIntegrand_integral_swap hsub ha hh φ hφ.1]
  have heq : (∫ p : ℝ × SpatialVector d,
      (∫ t in Ici a, movingWeakIntegrand v V a (1 + h * p.1) (h • p.2) φ hφ.1 t)
      ∂smoothingKernelVolume d) = -subsolutionTestPairing v φ a := by
    calc
      _ = ∫ _p : ℝ × SpatialVector d, -subsolutionTestPairing v φ a
          ∂smoothingKernelVolume d := by
        apply integral_congr_ae
        filter_upwards [kernel_support_ae (d := d)] with p hp
        have hτ : 0 < p.1 := (smoothingKernel_tsupport_inside d hp).1.1
        have hc : 1 ≤ 1 + h * p.1 :=
          le_add_of_nonneg_right (mul_nonneg hh hτ.le)
        have hfixed := (movingWeakEquation hsub ha hc (h • p.2) φ hφ).2
        linarith
      _ = _ := by simp
  rw [heq, neg_add_cancel]

end AdmissibleEuler.MovingWeakIntegrability

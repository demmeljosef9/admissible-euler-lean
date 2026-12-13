module

public import AdmissibleEuler.C1TestDensity
public import AdmissibleEuler.C1SpaceTimeCalculus
public import AdmissibleEuler.FourierTestApproximation
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Actual smooth mollification of compactly time-supported C¹ tests

An ordinary normalized smooth bump on the Euclidean space-time cover is
convolved with the periodic lift of the actual field. The construction
descends directly to the torus. It smooths in time as well as in space,
commutes with the genuine first derivatives, and enlarges the time support
by at most the bump radius.

This is an auxiliary C¹ test-density construction for the source
weak–strong uniqueness argument. Its centered normalized bump replaces
no kernel in the source smoothing or oscillation lemmas. In particular,
the finite-cylinder strong field need not possess a global C¹ extension:
the preceding compact-cutoff construction supplies the globally C¹ test.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.C1TestDensity

open MeasureTheory Filter Set Function
open FourierTestApproximation
open scoped BigOperators ContDiff Convolution Topology

variable {d : ℕ}

section FirstDerivative

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual full derivative of a C¹ periodic lift descends continuously.
Only first-order regularity is used. -/
theorem spaceTimeDerivative_continuous_c1 (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) :
    Continuous (fun p : ℝ × Torus d => spaceTimeDerivative φ p.1 p.2) := by
  apply (spaceTimeProjection_isOpenQuotientMap d).continuous_comp_iff.mp
  change Continuous (fun p : ℝ × SpatialVector d =>
    spaceTimeDerivative φ p.1 (torusProjection d p.2))
  simpa only [spaceTimeDerivative_projection] using hφ.continuous_fderiv (by simp)

/-- Evaluation of the full C¹ derivative on the time direction gives the
ordinary time derivative used in the weak equation. -/
theorem spaceTimeDerivative_time_apply_c1 (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2)))
    (t : ℝ) (x : Torus d) :
    spaceTimeDerivative φ t x (1, 0) = timeDerivative φ t x := by
  have hf := (hφ.differentiable_one (t, torusRepresentative x)).hasFDerivAt
  have h := hf.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (torusRepresentative x)))
  have h' : HasDerivAt (fun s : ℝ => φ s x) (spaceTimeDerivative φ t x (1, 0)) t := by
    simpa only [Function.comp_def, id_eq, spaceTimeDerivative,
      torusProjection_representative] using h
  exact h'.deriv.symm

/-- Evaluation on a spatial direction gives the actual descended spatial
derivative, without an extra differentiability assumption on a slice. -/
theorem spaceTimeDerivative_spatial_apply_c1 (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2)))
    (t : ℝ) (x : Torus d) (v : SpatialVector d) :
    spaceTimeDerivative φ t x (0, v) = spatialDerivative (φ t) x v := by
  have hf := (hφ.differentiable_one (t, torusRepresentative x)).hasFDerivAt
  have h := hf.comp (torusRepresentative x)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (torusRepresentative x))
  have heq : fderiv ℝ (fun z : SpatialVector d => φ t (torusProjection d z))
      (torusRepresentative x) =
      (spaceTimeDerivative φ t x).comp (ContinuousLinearMap.inr ℝ ℝ (SpatialVector d)) := by
    simpa only [Function.comp_def, spaceTimeDerivative] using h.fderiv
  exact (congrArg (fun L : SpatialVector d →L[ℝ] F => L v) heq).symm

end FirstDerivative

section Mollification

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Space-time mollification of the actual torus field with a normalized
centered bump. The real spatial translations are projected to the torus;
no fundamental-domain representative is differentiated. -/
def mollifiedTest (ρ : ContDiffBump (0 : ℝ × SpatialVector d))
    (φ : ℝ → Torus d → F) (t : ℝ) (x : Torus d) : F :=
  ∫ q : ℝ × SpatialVector d,
    ρ.normed volume q • φ (t - q.1) (x - torusProjection d q.2)

/-- The lift of the descended construction is exactly ordinary Euclidean
convolution. -/
theorem mollifiedTest_lift_eq (ρ : ContDiffBump (0 : ℝ × SpatialVector d))
    (φ : ℝ → Torus d → F) :
    (fun p : ℝ × SpatialVector d => mollifiedTest ρ φ p.1 (torusProjection d p.2)) =
      ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2)) := by
  funext p
  apply integral_congr_ae
  filter_upwards with q
  change ρ.normed volume q • φ (p.1 - q.1) (torusProjection d p.2 - torusProjection d q.2) =
    ρ.normed volume q • φ (p.1 - q.1) (torusProjection d (p.2 - q.2))
  rw [map_sub]

/-- The actual mollified field is infinitely differentiable even when the
original field is only C¹. -/
theorem mollifiedTest_isSmoothSpaceTime
    (ρ : ContDiffBump (0 : ℝ × SpatialVector d)) (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) :
    IsSmoothSpaceTime (mollifiedTest ρ φ) := by
  change ContDiff ℝ ∞
    (fun p : ℝ × SpatialVector d => mollifiedTest ρ φ p.1 (torusProjection d p.2))
  rw [mollifiedTest_lift_eq]
  exact ρ.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ρ.contDiff_normed hφ.continuous.locallyIntegrable

/-- Every integrand used below is genuinely integrable. Compactness is
provided by the kernel, while the periodic field itself need not have
compact support on the Euclidean cover. -/
theorem mollifiedTest_integrand_integrable
    (ρ : ContDiffBump (0 : ℝ × SpatialVector d)) (φ : ℝ → Torus d → F)
    (hφ : Continuous (fun p : ℝ × Torus d => φ p.1 p.2))
    (t : ℝ) (x : Torus d) :
    Integrable (fun q : ℝ × SpatialVector d =>
      ρ.normed volume q • φ (t - q.1) (x - torusProjection d q.2)) := by
  have hc : Continuous (fun q : ℝ × SpatialVector d =>
      ρ.normed volume q • φ (t - q.1) (x - torusProjection d q.2)) :=
    ρ.continuous_normed.smul
      (hφ.comp ((continuous_const.sub continuous_fst).prodMk
        (continuous_const.sub
          ((torusProjection_isOpenQuotientMap d).continuous.comp continuous_snd))))
  apply hc.integrable_of_hasCompactSupport
  exact ρ.hasCompactSupport_normed.mono (by
    intro q hq hzero
    exact hq (by simp only [hzero, zero_smul]))

private theorem convolution_hasFDerivAt_c1
    (ρ : ContDiffBump (0 : ℝ × SpatialVector d))
    (f : (ℝ × SpatialVector d) → F) (hf : ContDiff ℝ 1 f)
    (p : ℝ × SpatialVector d) :
    HasFDerivAt
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
      (∫ q : ℝ × SpatialVector d, ρ.normed volume q • fderiv ℝ f (p - q)) p := by
  let A : (ℝ × SpatialVector d) → (ℝ × SpatialVector d) → F :=
    fun r q => ρ.normed volume q • f (r - q)
  let A' : (ℝ × SpatialVector d) → (ℝ × SpatialVector d) →
      (ℝ × SpatialVector d) →L[ℝ] F :=
    fun r q => ρ.normed volume q • fderiv ℝ f (r - q)
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hA (r : ℝ × SpatialVector d) : Continuous (A r) :=
    ρ.continuous_normed.smul (hf.continuous.comp (continuous_const.sub continuous_id))
  have hA' (r : ℝ × SpatialVector d) : Continuous (A' r) :=
    ρ.continuous_normed.smul (hdf.comp (continuous_const.sub continuous_id))
  have hInt : Integrable (A p) := by
    apply (hA p).integrable_of_hasCompactSupport
    exact ρ.hasCompactSupport_normed.mono (by
      intro q hq hzero
      exact hq (by simp only [A, hzero, zero_smul]))
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall p 1).prod
      (ρ.hasCompactSupport_normed (μ := volume)).isCompact)
      .exists_bound_of_continuousOn
        (hdf.comp (continuous_fst.sub continuous_snd)).continuousOn
  have hbound : ∀ᵐ q : ℝ × SpatialVector d,
      ∀ r ∈ Metric.closedBall p 1, ‖A' r q‖ ≤ ‖ρ.normed volume q‖ * C := by
    filter_upwards with q
    intro r hr
    by_cases hq : q ∈ tsupport (ρ.normed volume)
    · change ‖ρ.normed volume q • fderiv ℝ f (r - q)‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC (r, q) ⟨hr, hq⟩) (norm_nonneg _)
    · have hzero : ρ.normed volume q = 0 := by
        by_contra hn
        exact hq (subset_tsupport _ hn)
      simp only [A', hzero, zero_smul, norm_zero, zero_mul, le_refl]
  have hdiff : ∀ᵐ q : ℝ × SpatialVector d,
      ∀ r ∈ Metric.closedBall p 1, HasFDerivAt (fun s => A s q) (A' r q) r := by
    filter_upwards with q
    intro r _
    have h := ((hf.differentiable_one (r - q)).hasFDerivAt.comp r
      ((hasFDerivAt_id r).sub_const q)).const_smul (ρ.normed volume q)
    simpa only [A, A', Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := A) (F' := A') (bound := fun q => ‖ρ.normed volume q‖ * C)
    (Metric.closedBall_mem_nhds p zero_lt_one)
    (Eventually.of_forall fun r => (hA r).aestronglyMeasurable)
    hInt (hA' p).aestronglyMeasurable hbound
    (ρ.integrable_normed.norm.mul_const C) hdiff

/-- Differentiation of the mollified lift is justified by a local compact
bound for the actual C¹ derivative and an integrable compact kernel. -/
theorem mollifiedTest_hasFDerivAt
    (ρ : ContDiffBump (0 : ℝ × SpatialVector d)) (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2)))
    (p : ℝ × SpatialVector d) :
    HasFDerivAt
      (fun q : ℝ × SpatialVector d => mollifiedTest ρ φ q.1 (torusProjection d q.2))
      (mollifiedTest ρ (spaceTimeDerivative φ) p.1 (torusProjection d p.2)) p := by
  rw [mollifiedTest_lift_eq]
  have heq : mollifiedTest ρ (spaceTimeDerivative φ) p.1 (torusProjection d p.2) =
      ∫ q : ℝ × SpatialVector d, ρ.normed volume q •
        fderiv ℝ (fun r : ℝ × SpatialVector d => φ r.1 (torusProjection d r.2)) (p - q) := by
    apply integral_congr_ae
    filter_upwards with q
    rw [← map_sub, spaceTimeDerivative_projection]
    rfl
  rw [heq]
  exact convolution_hasFDerivAt_c1 ρ _ hφ p

/-- The full derivative commutes with the actual space-time mollification.
This equality is in the space of continuous linear maps. -/
theorem spaceTimeDerivative_mollifiedTest
    (ρ : ContDiffBump (0 : ℝ × SpatialVector d)) (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2)))
    (t : ℝ) (x : Torus d) :
    spaceTimeDerivative (mollifiedTest ρ φ) t x =
      mollifiedTest ρ (spaceTimeDerivative φ) t x := by
  have h := (mollifiedTest_hasFDerivAt ρ φ hφ (t, torusRepresentative x)).fderiv
  change fderiv ℝ
    (fun q : ℝ × SpatialVector d => mollifiedTest ρ φ q.1 (torusProjection d q.2))
    (t, torusRepresentative x) = _
  simpa only [torusProjection_representative] using h

/-- The time derivative in the weak equation commutes with mollification.
-/
theorem timeDerivative_mollifiedTest
    (ρ : ContDiffBump (0 : ℝ × SpatialVector d)) (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2)))
    (t : ℝ) (x : Torus d) :
    timeDerivative (mollifiedTest ρ φ) t x = mollifiedTest ρ (timeDerivative φ) t x := by
  rw [← spaceTimeDerivative_time_apply _ (mollifiedTest_isSmoothSpaceTime ρ φ hφ),
    spaceTimeDerivative_mollifiedTest ρ φ hφ]
  have hInt := mollifiedTest_integrand_integrable ρ (spaceTimeDerivative φ)
    (spaceTimeDerivative_continuous_c1 φ hφ) t x
  change (∫ q : ℝ × SpatialVector d, ρ.normed volume q •
    spaceTimeDerivative φ (t - q.1) (x - torusProjection d q.2)) (1, 0) = _
  rw [ContinuousLinearMap.integral_apply hInt]
  apply integral_congr_ae
  filter_upwards with q
  exact congrArg (fun z : F => ρ.normed volume q • z)
    (spaceTimeDerivative_time_apply_c1 φ hφ _ _)

/-- The actual spatial derivative commutes in its operator-norm space.
-/
theorem spatialDerivative_mollifiedTest
    (ρ : ContDiffBump (0 : ℝ × SpatialVector d)) (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2)))
    (t : ℝ) (x : Torus d) :
    spatialDerivative (mollifiedTest ρ φ t) x =
      mollifiedTest ρ (fun s y => spatialDerivative (φ s) y) t x := by
  have hInt := mollifiedTest_integrand_integrable ρ (spaceTimeDerivative φ)
    (spaceTimeDerivative_continuous_c1 φ hφ) t x
  have hGrad := mollifiedTest_integrand_integrable ρ
    (fun s y => spatialDerivative (φ s) y)
    (spatialDerivative_joint_continuous_c1 φ hφ) t x
  ext v
  calc
    _ = spaceTimeDerivative (mollifiedTest ρ φ) t x (0, v) :=
      (spaceTimeDerivative_spatial_apply _ (mollifiedTest_isSmoothSpaceTime ρ φ hφ) t x v).symm
    _ = (mollifiedTest ρ (spaceTimeDerivative φ) t x) (0, v) :=
      congrArg (fun L : (ℝ × SpatialVector d) →L[ℝ] F => L (0, v))
        (spaceTimeDerivative_mollifiedTest ρ φ hφ t x)
    _ = ∫ q : ℝ × SpatialVector d, ρ.normed volume q •
        spaceTimeDerivative φ (t - q.1) (x - torusProjection d q.2) (0, v) :=
      ContinuousLinearMap.integral_apply hInt (0, v)
    _ = ∫ q : ℝ × SpatialVector d, ρ.normed volume q •
        spatialDerivative (φ (t - q.1)) (x - torusProjection d q.2) v := by
      apply integral_congr_ae
      filter_upwards with q
      exact congrArg (fun z : F => ρ.normed volume q • z)
        (spaceTimeDerivative_spatial_apply_c1 φ hφ _ _ v)
    _ = _ := (ContinuousLinearMap.integral_apply hGrad v).symm

end Mollification

section TimeSupport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A time-support inclusion implies literal vanishing at every exterior
time, independently of any regularity of the field. -/
theorem eq_zero_of_notMem_timeSupport (φ : ℝ → Torus d → F) {a b t : ℝ}
    (hs : tsupport (fun p : ℝ × Torus d => φ p.1 p.2) ⊆ Prod.fst ⁻¹' Icc a b)
    (ht : t ∉ Icc a b) (x : Torus d) : φ t x = 0 := by
  by_contra hn
  exact ht (hs (subset_tsupport _ hn))

/-- Ordinary time differentiation cannot enlarge the compact time support.
The proof uses local zero functions at exterior times. -/
theorem timeDerivative_tsupport_subset
    (φ : ℝ → Torus d → F) {a b : ℝ}
    (hs : tsupport (fun p : ℝ × Torus d => φ p.1 p.2) ⊆ Prod.fst ⁻¹' Icc a b) :
    tsupport (fun p : ℝ × Torus d => timeDerivative φ p.1 p.2) ⊆
      Prod.fst ⁻¹' Icc a b := by
  apply closure_minimal ?_ (isClosed_Icc.preimage continuous_fst)
  intro p hp
  by_contra hpt
  have heq : (fun t : ℝ => φ t p.2) =ᶠ[𝓝 p.1] (fun _ => 0) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hpt] with t ht
    exact eq_zero_of_notMem_timeSupport φ hs ht p.2
  exact hp (by simpa only [timeDerivative, deriv_const] using heq.deriv_eq)

/-- Spatial differentiation cannot create nonzero values at a time where
the entire original spatial slice vanishes. -/
theorem spatialDerivative_tsupport_subset
    (φ : ℝ → Torus d → F) {a b : ℝ}
    (hs : tsupport (fun p : ℝ × Torus d => φ p.1 p.2) ⊆ Prod.fst ⁻¹' Icc a b) :
    tsupport (fun p : ℝ × Torus d => spatialDerivative (φ p.1) p.2) ⊆
      Prod.fst ⁻¹' Icc a b := by
  apply closure_minimal ?_ (isClosed_Icc.preimage continuous_fst)
  intro p hp
  by_contra hpt
  have heq : φ p.1 = fun _ => 0 :=
    funext (eq_zero_of_notMem_timeSupport φ hs hpt)
  exact hp (by rw [heq]; exact spatialDerivative_const _ _)

variable [CompleteSpace F]

/-- The exact support enlargement is bounded by the outer bump radius.
This estimate is for the same actual convolution used in the derivative
and uniform-approximation theorems. -/
theorem mollifiedTest_tsupport_subset
    (ρ : ContDiffBump (0 : ℝ × SpatialVector d)) (φ : ℝ → Torus d → F)
    {a b : ℝ}
    (hs : tsupport (fun p : ℝ × Torus d => φ p.1 p.2) ⊆ Prod.fst ⁻¹' Icc a b) :
    tsupport (fun p : ℝ × Torus d => mollifiedTest ρ φ p.1 p.2) ⊆
      Prod.fst ⁻¹' Icc (a - ρ.rOut) (b + ρ.rOut) := by
  apply closure_minimal ?_ (isClosed_Icc.preimage continuous_fst)
  intro p hp
  by_contra hpt
  apply hp
  change (∫ q : ℝ × SpatialVector d,
    ρ.normed volume q • φ (p.1 - q.1) (p.2 - torusProjection d q.2)) = 0
  apply integral_eq_zero_of_ae
  filter_upwards with q
  by_cases hq : ρ.normed volume q = 0
  · simp only [hq, zero_smul]
  · have hnorm : ‖q‖ < ρ.rOut := by
      have hmem : q ∈ Function.support (ρ.normed volume) := hq
      rw [ρ.support_normed_eq] at hmem
      simpa only [Metric.mem_ball, dist_zero_right] using hmem
    have hfst : |q.1| ≤ ‖q‖ := by
      change |q.1| ≤ max ‖q.1‖ ‖q.2‖
      rw [Real.norm_eq_abs]
      exact le_max_left _ _
    have hqtime := abs_le.mp (hfst.trans hnorm.le)
    have hout : p.1 - q.1 ∉ Icc a b := by
      intro hin
      apply hpt
      change a - ρ.rOut ≤ p.1 ∧ p.1 ≤ b + ρ.rOut
      constructor <;> linarith [hin.1, hin.2, hqtime.1, hqtime.2]
    rw [eq_zero_of_notMem_timeSupport φ hs hout, smul_zero]

/-- Compact time support and spatial periodicity give compact support of
the actual descended mollification. -/
theorem mollifiedTest_hasCompactSupport
    (ρ : ContDiffBump (0 : ℝ × SpatialVector d)) (φ : ℝ → Torus d → F)
    {a b : ℝ}
    (hs : tsupport (fun p : ℝ × Torus d => φ p.1 p.2) ⊆ Prod.fst ⁻¹' Icc a b) :
    HasCompactSupport (fun p : ℝ × Torus d => mollifiedTest ρ φ p.1 p.2) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc : IsCompact (Icc (a - ρ.rOut) (b + ρ.rOut))).prod
      (isCompact_univ : IsCompact (univ : Set (Torus d))))
  intro p hp
  exact ⟨mollifiedTest_tsupport_subset ρ φ hs (subset_tsupport _ hp), mem_univ p.2⟩

end TimeSupport

section UniformApproximation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private def translationFamily (φ : ℝ → Torus d → F)
    (hφ : Continuous (fun p : ℝ × Torus d => φ p.1 p.2))
    (K : Set ℝ) [CompactSpace K] :
    C(ℝ × SpatialVector d, C(K × Torus d, F)) :=
  (⟨fun p : (ℝ × SpatialVector d) × (K × Torus d) =>
      φ ((p.2.1 : ℝ) + p.1.1) (p.2.2 + torusProjection d p.1.2),
    hφ.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).add
        (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_snd).add
          ((torusProjection_isOpenQuotientMap d).continuous.comp
            (continuous_snd.comp continuous_fst))))⟩ :
      C((ℝ × SpatialVector d) × (K × Torus d), F)).curry

/-- A single sufficiently small kernel approximates uniformly over a
compact time set and the whole torus. The estimate is obtained in the
Banach space of continuous functions on that entire compact cylinder. -/
theorem exists_mollifiedTest_uniform_bound_on_compact
    (φ : ℝ → Torus d → F)
    (hφ : Continuous (fun p : ℝ × Torus d => φ p.1 p.2))
    (K : Set ℝ) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ : ContDiffBump (0 : ℝ × SpatialVector d), ρ.rOut ≤ δ →
        ∀ t ∈ K, ∀ x : Torus d, ‖mollifiedTest ρ φ t x - φ t x‖ ≤ ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : SeminormedAddCommGroup C(K × Torus d, F) :=
    (inferInstance : NormedAddCommGroup C(K × Torus d, F)).toSeminormedAddCommGroup
  let G : C(ℝ × SpatialVector d, C(K × Torus d, F)) := translationFamily φ hφ K
  have hG : ContinuousAt (fun q : ℝ × SpatialVector d => G q) 0 :=
    G.continuous.continuousAt
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hG ε hε
  refine ⟨δ, hδ, fun ρ hρ t ht x => ?_⟩
  have hbound : dist
      ((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) 0) (G 0) ≤ ε :=
    ρ.dist_normed_convolution_le G.continuous.aestronglyMeasurable
      (fun q hq => (hnear ((Metric.mem_ball.mp hq).trans_le hρ)).le)
  have hInt : Integrable (fun q : ℝ × SpatialVector d =>
      ρ.normed volume q • G (0 - q)) :=
    ρ.hasCompactSupport_normed.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ρ.continuous_normed G.continuous.locallyIntegrable 0
  have heval :
      ((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) 0)
        (⟨t, ht⟩, x) = mollifiedTest ρ φ t x := by
    change (∫ q : ℝ × SpatialVector d, ρ.normed volume q • G (0 - q))
      (⟨t, ht⟩, x) = _
    rw [ContinuousMap.integral_apply hInt]
    apply integral_congr_ae
    filter_upwards with q
    change ρ.normed volume q •
      φ (t + (0 - q.1)) (x + torusProjection d (0 - q.2)) = _
    simp only [zero_sub, map_neg, sub_eq_add_neg]
  have hzero : (G 0) (⟨t, ht⟩, x) = φ t x := by
    change φ (t + 0) (x + torusProjection d 0) = _
    simp only [map_zero, add_zero]
  calc
    ‖mollifiedTest ρ φ t x - φ t x‖ =
        ‖(((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) 0) - G 0)
          (⟨t, ht⟩, x)‖ := by rw [ContinuousMap.sub_apply, heval, hzero]
    _ ≤ ‖((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) 0) - G 0‖ :=
      ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ε := by simpa only [dist_eq_norm] using hbound

/-- For a compactly time-supported continuous field, the approximation is
uniform on all real times. Outside a fixed larger compact cylinder both
the field and every permitted mollification vanish identically. -/
theorem exists_mollifiedTest_uniform_bound
    (φ : ℝ → Torus d → F)
    (hφ : Continuous (fun p : ℝ × Torus d => φ p.1 p.2))
    {a b : ℝ}
    (hs : tsupport (fun p : ℝ × Torus d => φ p.1 p.2) ⊆ Prod.fst ⁻¹' Icc a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ : ContDiffBump (0 : ℝ × SpatialVector d), ρ.rOut ≤ δ →
        ∀ t : ℝ, ∀ x : Torus d, ‖mollifiedTest ρ φ t x - φ t x‖ ≤ ε := by
  obtain ⟨δ, hδ, hbound⟩ := exists_mollifiedTest_uniform_bound_on_compact
    φ hφ (Icc (a - 1) (b + 1)) isCompact_Icc hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun ρ hρ t x => ?_⟩
  have hrδ : ρ.rOut ≤ δ := hρ.trans (min_le_left _ _)
  have hr1 : ρ.rOut ≤ 1 := hρ.trans (min_le_right _ _)
  by_cases ht : t ∈ Icc (a - 1) (b + 1)
  · exact hbound ρ hrδ t ht x
  · have hsource : t ∉ Icc a b := by
      intro h
      apply ht
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hmoll : t ∉ Icc (a - ρ.rOut) (b + ρ.rOut) := by
      intro h
      apply ht
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [eq_zero_of_notMem_timeSupport φ hs hsource,
      eq_zero_of_notMem_timeSupport (mollifiedTest ρ φ)
        (mollifiedTest_tsupport_subset ρ φ hs) hmoll, sub_zero, norm_zero]
    exact hε.le

end UniformApproximation

section Divergence

/-- Divergence commutes with the genuine space-time convolution. Each
coordinate is proved integrable before the finite trace is interchanged
with the Bochner integral. -/
theorem spatialDivergence_mollifiedTest
    (ρ : ContDiffBump (0 : ℝ × SpatialVector d))
    (φ : ℝ → Torus d → SpatialVector d)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2)))
    (t : ℝ) (x : Torus d) :
    spatialDivergence (mollifiedTest ρ φ t) x =
      ∫ q : ℝ × SpatialVector d, ρ.normed volume q *
        spatialDivergence (φ (t - q.1)) (x - torusProjection d q.2) := by
  classical
  let A : (ℝ × SpatialVector d) → SpatialVector d →L[ℝ] SpatialVector d :=
    fun q => ρ.normed volume q •
      spatialDerivative (φ (t - q.1)) (x - torusProjection d q.2)
  have hD := spatialDerivative_joint_continuous_c1 φ hφ
  have hA : Integrable A := mollifiedTest_integrand_integrable ρ
    (fun s y => spatialDerivative (φ s) y) hD t x
  have hV (i : Fin d) : Integrable
      (fun q : ℝ × SpatialVector d => A q (EuclideanSpace.single i (1 : ℝ))) :=
    mollifiedTest_integrand_integrable ρ
      (fun s y => spatialDerivative (φ s) y (EuclideanSpace.single i (1 : ℝ)))
      (hD.clm_apply continuous_const) t x
  have hI (i : Fin d) : Integrable
      (fun q : ℝ × SpatialVector d => ρ.normed volume q *
        (spatialDerivative (φ (t - q.1)) (x - torusProjection d q.2)
          (EuclideanSpace.single i (1 : ℝ))) i) :=
    mollifiedTest_integrand_integrable ρ
      (fun s y => (spatialDerivative (φ s) y (EuclideanSpace.single i (1 : ℝ))) i)
      ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous.comp
        (hD.clm_apply continuous_const)) t x
  have hcoord (i : Fin d) :
      (spatialDerivative (mollifiedTest ρ φ t) x (EuclideanSpace.single i (1 : ℝ))) i =
        ∫ q : ℝ × SpatialVector d, ρ.normed volume q *
          (spatialDerivative (φ (t - q.1)) (x - torusProjection d q.2)
            (EuclideanSpace.single i (1 : ℝ))) i := by
    rw [spatialDerivative_mollifiedTest ρ φ hφ]
    change ((∫ q : ℝ × SpatialVector d, A q) (EuclideanSpace.single i (1 : ℝ))) i = _
    rw [ContinuousLinearMap.integral_apply hA]
    exact ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).integral_comp_comm (hV i)).symm
  calc
    _ = ∑ i : Fin d, ∫ q : ℝ × SpatialVector d, ρ.normed volume q *
        (spatialDerivative (φ (t - q.1)) (x - torusProjection d q.2)
          (EuclideanSpace.single i (1 : ℝ))) i := by
      change (∑ i : Fin d,
        (spatialDerivative (mollifiedTest ρ φ t) x (EuclideanSpace.single i (1 : ℝ))) i) = _
      exact Finset.sum_congr rfl fun i _ => hcoord i
    _ = ∫ q : ℝ × SpatialVector d, ∑ i : Fin d, ρ.normed volume q *
        (spatialDerivative (φ (t - q.1)) (x - torusProjection d q.2)
          (EuclideanSpace.single i (1 : ℝ))) i :=
      (integral_finsetSum Finset.univ (fun i _ => hI i)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with q
      exact (Finset.mul_sum Finset.univ _ _).symm

/-- Genuine smooth, divergence-free test density for globally C¹ fields
with compact time support strictly inside the source cylinder. One actual
mollified field simultaneously approximates the value, the time
derivative, and the spatial derivative in operator norm, uniformly at
every time and torus point. Its support stays strictly inside `(0,T)`.

Together with `cutoffField_contDiff`, this theorem applies to a C¹ strong
field defined only on a closed finite cylinder, without an extra extension
or higher-regularity premise. -/
theorem exists_smooth_test_approx
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T)
    (φ : ℝ → Torus d → SpatialVector d)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2)))
    (hs : tsupport (fun p : ℝ × Torus d => φ p.1 p.2) ⊆ Prod.fst ⁻¹' Icc a b)
    (hdiv : ∀ t : ℝ, ∀ x : Torus d, spatialDivergence (φ t) x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → Torus d → SpatialVector d,
      IsDivergenceFreeTest ψ ∧
      HasCompactSupport (fun p : ℝ × Torus d => ψ p.1 p.2) ∧
      tsupport (fun p : ℝ × Torus d => ψ p.1 p.2) ⊆ Prod.fst ⁻¹' Ioo (0 : ℝ) T ∧
      (∀ t : ℝ, ∀ x : Torus d, ‖ψ t x - φ t x‖ ≤ ε) ∧
      (∀ t : ℝ, ∀ x : Torus d,
        ‖timeDerivative ψ t x - timeDerivative φ t x‖ ≤ ε) ∧
      (∀ t : ℝ, ∀ x : Torus d,
        ‖spatialDerivative (ψ t) x - spatialDerivative (φ t) x‖ ≤ ε) := by
  obtain ⟨δ₀, hδ₀, hv⟩ := exists_mollifiedTest_uniform_bound φ
    (continuous_of_contDiff_spaceTimeLift_c1 φ hφ) hs hε
  obtain ⟨δₜ, hδₜ, ht⟩ := exists_mollifiedTest_uniform_bound (timeDerivative φ)
    (timeDerivative_joint_continuous_c1 φ hφ) (timeDerivative_tsupport_subset φ hs) hε
  obtain ⟨δₓ, hδₓ, hx⟩ := exists_mollifiedTest_uniform_bound
    (fun t x => spatialDerivative (φ t) x)
    (spatialDerivative_joint_continuous_c1 φ hφ) (spatialDerivative_tsupport_subset φ hs) hε
  have hmin : 0 < min δ₀ (min δₜ (min δₓ (min a (T - b)))) :=
    lt_min hδ₀ (lt_min hδₜ (lt_min hδₓ (lt_min ha (sub_pos.mpr hb))))
  obtain ⟨r, hr, hrr⟩ := exists_between hmin
  rcases lt_min_iff.mp hrr with ⟨hr₀, hrr⟩
  rcases lt_min_iff.mp hrr with ⟨hrₜ, hrr⟩
  rcases lt_min_iff.mp hrr with ⟨hrₓ, hrr⟩
  rcases lt_min_iff.mp hrr with ⟨hra, hrb⟩
  let ρ : ContDiffBump (0 : ℝ × SpatialVector d) :=
    { rIn := r / 2
      rOut := r
      rIn_pos := half_pos hr
      rIn_lt_rOut := half_lt_self hr }
  have hsρ := mollifiedTest_tsupport_subset ρ φ hs
  have hspos : tsupport (fun p : ℝ × Torus d => mollifiedTest ρ φ p.1 p.2) ⊆
      Prod.fst ⁻¹' Ioo (0 : ℝ) T := by
    intro p hp
    have h := hsρ hp
    change a - r ≤ p.1 ∧ p.1 ≤ b + r at h
    change 0 < p.1 ∧ p.1 < T
    constructor <;> linarith [h.1, h.2]
  have hcut : HasUpperTimeCutoff (mollifiedTest ρ φ) := by
    refine ⟨T, lt_trans ha (lt_of_le_of_lt hab hb), fun t ht x => ?_⟩
    by_contra hn
    have h := hspos (subset_tsupport _ hn)
    exact (not_lt_of_ge ht) h.2
  refine ⟨mollifiedTest ρ φ,
    ⟨⟨mollifiedTest_isSmoothSpaceTime ρ φ hφ, hcut⟩, ?_⟩,
    mollifiedTest_hasCompactSupport ρ φ hs, hspos, hv ρ hr₀.le, ?_, ?_⟩
  · intro t _ x
    rw [spatialDivergence_mollifiedTest ρ φ hφ]
    simp only [hdiv, mul_zero, integral_zero]
  · intro t x
    rw [timeDerivative_mollifiedTest ρ φ hφ]
    exact ht ρ hrₜ.le t x
  · intro t x
    rw [spatialDerivative_mollifiedTest ρ φ hφ]
    exact hx ρ hrₓ.le t x

end Divergence

end AdmissibleEuler.C1TestDensity

module

public import AdmissibleEuler.TorusIntegrationByParts
import Mathlib.Tactic.Linarith

/-!
# First-order periodic calculus at the source C¹ regularity

The actual descended derivative of a periodic C¹ Euclidean lift is
continuous on the torus. Compactness bounds its operator norm. Translation
invariance of the existing torus volume and differentiation under its
integral then show that each constant directional derivative integrates
to zero. The product rule gives scalar integration by parts, and finite
coordinate summation gives the gradient-divergence identity.

Every hypothesis concerns one spatial field with a C¹ periodic lift.
No time extension, higher derivative, or change of the solenoidal space is
assumed. The final theorem places the actual L² class of a C¹ pointwise
divergence-free field in the original smooth-test gradient-kernel space.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped BigOperators ContDiff Topology

section Spatial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a C¹ Euclidean lift, the descended value is the actual Fréchet
derivative at every representative. No higher derivative is required.
-/
theorem spatialDerivative_hasFDerivAt_c1 {d : ℕ} (φ : Torus d → F)
    (hφ : ContDiff ℝ 1 (fun x : SpatialVector d ↦ φ (torusProjection d x)))
    (x : SpatialVector d) :
    HasFDerivAt (fun z : SpatialVector d ↦ φ (torusProjection d z))
      (spatialDerivative φ (torusProjection d x)) x := by
  rw [spatialDerivative_projection]
  exact ((hφ.differentiable (by simp)) x).hasFDerivAt

/-- C¹ regularity of the actual Euclidean lift implies continuity on the torus.
-/
theorem continuous_of_contDiff_torusLift_c1 {d : ℕ} (φ : Torus d → F)
    (hφ : ContDiff ℝ 1 (fun x : SpatialVector d ↦ φ (torusProjection d x))) :
    Continuous φ := by
  apply (torusProjection_isOpenQuotientMap d).continuous_comp_iff.mp
  exact hφ.continuous

/-- The descended spatial derivative of a C¹ actual lift is continuous
as a map into continuous linear maps with their operator norm. -/
theorem spatialDerivative_continuous_c1 {d : ℕ} (φ : Torus d → F)
    (hφ : ContDiff ℝ 1 (fun x : SpatialVector d ↦ φ (torusProjection d x))) :
    Continuous (spatialDerivative φ) := by
  apply (torusProjection_isOpenQuotientMap d).continuous_comp_iff.mp
  change Continuous (fun x : SpatialVector d ↦
    spatialDerivative φ (torusProjection d x))
  simpa only [spatialDerivative_projection] using
    hφ.continuous_fderiv (by simp)

/-- The spatial derivative of a C¹ actual lift has uniformly bounded
operator norm on the compact torus. Boundedness is derived from C¹ regularity.
-/
theorem spatialDerivative_norm_bounded_c1 {d : ℕ} (φ : Torus d → F)
    (hφ : ContDiff ℝ 1 (fun x : SpatialVector d ↦ φ (torusProjection d x))) :
    ∃ C : ℝ, ∀ y : Torus d, ‖spatialDerivative φ y‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Torus d))).exists_bound_of_continuousOn
      (spatialDerivative_continuous_c1 φ hφ).continuousOn
  exact ⟨C, fun y ↦ hC y (Set.mem_univ y)⟩


end Spatial

/-- The genuine derivative of a translated torus field is its descended
spatial derivative applied to the translating Euclidean direction. The
chosen representative is fixed and is never differentiated. -/
theorem torus_translate_hasDerivAt_c1 {d : ℕ} (f : Torus d → ℝ)
    (hf : ContDiff ℝ 1 (fun x : SpatialVector d => f (torusProjection d x)))
    (v : SpatialVector d) (y : Torus d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (torusProjection d (s • v) + y))
      (spatialDerivative f (torusProjection d (t • v) + y) v) t := by
  have hline : HasDerivAt (fun s : ℝ => s • v + torusRepresentative y) v t := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id t).smul_const v).add_const (torusRepresentative y)
  have hcomp := (spatialDerivative_hasFDerivAt_c1 f hf
    (t • v + torusRepresentative y)).comp_hasDerivAt t hline
  change HasDerivAt
    (fun s : ℝ => f (torusProjection d (s • v + torusRepresentative y)))
    (spatialDerivative f (torusProjection d (t • v + torusRepresentative y)) v) t at hcomp
  simpa only [map_add, torusProjection_representative] using hcomp

/-- The integral of an actual periodic spatial derivative is zero. The
derivative-interchange hypotheses follow from C¹ regularity and compactness.
-/
theorem integral_spatialDerivative_eq_zero_c1 {d : ℕ} (f : Torus d → ℝ)
    (hf : ContDiff ℝ 1 (fun x : SpatialVector d => f (torusProjection d x)))
    (v : SpatialVector d) :
    (∫ y : Torus d, spatialDerivative f y v ∂torusVolume d) = 0 := by
  let F : ℝ → Torus d → ℝ := fun t y => f (torusProjection d (t • v) + y)
  let F' : ℝ → Torus d → ℝ := fun t y =>
    spatialDerivative f (torusProjection d (t • v) + y) v
  have hfc : Continuous f := continuous_of_contDiff_torusLift_c1 f hf
  have hdc : Continuous (spatialDerivative f) := spatialDerivative_continuous_c1 f hf
  have htranslate (t : ℝ) :
      Continuous (fun y : Torus d => torusProjection d (t • v) + y) := by
    have h :=
      ((continuous_const : Continuous (fun _ : Torus d => torusProjection d (t • v))).add
        (continuous_id : Continuous (id : Torus d → Torus d)))
    have heq : ((fun _ : Torus d => torusProjection d (t • v)) + id) =
        fun y : Torus d => torusProjection d (t • v) + y := by
      funext y
      rfl
    rw [heq] at h
    exact h
  have hF (t : ℝ) : Continuous (F t) := by
    have h := (hfc.comp (htranslate t) :)
    simpa only [F, Function.comp_def] using h
  have hF' (t : ℝ) : Continuous (F' t) := by
    have h := ((hdc.comp (htranslate t)).clm_apply
      (continuous_const : Continuous (fun _ : Torus d => v)) :)
    simpa only [F', Function.comp_def] using h
  obtain ⟨C, hC⟩ := spatialDerivative_norm_bounded_c1 f hf
  have hbound : ∀ᵐ y ∂torusVolume d, ∀ t ∈ (Set.univ : Set ℝ),
      ‖F' t y‖ ≤ C * ‖v‖ := by
    filter_upwards with y
    intro t _ht
    exact ((spatialDerivative f (torusProjection d (t • v) + y)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg v))
  have hdiff : ∀ᵐ y ∂torusVolume d, ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun s : ℝ => F s y) (F' t y) t := by
    filter_upwards with y
    intro t _ht
    exact torus_translate_hasDerivAt_c1 f hf v y t
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := torusVolume d) (F := F) (F' := F') (x₀ := (0 : ℝ))
    (s := Set.univ) (bound := fun _ : Torus d => C * ‖v‖)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (continuous_torus_integrable (F 0) (hF 0))
    (hF' 0).aestronglyMeasurable hbound (integrable_const _) hdiff
  have hconstant : (fun t : ℝ => ∫ y : Torus d, F t y ∂torusVolume d) =
      fun _ : ℝ => ∫ y : Torus d, f y ∂torusVolume d := by
    funext t
    exact torus_integral_translate f (torusProjection d (t • v))
  have hd := hmain.2
  rw [hconstant] at hd
  have hzero := hd.unique
    (hasDerivAt_const (0 : ℝ) (∫ y : Torus d, f y ∂torusVolume d))
  simpa only [F', zero_smul, map_zero, zero_add] using hzero

/-- The scalar product rule for the actual descended spatial derivative.
-/
theorem spatialDerivative_mul_apply_c1 {d : ℕ} (f g : Torus d → ℝ)
    (hf : ContDiff ℝ 1 (fun x : SpatialVector d => f (torusProjection d x)))
    (hg : ContDiff ℝ 1 (fun x : SpatialVector d => g (torusProjection d x)))
    (y : Torus d) (v : SpatialVector d) :
    spatialDerivative (fun x => f x * g x) y v =
      f y * spatialDerivative g y v + g y * spatialDerivative f y v := by
  unfold spatialDerivative
  rw [fderiv_fun_mul ((hf.differentiable (by simp)) (torusRepresentative y))
    ((hg.differentiable (by simp)) (torusRepresentative y))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    torusProjection_representative, smul_eq_mul]

/-- Periodic integration by parts in any constant Euclidean direction.
Both products are integrable because their actual torus functions are
continuous. Taking the direction to be a basis vector gives the coordinate
formula. -/
theorem spatial_integral_integrationByParts_c1 {d : ℕ} (f g : Torus d → ℝ)
    (hf : ContDiff ℝ 1 (fun x : SpatialVector d => f (torusProjection d x)))
    (hg : ContDiff ℝ 1 (fun x : SpatialVector d => g (torusProjection d x)))
    (v : SpatialVector d) :
    (∫ y : Torus d, f y * spatialDerivative g y v ∂torusVolume d) =
      -(∫ y : Torus d, g y * spatialDerivative f y v ∂torusVolume d) := by
  have hleft : Integrable (fun y : Torus d => f y * spatialDerivative g y v)
      (torusVolume d) := continuous_torus_integrable _
    ((continuous_of_contDiff_torusLift_c1 f hf).mul
      ((spatialDerivative_continuous_c1 g hg).clm_apply continuous_const))
  have hright : Integrable (fun y : Torus d => g y * spatialDerivative f y v)
      (torusVolume d) := continuous_torus_integrable _
    ((continuous_of_contDiff_torusLift_c1 g hg).mul
      ((spatialDerivative_continuous_c1 f hf).clm_apply continuous_const))
  have hzero := integral_spatialDerivative_eq_zero_c1 (fun y => f y * g y) (hf.mul hg) v
  simp_rw [spatialDerivative_mul_apply_c1 f g hf hg] at hzero
  rw [integral_add hleft hright] at hzero
  linarith

/-- Differentiating an actual Euclidean component agrees with evaluating
the descended vector derivative in that component. -/
theorem spatialDerivative_component_apply_c1 {d : ℕ} (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ 1 (fun x : SpatialVector d => g (torusProjection d x)))
    (i : Fin d) (y : Torus d) (v : SpatialVector d) :
    spatialDerivative (fun x => g x i) y v = (spatialDerivative g y v) i := by
  have hderiv : HasFDerivAt
      (fun x : SpatialVector d => g (torusProjection d x) i)
      ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).comp
        (fderiv ℝ (fun x : SpatialVector d => g (torusProjection d x))
          (torusRepresentative y))) (torusRepresentative y) :=
    (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).hasFDerivAt.comp _
      (((hg.differentiable (by simp)) (torusRepresentative y)).hasFDerivAt)
  unfold spatialDerivative
  rw [hderiv.fderiv]
  rfl

/-- The actual periodic gradient-divergence identity for C¹ spatial
fields, proved by finite coordinate integration by parts. -/
theorem spatial_integral_gradient_eq_neg_divergence_c1 {d : ℕ}
    (f : Torus d → ℝ) (g : Torus d → SpatialVector d)
    (hf : ContDiff ℝ 1 (fun x : SpatialVector d => f (torusProjection d x)))
    (hg : ContDiff ℝ 1 (fun x : SpatialVector d => g (torusProjection d x))) :
    (∫ y : Torus d, spatialDerivative f y (g y) ∂torusVolume d) =
      -(∫ y : Torus d, f y * spatialDivergence g y ∂torusVolume d) := by
  have hgcoord (i : Fin d) :
      ContDiff ℝ 1 (fun x : SpatialVector d => g (torusProjection d x) i) :=
    (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).contDiff.comp hg
  have hleft (i : Fin d) : Integrable (fun y : Torus d =>
      g y i * spatialDerivative f y (EuclideanSpace.single i (1 : ℝ)))
        (torusVolume d) := continuous_torus_integrable _
    ((continuous_of_contDiff_torusLift_c1 (fun y => g y i) (hgcoord i)).mul
      ((spatialDerivative_continuous_c1 f hf).clm_apply continuous_const))
  have hright (i : Fin d) : Integrable (fun y : Torus d =>
      f y * (spatialDerivative g y (EuclideanSpace.single i (1 : ℝ))) i)
        (torusVolume d) := continuous_torus_integrable _
    ((continuous_of_contDiff_torusLift_c1 f hf).mul
      ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous.comp
        ((spatialDerivative_continuous_c1 g hg).clm_apply continuous_const)))
  calc
    (∫ y : Torus d, spatialDerivative f y (g y) ∂torusVolume d) =
        ∫ y : Torus d, ∑ i : Fin d,
          g y i * spatialDerivative f y (EuclideanSpace.single i (1 : ℝ)) ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with y
      exact spatialDerivative_apply_eq_sum f y (g y)
    _ = ∑ i : Fin d, ∫ y : Torus d,
        g y i * spatialDerivative f y (EuclideanSpace.single i (1 : ℝ)) ∂torusVolume d :=
      integral_finsetSum Finset.univ (fun i _hi => hleft i)
    _ = ∑ i : Fin d, -(∫ y : Torus d,
        f y * (spatialDerivative g y (EuclideanSpace.single i (1 : ℝ))) i ∂torusVolume d) := by
      apply Finset.sum_congr rfl
      intro i _hi
      simpa only [spatialDerivative_component_apply_c1 g hg] using
        spatial_integral_integrationByParts_c1 (fun y => g y i) f (hgcoord i) hf
          (EuclideanSpace.single i (1 : ℝ))
    _ = -(∫ y : Torus d, ∑ i : Fin d,
        f y * (spatialDerivative g y (EuclideanSpace.single i (1 : ℝ))) i ∂torusVolume d) := by
      rw [Finset.sum_neg_distrib, integral_finsetSum Finset.univ (fun i _hi => hright i)]
    _ = -(∫ y : Torus d, f y * spatialDivergence g y ∂torusVolume d) := by
      simp only [spatialDivergence, Finset.mul_sum]

/-- A C¹ pointwise divergence-free field represents a genuinely
distributionally divergence-free element of the previously defined
gradient-kernel subspace. This is a proved implication, not a replacement
definition of that subspace. -/
theorem divergenceFree_mem_solenoidal_c1 {d : ℕ}
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ 1 (fun x : SpatialVector d => g (torusProjection d x)))
    (hdiv : ∀ y : Torus d, spatialDivergence g y = 0) :
    continuousFieldL2 g (continuous_of_contDiff_torusLift_c1 g hg) ∈ solenoidalSubspace d := by
  rw [mem_solenoidalSubspace_iff]
  intro f hf
  calc
    (∫ y : Torus d, spatialDerivative f y
        (continuousFieldL2 g (continuous_of_contDiff_torusLift_c1 g hg) y) ∂torusVolume d) =
        ∫ y : Torus d, spatialDerivative f y (g y) ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards [continuousFieldL2_coeFn_ae g (continuous_of_contDiff_torusLift_c1 g hg)]
        with y hy
      rw [hy]
    _ = -(∫ y : Torus d, f y * spatialDivergence g y ∂torusVolume d) :=
      spatial_integral_gradient_eq_neg_divergence_c1 f g (hf.of_le (by simp)) hg
    _ = 0 := by simp only [hdiv, mul_zero, integral_zero, neg_zero]


end AdmissibleEuler

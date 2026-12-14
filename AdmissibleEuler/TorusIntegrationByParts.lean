module

public import AdmissibleEuler.Solenoidal
public import AdmissibleEuler.SmoothTests
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-!
# Integration by parts for the actual periodic spatial derivatives

The product of the ordinary unit-circle volume measures is translation
invariant. Translating a smooth torus function along a Euclidean direction
therefore leaves its integral constant. The actual lift chain rule, together
with the previously proved uniform bound on the descended derivative,
justifies differentiation under this integral. Consequently each constant
directional derivative has integral zero.

Applying that result to a product gives periodic integration by parts. A
finite coordinate sum then proves the gradient-divergence identity for the
actual Euclidean spatial derivative and the actual product torus measure.
It follows that a smooth field with zero pointwise divergence determines an
element of the existing gradient-kernel solenoidal subspace.

No equivalence of pointwise and distributional divergence is assumed, and
no Fourier characterization, density theorem, or evolution theorem is
asserted here. The proof applies in every dimension, including the empty
coordinate product, and imposes no condition on the mean of a field.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped BigOperators ContDiff Topology

/-- Every continuous scalar field on the actual compact torus is genuinely
integrable for its finite product volume. -/
theorem continuous_torus_integrable {d : ℕ} (f : Torus d → ℝ)
    (hf : Continuous f) : Integrable f (torusVolume d) := by
  simpa only [integrableOn_univ] using
    hf.continuousOn.integrableOn_compact (μ := torusVolume d) isCompact_univ

/-- Translation invariance of the actual product measure, derived from its
coordinate measures rather than introduced as a new hypothesis. -/
theorem torus_integral_translate {d : ℕ} (f : Torus d → ℝ) (a : Torus d) :
    (∫ y : Torus d, f (a + y) ∂torusVolume d) = ∫ y : Torus d, f y ∂torusVolume d := by
  letI : (torusVolume d).IsAddLeftInvariant := by
    change (Measure.pi (fun _ : Fin d =>
      (volume : Measure (AddCircle (1 : ℝ))))).IsAddLeftInvariant
    infer_instance
  exact integral_add_left_eq_self f a

/-- The genuine derivative of a translated torus field is its descended
spatial derivative applied to the translating Euclidean direction. The
chosen representative is fixed and is never differentiated. -/
theorem torus_translate_hasDerivAt {d : ℕ} (f : Torus d → ℝ)
    (hf : ContDiff ℝ ∞ (fun x : SpatialVector d => f (torusProjection d x)))
    (v : SpatialVector d) (y : Torus d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (torusProjection d (s • v) + y))
      (spatialDerivative f (torusProjection d (t • v) + y) v) t := by
  have hline : HasDerivAt (fun s : ℝ => s • v + torusRepresentative y) v t := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id t).smul_const v).add_const (torusRepresentative y)
  have hcomp := (spatialDerivative_hasFDerivAt f hf
    (t • v + torusRepresentative y)).comp_hasDerivAt t hline
  change HasDerivAt
    (fun s : ℝ => f (torusProjection d (s • v + torusRepresentative y)))
    (spatialDerivative f (torusProjection d (t • v + torusRepresentative y)) v) t at hcomp
  simpa only [map_add, torusProjection_representative] using hcomp

/-- The integral of an actual periodic spatial derivative is zero. The
derivative-interchange hypotheses follow from smoothness and compactness.
-/
theorem integral_spatialDerivative_eq_zero {d : ℕ} (f : Torus d → ℝ)
    (hf : ContDiff ℝ ∞ (fun x : SpatialVector d => f (torusProjection d x)))
    (v : SpatialVector d) :
    (∫ y : Torus d, spatialDerivative f y v ∂torusVolume d) = 0 := by
  let F : ℝ → Torus d → ℝ := fun t y => f (torusProjection d (t • v) + y)
  let F' : ℝ → Torus d → ℝ := fun t y =>
    spatialDerivative f (torusProjection d (t • v) + y) v
  have hfc : Continuous f := continuous_of_contDiff_torusLift f hf
  have hdc : Continuous (spatialDerivative f) := spatialDerivative_continuous f hf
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
  obtain ⟨C, hC⟩ := spatialDerivative_norm_bounded f hf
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
    exact torus_translate_hasDerivAt f hf v y t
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
theorem spatialDerivative_mul_apply {d : ℕ} (f g : Torus d → ℝ)
    (hf : ContDiff ℝ ∞ (fun x : SpatialVector d => f (torusProjection d x)))
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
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
theorem spatial_integral_integrationByParts {d : ℕ} (f g : Torus d → ℝ)
    (hf : ContDiff ℝ ∞ (fun x : SpatialVector d => f (torusProjection d x)))
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (v : SpatialVector d) :
    (∫ y : Torus d, f y * spatialDerivative g y v ∂torusVolume d) =
      -(∫ y : Torus d, g y * spatialDerivative f y v ∂torusVolume d) := by
  have hleft : Integrable (fun y : Torus d => f y * spatialDerivative g y v)
      (torusVolume d) := continuous_torus_integrable _
    ((continuous_of_contDiff_torusLift f hf).mul
      ((spatialDerivative_continuous g hg).clm_apply continuous_const))
  have hright : Integrable (fun y : Torus d => g y * spatialDerivative f y v)
      (torusVolume d) := continuous_torus_integrable _
    ((continuous_of_contDiff_torusLift g hg).mul
      ((spatialDerivative_continuous f hf).clm_apply continuous_const))
  have hzero := integral_spatialDerivative_eq_zero (fun y => f y * g y) (hf.mul hg) v
  simp_rw [spatialDerivative_mul_apply f g hf hg] at hzero
  rw [integral_add hleft hright] at hzero
  linarith

/-- Evaluation of the descended scalar derivative in coordinates. This is
finite-dimensional linear algebra and does not assume smoothness. -/
theorem spatialDerivative_apply_eq_sum {d : ℕ} (f : Torus d → ℝ)
    (y : Torus d) (v : SpatialVector d) :
    spatialDerivative f y v = ∑ i : Fin d,
      v i * spatialDerivative f y (EuclideanSpace.single i (1 : ℝ)) := by
  classical
  have hv : (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    ext j
    change (EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ)
      (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) = v j
    simp [map_sum, PiLp.single_apply]
  calc
    spatialDerivative f y v = spatialDerivative f y
        (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) :=
      congrArg (spatialDerivative f y) hv.symm
    _ = ∑ i : Fin d, v i * spatialDerivative f y (EuclideanSpace.single i (1 : ℝ)) := by
      simp [map_sum]

/-- Differentiating an actual Euclidean component agrees with evaluating
the descended vector derivative in that component. -/
theorem spatialDerivative_component_apply {d : ℕ} (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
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

/-- The actual periodic gradient-divergence identity for smooth spatial
fields, proved by finite coordinate integration by parts. -/
theorem spatial_integral_gradient_eq_neg_divergence {d : ℕ}
    (f : Torus d → ℝ) (g : Torus d → SpatialVector d)
    (hf : ContDiff ℝ ∞ (fun x : SpatialVector d => f (torusProjection d x)))
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x))) :
    (∫ y : Torus d, spatialDerivative f y (g y) ∂torusVolume d) =
      -(∫ y : Torus d, f y * spatialDivergence g y ∂torusVolume d) := by
  have hgcoord (i : Fin d) :
      ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x) i) :=
    (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).contDiff.comp hg
  have hleft (i : Fin d) : Integrable (fun y : Torus d =>
      g y i * spatialDerivative f y (EuclideanSpace.single i (1 : ℝ)))
        (torusVolume d) := continuous_torus_integrable _
    ((continuous_of_contDiff_torusLift (fun y => g y i) (hgcoord i)).mul
      ((spatialDerivative_continuous f hf).clm_apply continuous_const))
  have hright (i : Fin d) : Integrable (fun y : Torus d =>
      f y * (spatialDerivative g y (EuclideanSpace.single i (1 : ℝ))) i)
        (torusVolume d) := continuous_torus_integrable _
    ((continuous_of_contDiff_torusLift f hf).mul
      ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous.comp
        ((spatialDerivative_continuous g hg).clm_apply continuous_const)))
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
      simpa only [spatialDerivative_component_apply g hg] using
        spatial_integral_integrationByParts (fun y => g y i) f (hgcoord i) hf
          (EuclideanSpace.single i (1 : ℝ))
    _ = -(∫ y : Torus d, ∑ i : Fin d,
        f y * (spatialDerivative g y (EuclideanSpace.single i (1 : ℝ))) i ∂torusVolume d) := by
      rw [Finset.sum_neg_distrib, integral_finsetSum Finset.univ (fun i _hi => hright i)]
    _ = -(∫ y : Torus d, f y * spatialDivergence g y ∂torusVolume d) := by
      simp only [spatialDivergence, Finset.mul_sum]

/-- A smooth pointwise divergence-free field represents a genuinely
distributionally divergence-free element of the previously defined
gradient-kernel subspace. This is a proved implication, not a replacement
definition of that subspace. -/
theorem smooth_divergenceFree_mem_solenoidal {d : ℕ}
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (hdiv : ∀ y : Torus d, spatialDivergence g y = 0) :
    continuousFieldL2 g (continuous_of_contDiff_torusLift g hg) ∈ solenoidalSubspace d := by
  rw [mem_solenoidalSubspace_iff]
  intro f hf
  calc
    (∫ y : Torus d, spatialDerivative f y
        (continuousFieldL2 g (continuous_of_contDiff_torusLift g hg) y) ∂torusVolume d) =
        ∫ y : Torus d, spatialDerivative f y (g y) ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards [continuousFieldL2_coeFn_ae g (continuous_of_contDiff_torusLift g hg)]
        with y hy
      rw [hy]
    _ = -(∫ y : Torus d, f y * spatialDivergence g y ∂torusVolume d) :=
      spatial_integral_gradient_eq_neg_divergence f g hf hg
    _ = 0 := by simp only [hdiv, mul_zero, integral_zero, neg_zero]

end AdmissibleEuler

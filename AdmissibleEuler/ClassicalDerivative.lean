module

public import AdmissibleEuler.ClassicalEuler
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Actual derivatives on a finite closed C¹ cylinder

The time derivative at the two boundary times is defined within the source
closed interval. It depends only on the source field on that interval and
agrees with the ordinary time derivative at every interior time.

The full derivative within the lifted closed cylinder is continuous because
the cylinder is a set of unique differentiability. Composing with the time
and spatial coordinate inclusions identifies its components with the actual
within-time derivative and the existing spatial derivative. Their continuity
then descends through the torus quotient, with time kept in the source
closed interval. Compactness supplies a genuine uniform spatial operator
norm bound including both endpoints.

No derivative of an exterior extension, higher regularity, or additional
condition on a classical solution is assumed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped ContDiff Topology

/-- The actual time derivative within the source closed interval. At an
endpoint this is the one-sided derivative determined by that interval. -/
def timeDerivativeWithin {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : ℝ → Torus d → F) (T t : ℝ) (x : Torus d) : F :=
  derivWithin (fun s : ℝ => U s x) (Icc (0 : ℝ) T) t

/-- At every interior time the within derivative is exactly the existing
ordinary time derivative. This identity itself needs no regularity premise.
-/
theorem timeDerivativeWithin_eq_timeDerivative {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : ℝ → Torus d → F) (T t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (x : Torus d) :
    timeDerivativeWithin U T t x = timeDerivative U t x := by
  exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

section Derivatives

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : ℝ → Torus d → F} {T : ℝ}

/-- Every time slice has its actual derivative within the source interval,
including at the endpoints. Only closed-cylinder C¹ regularity is used. -/
theorem IsC1SpaceTimeOn.timeDerivativeWithin_hasDerivWithinAt
    (hU : IsC1SpaceTimeOn U T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Torus d) :
    HasDerivWithinAt (fun s : ℝ => U s x) (timeDerivativeWithin U T t x)
      (Icc (0 : ℝ) T) t := by
  have hslice : ContDiffOn ℝ 1
      (fun s : ℝ => U s (torusProjection d (torusRepresentative x)))
      (Icc (0 : ℝ) T) :=
    hU.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs, mem_univ (torusRepresentative x)⟩)
  simpa only [timeDerivativeWithin, torusProjection_representative] using
    (hslice.differentiableOn_one t ht).hasDerivWithinAt

/-- On the open source interval the same within derivative is an ordinary
actual derivative. No exterior values are used to establish it. -/
theorem IsC1SpaceTimeOn.timeDerivativeWithin_hasDerivAt
    (hU : IsC1SpaceTimeOn U T) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (x : Torus d) :
    HasDerivAt (fun s : ℝ => U s x) (timeDerivativeWithin U T t x) t :=
  (hU.timeDerivativeWithin_hasDerivWithinAt t ⟨ht.1.le, ht.2.le⟩ x).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

private theorem cylinderFDerivWithin_continuous
    (hU : IsC1SpaceTimeOn U T) (hT : 0 < T) :
    Continuous (fun q : Icc (0 : ℝ) T × SpatialVector d =>
      fderivWithin ℝ
        (fun p : ℝ × SpatialVector d => U p.1 (torusProjection d p.2))
        (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d))) (q.1, q.2)) := by
  have hunique : UniqueDiffOn ℝ
      (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d))) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hc := hU.continuousOn_fderivWithin hunique (by simp)
  exact hc.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun q => ⟨q.1.property, mem_univ q.2⟩)

private theorem timeDerivativeWithin_projection_eq
    (hU : IsC1SpaceTimeOn U T) (hT : 0 < T)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : SpatialVector d) :
    timeDerivativeWithin U T t (torusProjection d x) =
      (fderivWithin ℝ
        (fun p : ℝ × SpatialVector d => U p.1 (torusProjection d p.2))
        (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d))) (t, x))
        ((1 : ℝ), (0 : SpatialVector d)) := by
  have hd := (hU.differentiableOn_one (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s : ℝ => (s, x))
      ((1 : ℝ), (0 : SpatialVector d)) (Icc (0 : ℝ) T) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
  have hcomp := hd.comp_hasDerivWithinAt t hline
    (fun s hs => ⟨hs, mem_univ x⟩)
  exact hcomp.derivWithin ((uniqueDiffOn_Icc hT) t ht)

/-- The actual within-time derivative is jointly continuous on the closed
time interval times the torus, including both endpoint values. -/
theorem IsC1SpaceTimeOn.timeDerivativeWithin_continuous
    (hU : IsC1SpaceTimeOn U T) (hT : 0 < T) :
    Continuous (fun q : Icc (0 : ℝ) T × Torus d =>
      timeDerivativeWithin U T q.1 q.2) := by
  apply (IsOpenQuotientMap.id.prodMap
    (torusProjection_isOpenQuotientMap d)).continuous_comp_iff.mp
  change Continuous (fun q : Icc (0 : ℝ) T × SpatialVector d =>
    timeDerivativeWithin U T q.1 (torusProjection d q.2))
  have heq :
      (fun q : Icc (0 : ℝ) T × SpatialVector d =>
        timeDerivativeWithin U T q.1 (torusProjection d q.2)) =
      (fun q : Icc (0 : ℝ) T × SpatialVector d =>
        (fderivWithin ℝ
          (fun p : ℝ × SpatialVector d => U p.1 (torusProjection d p.2))
          (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d))) (q.1, q.2))
          ((1 : ℝ), (0 : SpatialVector d))) :=
    funext fun q => timeDerivativeWithin_projection_eq hU hT q.1 q.1.property q.2
  rw [heq]
  exact (cylinderFDerivWithin_continuous hU hT).clm_apply continuous_const

private theorem spatialDerivative_projection_eq_within
    (hU : IsC1SpaceTimeOn U T)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : SpatialVector d) :
    spatialDerivative (U t) (torusProjection d x) =
      (fderivWithin ℝ
        (fun p : ℝ × SpatialVector d => U p.1 (torusProjection d p.2))
        (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d))) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (SpatialVector d)) := by
  have hd := (hU.differentiableOn_one (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have hcomp := hd.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    (Filter.Eventually.of_forall fun y => ⟨ht, mem_univ y⟩)
  rw [spatialDerivative_projection]
  exact hcomp.fderiv

/-- The actual spatial derivative is jointly continuous on the source
closed cylinder. Spatial differentiation remains unrestricted at the time
endpoints, since the spatial coordinate has no boundary. -/
theorem IsC1SpaceTimeOn.spatialDerivative_continuous
    (hU : IsC1SpaceTimeOn U T) (hT : 0 < T) :
    Continuous (fun q : Icc (0 : ℝ) T × Torus d =>
      spatialDerivative (U q.1) q.2) := by
  apply (IsOpenQuotientMap.id.prodMap
    (torusProjection_isOpenQuotientMap d)).continuous_comp_iff.mp
  change Continuous (fun q : Icc (0 : ℝ) T × SpatialVector d =>
    spatialDerivative (U q.1) (torusProjection d q.2))
  have heq :
      (fun q : Icc (0 : ℝ) T × SpatialVector d =>
        spatialDerivative (U q.1) (torusProjection d q.2)) =
      (fun q : Icc (0 : ℝ) T × SpatialVector d =>
        (fderivWithin ℝ
          (fun p : ℝ × SpatialVector d => U p.1 (torusProjection d p.2))
          (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d))) (q.1, q.2)).comp
          (ContinuousLinearMap.inr ℝ ℝ (SpatialVector d))) :=
    funext fun q => spatialDerivative_projection_eq_within hU q.1 q.1.property q.2
  rw [heq]
  exact (cylinderFDerivWithin_continuous hU hT).clm_comp continuous_const

/-- Compactness yields one nonnegative operator-norm bound for the actual
spatial derivative at every point of the source closed cylinder. -/
theorem IsC1SpaceTimeOn.spatialDerivative_norm_bounded
    (hU : IsC1SpaceTimeOn U T) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Torus d,
      ‖spatialDerivative (U t) x‖ ≤ C := by
  letI : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (univ : Set (Icc (0 : ℝ) T × Torus d))).exists_bound_of_continuousOn
      (hU.spatialDerivative_continuous hT).continuousOn
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  intro t ht x
  exact (hC (⟨t, ht⟩, x) (mem_univ _)).trans (le_max_left C 0)

end Derivatives

end AdmissibleEuler

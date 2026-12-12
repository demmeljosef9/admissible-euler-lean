module

public import AdmissibleEuler.SmoothTests
public import AdmissibleEuler.LocalizedPotential
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth periodization of actual Euclidean fields

The integer lattice is represented by coordinate vectors in the existing
Euclidean `SpatialVector d`. Compact support proves that only finitely many
integer translates contribute in a neighborhood of each point. The
periodization is therefore a genuine locally finite sum, and its smoothness
and derivative identities follow from ordinary finite sums.

Integer-shift invariance and the actual fibers of `torusProjection` give a
field on `Torus d`, with an exact pullback identity. The canonical
representative is used only to define its value, never as a smooth map.
Spatial differentiation and divergence commute with this construction.

This increment allows arbitrary compact Euclidean support. It does not
assert nonoverlap of translates, an integral-transfer formula, or a joint
time-dependent gluing theorem. Those require the corresponding chart or
parameter arguments in the subsequent local-oscillation construction.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.TorusPeriodization

open Filter Function Set
open scoped BigOperators ContDiff Topology

variable {d : ℕ}

/-- The actual integer-coordinate lattice, embedded in Euclidean space. -/
def integerShift (d : ℕ) : (Fin d → ℤ) →+ SpatialVector d where
  toFun n := WithLp.toLp 2 (fun i ↦ (n i : ℝ))
  map_zero' := by
    ext i
    simp
  map_add' m n := by
    ext i
    simp

@[simp]
theorem integerShift_apply (n : Fin d → ℤ) (i : Fin d) :
    integerShift d n i = (n i : ℝ) := rfl

/-- Every integer-coordinate shift projects to zero on the actual torus. -/
@[simp]
theorem torusProjection_integerShift (n : Fin d → ℤ) :
    torusProjection d (integerShift d n) = 0 := by
  funext i
  change ((n i : ℝ) : AddCircle (1 : ℝ)) = 0
  apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
  exact ⟨n i, by simp [zsmul_eq_mul]⟩

/-- Equality in the actual product quotient is exactly an integer-coordinate
translation of Euclidean representatives. -/
theorem torusProjection_eq_iff_exists_integerShift (x y : SpatialVector d) :
    torusProjection d x = torusProjection d y ↔
      ∃ n : Fin d → ℤ, y = x + integerShift d n := by
  constructor
  · intro hxy
    have hex (i : Fin d) : ∃ n : ℤ, (n : ℝ) = y i - x i := by
      have hzero : ((y i - x i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        change (y i : AddCircle (1 : ℝ)) - (x i : AddCircle (1 : ℝ)) = 0
        exact sub_eq_zero.mpr (congrFun hxy i).symm
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hzero
      exact ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn⟩
    choose n hn using hex
    refine ⟨n, ?_⟩
    ext i
    change y i = x i + (n i : ℝ)
    rw [hn i]
    abel
  · rintro ⟨n, rfl⟩
    rw [map_add, torusProjection_integerShift, add_zero]

private theorem finite_integerShift_norm_le (R : ℝ) :
    {n : Fin d → ℤ | ‖integerShift d n‖ ≤ R}.Finite := by
  refine (Set.Finite.pi' (fun _ : Fin d ↦
    Set.finite_Icc (-⌈R⌉ : ℤ) ⌈R⌉)).subset ?_
  intro n hn i
  have hi : |(n i : ℝ)| ≤ R := by
    simpa only [integerShift_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (integerShift d n) i).trans hn
  have hceil : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
  constructor
  · exact_mod_cast (neg_le_neg hceil).trans (abs_le.mp hi).1
  · exact_mod_cast ((abs_le.mp hi).2.trans hceil)

section Fields

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compact support supplies local finiteness of the actual translated
supports. The finite bound is proved from Euclidean coordinate norms. -/
theorem translated_support_locallyFinite {f : SpatialVector d → F}
    (hs : HasCompactSupport f) :
    LocallyFinite (fun n : Fin d → ℤ ↦
      Function.support (fun x : SpatialVector d ↦ f (x + integerShift d n))) := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.exists_norm_le
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x (by norm_num), ?_⟩
  refine (finite_integerShift_norm_le (d := d) (R + ‖x‖ + 1)).subset ?_
  rintro n ⟨y, hfy, hy⟩
  have hinside : y + integerShift d n ∈ tsupport f := subset_tsupport f hfy
  have hdist : ‖y - x‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hyNorm : ‖y‖ ≤ ‖x‖ + 1 := by
    calc
      ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + ‖x‖ := add_le_add hdist.le le_rfl
      _ = ‖x‖ + 1 := add_comm _ _
  calc
    ‖integerShift d n‖ = ‖(y + integerShift d n) - y‖ := by
      rw [add_sub_cancel_left]
    _ ≤ ‖y + integerShift d n‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ R + (‖x‖ + 1) := add_le_add (hR _ hinside) hyNorm
    _ = R + ‖x‖ + 1 := by ring

/-- The sum of all integer translates. For compactly supported fields,
`periodicSum_hasFiniteSupport` proves this is an actual finite sum at each
point. For a smooth input, local finiteness makes the sum smooth. -/
def periodicSum (f : SpatialVector d → F) (x : SpatialVector d) : F :=
  ∑ᶠ n : Fin d → ℤ, f (x + integerShift d n)

/-- Compact support proves finiteness of the pointwise translated sum. -/
theorem periodicSum_hasFiniteSupport {f : SpatialVector d → F}
    (hs : HasCompactSupport f) (x : SpatialVector d) :
    HasFiniteSupport (fun n : Fin d → ℤ ↦ f (x + integerShift d n)) :=
  (translated_support_locallyFinite hs).point_finite x

/-- Reindexing the lattice gives exact integer-translation invariance. -/
theorem periodicSum_add_integerShift (f : SpatialVector d → F)
    (x : SpatialVector d) (m : Fin d → ℤ) :
    periodicSum f (x + integerShift d m) = periodicSum f x := by
  unfold periodicSum
  refine finsum_eq_of_bijective (fun n : Fin d → ℤ ↦ m + n)
    (Equiv.addLeft m).bijective ?_
  intro n
  rw [map_add, add_assoc]

/-- The periodization is constant on every actual quotient fiber. -/
theorem periodicSum_eq_of_projection_eq (f : SpatialVector d → F)
    {x y : SpatialVector d} (hxy : torusProjection d x = torusProjection d y) :
    periodicSum f x = periodicSum f y := by
  obtain ⟨n, rfl⟩ := (torusProjection_eq_iff_exists_integerShift x y).mp hxy
  exact (periodicSum_add_integerShift f x n).symm

/-- Smoothness follows from a genuinely finite sum on each neighborhood. -/
theorem periodicSum_contDiff {f : SpatialVector d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ContDiff ℝ ∞ (periodicSum f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨s, heq⟩ := finsum_eventually_eq_sum (translated_support_locallyFinite hs) x
  have hsum : ContDiff ℝ ∞ (fun y : SpatialVector d ↦
      ∑ n ∈ s, f (y + integerShift d n)) :=
    ContDiff.sum (fun n _ ↦ hf.comp (contDiff_id.add contDiff_const))
  exact hsum.contDiffAt.congr_of_eventuallyEq heq

/-- The actual torus field obtained from the periodic sum. -/
def periodize (f : SpatialVector d → F) (y : Torus d) : F :=
  periodicSum f (torusRepresentative y)

/-- Pulling the descended field back to Euclidean space returns the exact
lattice sum, independently of the chosen canonical representative. -/
@[simp]
theorem periodize_projection (f : SpatialVector d → F) (x : SpatialVector d) :
    periodize f (torusProjection d x) = periodicSum f x :=
  periodicSum_eq_of_projection_eq f
    (torusProjection_representative (torusProjection d x))

/-- The actual Euclidean lift of the descended field is smooth. -/
theorem periodize_lift_contDiff {f : SpatialVector d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun x : SpatialVector d ↦ periodize f (torusProjection d x)) := by
  simpa only [periodize_projection] using periodicSum_contDiff hf hs

/-- The descended field is continuous on the actual compact torus. -/
theorem periodize_continuous {f : SpatialVector d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : Continuous (periodize f) :=
  continuous_of_contDiff_torusLift (periodize f) (periodize_lift_contDiff hf hs)

/-- The genuine Fréchet derivative commutes with the locally finite sum.
Differentiability and compact support suffice for this first derivative. -/
theorem fderiv_periodicSum {f : SpatialVector d → F}
    (hf : Differentiable ℝ f) (hs : HasCompactSupport f) (x : SpatialVector d) :
    fderiv ℝ (periodicSum f) x = periodicSum (fderiv ℝ f) x := by
  obtain ⟨s, hsupport⟩ := (translated_support_locallyFinite hs).exists_finset_support x
  have heq : periodicSum f =ᶠ[𝓝 x]
      (fun y : SpatialVector d ↦ ∑ n ∈ s, f (y + integerShift d n)) :=
    hsupport.mono (fun y hy ↦ finsum_eq_sum_of_support_subset _ hy)
  have hdiff (n : Fin d → ℤ) :
      DifferentiableAt ℝ (fun y : SpatialVector d ↦ f (y + integerShift d n)) x :=
    (hf (x + integerShift d n)).comp x (differentiableAt_id.add_const _)
  calc
    fderiv ℝ (periodicSum f) x =
        fderiv ℝ (fun y : SpatialVector d ↦ ∑ n ∈ s, f (y + integerShift d n)) x :=
      heq.fderiv_eq
    _ = ∑ n ∈ s, fderiv ℝ f (x + integerShift d n) := by
      rw [fderiv_fun_sum (fun n _ ↦ hdiff n)]
      simp only [fderiv_comp_add_right]
    _ = periodicSum (fderiv ℝ f) x := by
      symm
      apply finsum_eq_sum_of_support_subset
      intro n hn
      by_contra hnmem
      have hz : (fun y : SpatialVector d ↦ f (y + integerShift d n)) =ᶠ[𝓝 x]
          (fun _ ↦ (0 : F)) := by
        filter_upwards [hsupport] with y hy
        by_contra hne
        exact hnmem (hy hne)
      have hderiv : fderiv ℝ f (x + integerShift d n) = 0 := by
        calc
          fderiv ℝ f (x + integerShift d n) =
              fderiv ℝ (fun y : SpatialVector d ↦ f (y + integerShift d n)) x :=
            (fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) (integerShift d n)).symm
          _ = fderiv ℝ (fun _ : SpatialVector d ↦ (0 : F)) x := hz.fderiv_eq
          _ = 0 := by simp
      exact hn hderiv

/-- The previously defined actual torus spatial derivative commutes with
periodization. The regularity premise is differentiability of the original
field; its periodization's derivative identity and periodicity are proved. -/
theorem spatialDerivative_periodize {f : SpatialVector d → F}
    (hf : Differentiable ℝ f) (hs : HasCompactSupport f) (y : Torus d) :
    spatialDerivative (periodize f) y = periodize (fderiv ℝ f) y := by
  unfold spatialDerivative
  simp_rw [periodize_projection]
  exact fderiv_periodicSum hf hs (torusRepresentative y)

end Fields

private def derivativeTrace (d : ℕ) :
    (SpatialVector d →L[ℝ] SpatialVector d) →+ ℝ where
  toFun L := ∑ i : Fin d, (L (EuclideanSpace.single i (1 : ℝ))) i
  map_zero' := by simp
  map_add' A B := by
    simp only [ContinuousLinearMap.add_apply, PiLp.add_apply, Finset.sum_add_distrib]

/-- Spatial divergence commutes with the actual periodization. This uses
finite support of the translated derivative, not an interchange of
unproved convergent series. -/
theorem spatialDivergence_periodize {f : SpatialVector d → SpatialVector d}
    (hf : Differentiable ℝ f) (hs : HasCompactSupport f) (y : Torus d) :
    AdmissibleEuler.spatialDivergence (periodize f) y =
      periodize (LocalizedPotential.divergence f) y := by
  unfold AdmissibleEuler.spatialDivergence
  rw [spatialDerivative_periodize hf hs]
  change derivativeTrace d
      (∑ᶠ n : Fin d → ℤ, fderiv ℝ f (torusRepresentative y + integerShift d n)) =
    ∑ᶠ n : Fin d → ℤ,
      derivativeTrace d (fderiv ℝ f (torusRepresentative y + integerShift d n))
  exact (derivativeTrace d).map_finsum
    (periodicSum_hasFiniteSupport (hs.fderiv ℝ) (torusRepresentative y))

/-- A compactly supported Euclidean divergence-free field descends to an
actual divergence-free torus field. -/
theorem spatialDivergence_periodize_eq_zero {f : SpatialVector d → SpatialVector d}
    (hf : Differentiable ℝ f) (hs : HasCompactSupport f)
    (hdiv : ∀ x, LocalizedPotential.divergence f x = 0) (y : Torus d) :
    AdmissibleEuler.spatialDivergence (periodize f) y = 0 := by
  rw [spatialDivergence_periodize hf hs]
  simp [periodize, periodicSum, hdiv]

end AdmissibleEuler.TorusPeriodization

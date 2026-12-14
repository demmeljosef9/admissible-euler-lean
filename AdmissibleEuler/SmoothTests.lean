module

public import AdmissibleEuler.TorusRegularity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth tests and their actual time derivatives

This module implements the proposed smooth-lift representation of the tests
in Definition 1. A space-time test is an actual function on real time and the
torus. Its Euclidean lift is smooth, and it vanishes after a positive upper
time cutoff. In particular, it is allowed to be nonzero at time zero.

Time differentiation uses `deriv` on the real time variable. Smoothness of the
joint lift supplies the actual derivative, its joint continuity, and uniform
bounds on compact time intervals. Spatial divergence is the coordinate trace
of the existing descended spatial derivative in the standard Euclidean basis.

The correspondence with the manuscript's full test class still requires the
smooth-extension interpretation at time zero. No weak Euler predicate or
integrability assertion is introduced here.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open scoped BigOperators ContDiff Filter Topology

/-- A smooth scalar test on the torus, expressed through its actual Euclidean
lift. The regularity index is smooth `∞`, not analytic `ω`. -/
def IsSmoothScalarTest {d : ℕ} (ψ : Torus d → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun x : SpatialVector d ↦ ψ (torusProjection d x))

/-- A function has an upper time cutoff if it is identically zero at and
after one positive time. No condition near time zero is imposed. -/
def HasUpperTimeCutoff {d : ℕ} {F : Type*} [Zero F]
    (φ : ℝ → Torus d → F) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t → ∀ y, φ t y = 0

section Regularity

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint smoothness in real time and the actual Euclidean spatial lift. -/
def IsSmoothSpaceTime (φ : ℝ → Torus d → F) : Prop :=
  ContDiff ℝ ∞
    (fun p : ℝ × SpatialVector d ↦ φ p.1 (torusProjection d p.2))

/-- The actual scalar-time derivative, with values in the target vector space.
The following derivative theorem supplies existence under joint smoothness. -/
def timeDerivative (φ : ℝ → Torus d → F) (t : ℝ) (y : Torus d) : F :=
  deriv (fun s : ℝ ↦ φ s y) t

/-- A jointly smooth lift restricts to a smooth spatial lift at every time. -/
theorem IsSmoothSpaceTime.contDiff_space {φ : ℝ → Torus d → F}
    (hφ : IsSmoothSpaceTime φ) (t : ℝ) :
    ContDiff ℝ ∞ (fun x : SpatialVector d ↦ φ t (torusProjection d x)) := by
  exact ContDiff.comp₂ hφ contDiff_const contDiff_id

/-- A jointly smooth lift restricts to a smooth function of time at every
torus point. A representative is fixed here, never differentiated. -/
theorem IsSmoothSpaceTime.contDiff_time {φ : ℝ → Torus d → F}
    (hφ : IsSmoothSpaceTime φ) (y : Torus d) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ φ t y) := by
  have hslice : ContDiff ℝ ∞ (fun t : ℝ ↦
      φ t (torusProjection d (torusRepresentative y))) :=
    ContDiff.comp₂ hφ contDiff_id contDiff_const
  simpa only [torusProjection_representative] using hslice

/-- Joint continuity descends from the actual smooth lift. -/
theorem IsSmoothSpaceTime.continuous {φ : ℝ → Torus d → F}
    (hφ : IsSmoothSpaceTime φ) :
    Continuous (fun p : ℝ × Torus d ↦ φ p.1 p.2) := by
  apply (spaceTimeProjection_isOpenQuotientMap d).continuous_comp_iff.mp
  exact ContDiff.continuous hφ

/-- A smooth test has a uniform norm bound on every closed compact time
interval times the torus. -/
theorem IsSmoothSpaceTime.norm_bounded_on_Icc {φ : ℝ → Torus d → F}
    (hφ : IsSmoothSpaceTime φ) (T : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y : Torus d, ‖φ t y‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).prod
      (isCompact_univ : IsCompact (Set.univ : Set (Torus d)))).exists_bound_of_continuousOn
        hφ.continuous.continuousOn
  exact ⟨C, fun t ht y ↦ hC (t, y) ⟨ht, Set.mem_univ y⟩⟩

/-- Joint smoothness proves that `timeDerivative` is the actual derivative
at every real time, including time zero. -/
theorem timeDerivative_hasDerivAt (φ : ℝ → Torus d → F)
    (hφ : IsSmoothSpaceTime φ) (t : ℝ) (y : Torus d) :
    HasDerivAt (fun s : ℝ ↦ φ s y) (timeDerivative φ t y) t := by
  exact (((hφ.contDiff_time y).differentiable (by simp)) t).hasDerivAt

/-- Joint continuity of the actual time derivative follows from the jointly
smooth lift and the open quotient map. -/
theorem timeDerivative_joint_continuous (φ : ℝ → Torus d → F)
    (hφ : IsSmoothSpaceTime φ) :
    Continuous (fun p : ℝ × Torus d ↦ timeDerivative φ p.1 p.2) := by
  have hfamily : ContDiff ℝ ∞
      (fun p : (ℝ × SpatialVector d) × ℝ ↦
        φ p.2 (torusProjection d p.1.2)) :=
    ContDiff.comp₂ hφ contDiff_snd contDiff_fst.snd
  have hpartial : Continuous (fun p : ℝ × SpatialVector d ↦
      fderiv ℝ (fun s : ℝ ↦ φ s (torusProjection d p.2)) p.1) :=
    Continuous.fderiv
      (f := fun p : ℝ × SpatialVector d ↦
        fun s : ℝ ↦ φ s (torusProjection d p.2))
      (g := fun p : ℝ × SpatialVector d ↦ p.1)
      hfamily continuous_fst (by simp)
  apply (spaceTimeProjection_isOpenQuotientMap d).continuous_comp_iff.mp
  change Continuous (fun p : ℝ × SpatialVector d ↦
    timeDerivative φ p.1 (torusProjection d p.2))
  exact hpartial.clm_apply
    (continuous_const : Continuous (fun _ : ℝ × SpatialVector d ↦ (1 : ℝ)))

/-- The actual time derivative is uniformly bounded on `[0, T]` times the
torus. This bound is derived, not included in the test definition. -/
theorem timeDerivative_norm_bounded_on_Icc (φ : ℝ → Torus d → F)
    (hφ : IsSmoothSpaceTime φ) (T : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y : Torus d,
      ‖timeDerivative φ t y‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).prod
      (isCompact_univ : IsCompact (Set.univ : Set (Torus d)))).exists_bound_of_continuousOn
        (timeDerivative_joint_continuous φ hφ).continuousOn
  exact ⟨C, fun t ht y ↦ hC (t, y) ⟨ht, Set.mem_univ y⟩⟩

/-- A spatially constant function has zero descended spatial derivative. -/
@[simp]
theorem spatialDerivative_const (c : F) (y : Torus d) :
    spatialDerivative (fun _ : Torus d ↦ c) y = 0 := by
  simp [spatialDerivative]

/-- An upper time cutoff for the test gives an upper time cutoff for its
spatial derivative, using the same cutoff time. -/
theorem HasUpperTimeCutoff.spatialDerivative {φ : ℝ → Torus d → F}
    (hφ : HasUpperTimeCutoff φ) :
    HasUpperTimeCutoff (fun t y ↦ AdmissibleEuler.spatialDerivative (φ t) y) := by
  obtain ⟨T, hT, hzero⟩ := hφ
  refine ⟨T, hT, ?_⟩
  intro t ht y
  have hconst : φ t = fun _ : Torus d ↦ (0 : F) := funext (hzero t ht)
  simp only [hconst, spatialDerivative_const]

/-- An upper time cutoff also gives one for the time derivative. Increasing
the cutoff by one keeps the proof inside an open interval where the test is
identically zero; no differentiability premise is needed for this identity.
-/
theorem HasUpperTimeCutoff.timeDerivative {φ : ℝ → Torus d → F}
    (hφ : HasUpperTimeCutoff φ) : HasUpperTimeCutoff (timeDerivative φ) := by
  obtain ⟨T, hT, hzero⟩ := hφ
  refine ⟨T + 1, lt_trans hT (lt_add_one T), ?_⟩
  intro t ht y
  have hTt : T < t := lt_of_lt_of_le (lt_add_one T) ht
  have hlocal : (fun s : ℝ ↦ φ s y) =ᶠ[𝓝 t] (fun _ : ℝ ↦ (0 : F)) := by
    filter_upwards [Ioi_mem_nhds hTt] with s hs
    exact hzero s (le_of_lt hs) y
  simpa only [AdmissibleEuler.timeDerivative, deriv_const] using hlocal.deriv_eq

end Regularity

/-- A smooth vector test has a jointly smooth lift and a positive upper time
cutoff. Its value at time zero is unrestricted. -/
def IsSmoothVectorTest {d : ℕ} (φ : ℝ → Torus d → SpatialVector d) : Prop :=
  IsSmoothSpaceTime φ ∧ HasUpperTimeCutoff φ

/-- Spatial divergence is the trace of the actual spatial derivative in the
standard Euclidean basis. -/
def spatialDivergence {d : ℕ} (v : Torus d → SpatialVector d) (y : Torus d) : ℝ :=
  ∑ i : Fin d, (spatialDerivative v y (EuclideanSpace.single i (1 : ℝ))) i

/-- The divergence-free test condition is required only at nonnegative
times, matching the half-line in Definition 1. -/
def IsDivergenceFreeTest {d : ℕ} (φ : ℝ → Torus d → SpatialVector d) : Prop :=
  IsSmoothVectorTest φ ∧
    ∀ t : ℝ, 0 ≤ t → ∀ y : Torus d, spatialDivergence (φ t) y = 0

/-- A spatially constant vector field has zero divergence. -/
@[simp]
theorem spatialDivergence_const {d : ℕ} (v : SpatialVector d) (y : Torus d) :
    spatialDivergence (fun _ : Torus d ↦ v) y = 0 := by
  simp [spatialDivergence]

/-- A smooth scalar bump equal to one near time zero, with outer radius two.
-/
def initialTimeBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- A spatially constant vector multiplied by the initial-time bump. -/
def bumpVectorTest {d : ℕ} (v : SpatialVector d) (t : ℝ)
    (_y : Torus d) : SpatialVector d :=
  initialTimeBump t • v

/-- The bump construction is a genuine divergence-free test with an upper
time cutoff. -/
theorem bumpVectorTest_isDivergenceFreeTest {d : ℕ} (v : SpatialVector d) :
    IsDivergenceFreeTest (bumpVectorTest v) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ContDiff ℝ ∞
      (fun p : ℝ × SpatialVector d ↦ initialTimeBump p.1 • v)
    exact (initialTimeBump.contDiff.comp contDiff_fst).smul contDiff_const
  · refine ⟨initialTimeBump.rOut, initialTimeBump.rOut_pos, ?_⟩
    intro t ht y
    have ht0 : 0 ≤ t := initialTimeBump.rOut_pos.le.trans ht
    have hdist : initialTimeBump.rOut ≤ dist t (0 : ℝ) := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ht0] using ht
    simp only [bumpVectorTest, initialTimeBump.zero_of_le_dist hdist, zero_smul]
  · intro t _ht y
    exact spatialDivergence_const (initialTimeBump t • v) y

/-- At time zero this divergence-free test is exactly the prescribed
constant vector. In particular, any nonzero vector gives a test nonzero at
the initial time. -/
@[simp]
theorem bumpVectorTest_initial {d : ℕ} (v : SpatialVector d) (y : Torus d) :
    bumpVectorTest v 0 y = v := by
  have hb : initialTimeBump (0 : ℝ) = 1 :=
    initialTimeBump.one_of_mem_closedBall
      (by simpa only [Metric.mem_closedBall, dist_self] using initialTimeBump.rIn_pos.le)
  simp only [bumpVectorTest, hb, one_smul]

end AdmissibleEuler

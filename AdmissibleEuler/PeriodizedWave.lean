module

public import AdmissibleEuler.SpaceTimePeriodization
public import AdmissibleEuler.WaveProfile
public import AdmissibleEuler.TorusIntegrationByParts
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Actual localized waves on the torus

The source is the actual cutoff times the transported cosine. The potential,
velocity, and symmetric stress are exactly the formulas of LocalizedStress,
and only spatial lattice translates are used to descend them to the torus.
Compact support and the linear equations are proved for these fields.

The mean identities use actual integrability on the compact torus and the
proved zero integral of a periodic spatial derivative. In particular, the
material derivative of the potential is again a potential, so its zero mean
does not require an assumed interchange of a time derivative and an integral.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.PeriodizedWave

open Filter Function Set MeasureTheory LocalizedPotential
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

variable {d : ℕ}

-- Keep the existing elementwise norm while selecting its seminormed
-- structure through the normed one. This avoids the nested instance
-- diamond for the matrix-valued derivative space.
local instance matrixSeminormedAddCommGroup (d : ℕ) :
    SeminormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ)).toSeminormedAddCommGroup

section PeriodizationAlgebra

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Additive maps commute with the actual finite translate sum. -/
theorem periodize_map (L : F →+ G) {f : LocalizedStress.SpaceTime d → F}
    (hs : HasCompactSupport f) (t : ℝ) (y : Torus d) :
    SpaceTimePeriodization.periodize (fun p ↦ L (f p)) t y =
      L (SpaceTimePeriodization.periodize f t y) := by
  exact (L.map_finsum
    (SpaceTimePeriodization.periodicSum_hasFiniteSupport hs (t, torusRepresentative y))).symm

/-- Subtraction commutes with periodization because both translated
families have proved finite support. -/
theorem periodize_sub {f g : LocalizedStress.SpaceTime d → F}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (t : ℝ) (y : Torus d) :
    SpaceTimePeriodization.periodize (fun p ↦ f p - g p) t y =
      SpaceTimePeriodization.periodize f t y - SpaceTimePeriodization.periodize g t y :=
  finsum_sub_distrib
    (SpaceTimePeriodization.periodicSum_hasFiniteSupport hf (t, torusRepresentative y))
    (SpaceTimePeriodization.periodicSum_hasFiniteSupport hg (t, torusRepresentative y))

/-- A fixed real scalar factors through the actual translate sum. -/
theorem periodize_const_smul (c : ℝ) {f : LocalizedStress.SpaceTime d → F}
    (hs : HasCompactSupport f) (t : ℝ) (y : Torus d) :
    SpaceTimePeriodization.periodize (fun p ↦ c • f p) t y =
      c • SpaceTimePeriodization.periodize f t y :=
  (smul_finsum' c
    (SpaceTimePeriodization.periodicSum_hasFiniteSupport hs (t, torusRepresentative y))).symm

/-- Multiplication of a scalar field by a fixed vector commutes with the
actual finite translate sum. -/
theorem periodize_smul_const (v : F) {f : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport f) (t : ℝ) (y : Torus d) :
    SpaceTimePeriodization.periodize (fun p ↦ f p • v) t y =
      SpaceTimePeriodization.periodize f t y • v :=
  (finsum_smul'
    (SpaceTimePeriodization.periodicSum_hasFiniteSupport hs (t, torusRepresentative y)) v).symm

/-- Contracting the derivative commutes with the finite translate sum.
The abstract target keeps the derivative-space norm instances aligned. -/
private theorem periodicSum_map_fderiv
    (L : (LocalizedStress.SpaceTime d →L[ℝ] F) →+ G)
    {f : LocalizedStress.SpaceTime d → F}
    (hf : Differentiable ℝ f) (hs : HasCompactSupport f)
    (p : LocalizedStress.SpaceTime d) :
    L (fderiv ℝ (SpaceTimePeriodization.periodicSum f) p) =
      SpaceTimePeriodization.periodicSum (fun q ↦ L (fderiv ℝ f q)) p := by
  rw [SpaceTimePeriodization.fderiv_periodicSum hf hs]
  exact (L.map_finsum
    (SpaceTimePeriodization.periodicSum_hasFiniteSupport (hs.fderiv ℝ) p) :)

end PeriodizationAlgebra

/-- The actual matrix divergence on the torus, using the same column
convention as LocalizedStress and the existing spatial derivative. -/
def matrixDivergence (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (y : Torus d) :
    SpatialVector d :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin d,
    (spatialDerivative A y (EuclideanSpace.single j (1 : ℝ))) i j)

private def jointMatrixDiv :
    (LocalizedStress.SpaceTime d →L[ℝ] Matrix (Fin d) (Fin d) ℝ) →+ SpatialVector d where
  toFun L := WithLp.toLp 2 (fun i ↦ ∑ j : Fin d,
    (L ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))) i j)
  map_zero' := by ext i; simp
  map_add' A B := by
    ext i
    change (∑ j : Fin d, ((A ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))) i j +
      (B ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))) i j)) = _
    exact Finset.sum_add_distrib

private theorem jointMatrixDiv_fderiv
    {A : LocalizedStress.SpaceTime d → Matrix (Fin d) (Fin d) ℝ}
    {p : LocalizedStress.SpaceTime d} (hA : DifferentiableAt ℝ A p) :
    LocalizedStress.matrixDivergence A p = jointMatrixDiv (fderiv ℝ A p) := by
  ext i
  change (∑ j : Fin d, directionalDerivative
      ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) (fun q ↦ A q i j) p) =
    ∑ j : Fin d, (fderiv ℝ A p ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))) i j
  apply Finset.sum_congr rfl
  intro j _
  have hrow := hasFDerivAt_pi'.mp hA.hasFDerivAt i
  have hentry := hasFDerivAt_pi'.mp hrow j
  unfold directionalDerivative
  exact (congrArg (fun L : LocalizedStress.SpaceTime d →L[ℝ] ℝ ↦
    L ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))) hentry.fderiv :)

/-- The actual matrix divergence commutes with joint periodization. Its
entrywise convention is identified with the genuine joint Fréchet derivative. -/
theorem matrixDivergence_periodize
    {A : LocalizedStress.SpaceTime d → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContDiff ℝ ∞ A) (hs : HasCompactSupport A) (t : ℝ) (y : Torus d) :
    matrixDivergence (SpaceTimePeriodization.periodize A t) y =
      SpaceTimePeriodization.periodize (LocalizedStress.matrixDivergence A) t y := by
  let p : LocalizedStress.SpaceTime d := (t, torusRepresentative y)
  have hDA : Differentiable ℝ A := hA.differentiable (by simp)
  have hP : Differentiable ℝ (SpaceTimePeriodization.periodicSum A) :=
    (SpaceTimePeriodization.periodicSum_contDiff hA hs).differentiable (by simp)
  calc
    _ = jointMatrixDiv (fderiv ℝ (SpaceTimePeriodization.periodicSum A) p) := by
      ext i
      change (∑ j : Fin d,
        (spatialDerivative (SpaceTimePeriodization.periodize A t) y
          (EuclideanSpace.single j (1 : ℝ))) i j) =
        ∑ j : Fin d, (fderiv ℝ (SpaceTimePeriodization.periodicSum A) p
          ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))) i j
      unfold spatialDerivative
      simp_rw [SpaceTimePeriodization.periodize_projection]
      apply Finset.sum_congr rfl
      intro j _
      exact (congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j)
        (LocalizedStress.directionalDerivative_spatial_slice (hP p)
          (EuclideanSpace.single j (1 : ℝ))) :)
    _ = SpaceTimePeriodization.periodicSum (fun q ↦ jointMatrixDiv (fderiv ℝ A q)) p := by
      exact (periodicSum_map_fderiv jointMatrixDiv hDA hs p :)
    _ = _ := by
      apply finsum_congr
      intro n
      exact (jointMatrixDiv_fderiv
        (hDA (p + ((0 : ℝ), TorusPeriodization.integerShift d n)))).symm

section SourceSupport

/-- The differential potential has no support outside its actual scalar
source. This uses locality of the genuine Fréchet derivative. -/
theorem potential_tsupport_subset (ρ N : ℝ) (n k : SpatialVector d)
    (ψ : LocalizedStress.SpaceTime d → ℝ) :
    tsupport (LocalizedStress.potential ρ N n k ψ) ⊆ tsupport ψ := by
  apply closure_minimal ?_ (isClosed_tsupport ψ)
  intro p hp
  by_contra hout
  have hz : fderiv ℝ ψ p = 0 := fderiv_of_notMem_tsupport ℝ hout
  apply hp
  simp only [LocalizedStress.potential, directionalDerivative, hz,
    ContinuousLinearMap.zero_apply, zero_smul, sub_self, smul_zero]

/-- Compact support of the scalar source gives compact support of its
actual potential. -/
theorem potential_hasCompactSupport (ρ N : ℝ) (n k : SpatialVector d)
    {ψ : LocalizedStress.SpaceTime d → ℝ} (hs : HasCompactSupport ψ) :
    HasCompactSupport (LocalizedStress.potential ρ N n k ψ) :=
  hs.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (potential_tsupport_subset ρ N n k ψ)

/-- The velocity and material derivative retain the support of the
potential; no support property is added as a new construction hypothesis. -/
theorem velocity_hasCompactSupport (k : SpatialVector d)
    {Q : LocalizedStress.SpaceTime d → SpatialVector d} (hs : HasCompactSupport Q) :
    HasCompactSupport (LocalizedStress.velocity k Q) :=
  hs.fderiv_apply ℝ ((0 : ℝ), k)

theorem materialDerivative_hasCompactSupport (w : SpatialVector d)
    {Q : LocalizedStress.SpaceTime d → SpatialVector d} (hs : HasCompactSupport Q) :
    HasCompactSupport (LocalizedStress.materialDerivative w Q) :=
  hs.fderiv_apply ℝ ((1 : ℝ), w)

/-- The symmetric stress also vanishes outside the potential's support. -/
theorem stress_tsupport_subset (w k : SpatialVector d)
    (Q : LocalizedStress.SpaceTime d → SpatialVector d) :
    tsupport (LocalizedStress.stress w k Q) ⊆ tsupport Q := by
  apply closure_minimal ?_ (isClosed_tsupport Q)
  intro p hp
  by_contra hout
  have hz : fderiv ℝ Q p = 0 := fderiv_of_notMem_tsupport ℝ hout
  apply hp
  rw [LocalizedStress.stress_eq]
  ext i j
  simp [LocalizedStress.symmetricTensor, LocalizedStress.velocity,
    LocalizedStress.materialDerivative, directionalDerivative, hz]

/-- Compact support of the actual potential gives compact support of the
paper's actual symmetric matrix stress. -/
theorem stress_hasCompactSupport (w k : SpatialVector d)
    {Q : LocalizedStress.SpaceTime d → SpatialVector d} (hs : HasCompactSupport Q) :
    HasCompactSupport (LocalizedStress.stress w k Q) :=
  hs.isCompact.of_isClosed_subset (isClosed_tsupport _) (stress_tsupport_subset w k Q)

/-- Smoothness of the paper's actual matrix stress follows from smoothness
of its actual differentiated vector fields. -/
theorem stress_contDiff (w k : SpatialVector d)
    {Q : LocalizedStress.SpaceTime d → SpatialVector d} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (LocalizedStress.stress w k Q) := by
  have heq : LocalizedStress.stress w k Q = fun p ↦
      LocalizedStress.symmetricTensor w (LocalizedStress.velocity k Q p) -
        LocalizedStress.symmetricTensor k (LocalizedStress.materialDerivative w Q p) := by
    funext p
    exact LocalizedStress.stress_eq w k Q p
  rw [heq]
  exact (LocalizedStress.symmetricTensor_contDiff w
    (directionalDerivative_contDiff hQ ((0 : ℝ), k))).sub
      (LocalizedStress.symmetricTensor_contDiff k
        (directionalDerivative_contDiff hQ ((1 : ℝ), w)))

end SourceSupport

/-- The paper's exact potential with source `χ cos(N k·(x−tw))`. -/
def euclideanPotential (χ : LocalizedStress.SpaceTime d → ℝ) (ρ N : ℝ)
    (n k w : SpatialVector d) : LocalizedStress.SpaceTime d → SpatialVector d :=
  LocalizedStress.potential ρ N n k (WaveProfile.scalarSource χ N k w)

/-- The actual localized Euclidean velocity before descent. -/
def euclideanVelocity (χ : LocalizedStress.SpaceTime d → ℝ) (ρ N : ℝ)
    (n k w : SpatialVector d) : LocalizedStress.SpaceTime d → SpatialVector d :=
  LocalizedStress.velocity k (euclideanPotential χ ρ N n k w)

/-- The actual localized Euclidean symmetric stress before descent. -/
def euclideanStress (χ : LocalizedStress.SpaceTime d → ℝ) (ρ N : ℝ)
    (n k w : SpatialVector d) :
    LocalizedStress.SpaceTime d → Matrix (Fin d) (Fin d) ℝ :=
  LocalizedStress.stress w k (euclideanPotential χ ρ N n k w)

/-- The actual torus perturbation velocity. -/
def velocity (χ : LocalizedStress.SpaceTime d → ℝ) (ρ N : ℝ)
    (n k w : SpatialVector d) : ℝ → Torus d → SpatialVector d :=
  SpaceTimePeriodization.periodize (euclideanVelocity χ ρ N n k w)

/-- The actual torus perturbation stress. -/
def stress (χ : LocalizedStress.SpaceTime d → ℝ) (ρ N : ℝ)
    (n k w : SpatialVector d) : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ :=
  SpaceTimePeriodization.periodize (euclideanStress χ ρ N n k w)

private theorem source_hasCompactSupport {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) (N : ℝ) (k w : SpatialVector d) :
    HasCompactSupport (WaveProfile.scalarSource χ N k w) := by
  change HasCompactSupport (fun p ↦ χ p * Real.cos (WaveProfile.phase N k w p))
  simpa only [Pi.mul_def] using
    (hs.mul_right (f' := fun p ↦ Real.cos (WaveProfile.phase N k w p)))

/-- The constructed velocity is jointly smooth on the actual torus. -/
theorem velocity_isSmoothSpaceTime {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w : SpatialVector d) : IsSmoothSpaceTime (velocity χ ρ N n k w) := by
  exact SpaceTimePeriodization.periodize_isSmoothSpaceTime
    (directionalDerivative_contDiff (LocalizedStress.potential_contDiff ρ N n k
      (WaveProfile.scalarSource_contDiff hχ N k w)) ((0 : ℝ), k))
    (velocity_hasCompactSupport k
      (potential_hasCompactSupport ρ N n k (source_hasCompactSupport hs N k w)))

/-- The constructed matrix stress is jointly smooth on the actual torus. -/
theorem stress_isSmoothSpaceTime {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w : SpatialVector d) : IsSmoothSpaceTime (stress χ ρ N n k w) := by
  exact SpaceTimePeriodization.periodize_isSmoothSpaceTime
    (stress_contDiff w k (LocalizedStress.potential_contDiff ρ N n k
      (WaveProfile.scalarSource_contDiff hχ N k w)))
    (stress_hasCompactSupport w k
      (potential_hasCompactSupport ρ N n k (source_hasCompactSupport hs N k w)))

/-- The constructed velocity has genuine compact space-time support. -/
theorem velocity_hasCompactSupport_torus {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) (ρ N : ℝ) (n k w : SpatialVector d) :
    HasCompactSupport (fun p : ℝ × Torus d ↦ velocity χ ρ N n k w p.1 p.2) :=
  SpaceTimePeriodization.periodize_hasCompactSupport
    (velocity_hasCompactSupport k
      (potential_hasCompactSupport ρ N n k (source_hasCompactSupport hs N k w)))

/-- The constructed symmetric stress has genuine compact space-time support. -/
theorem stress_hasCompactSupport_torus {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) (ρ N : ℝ) (n k w : SpatialVector d) :
    HasCompactSupport (fun p : ℝ × Torus d ↦ stress χ ρ N n k w p.1 p.2) :=
  SpaceTimePeriodization.periodize_hasCompactSupport
    (stress_hasCompactSupport w k
      (potential_hasCompactSupport ρ N n k (source_hasCompactSupport hs N k w)))

/-- The first linear equation is proved for the actual constructed field. -/
theorem velocity_spatialDivergence_eq_zero {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w : SpatialVector d) (t : ℝ) (y : Torus d) :
    AdmissibleEuler.spatialDivergence (velocity χ ρ N n k w t) y = 0 := by
  exact SpaceTimePeriodization.spatialDivergence_periodize_eq_zero
    (directionalDerivative_contDiff (LocalizedStress.potential_contDiff ρ N n k
      (WaveProfile.scalarSource_contDiff hχ N k w)) ((0 : ℝ), k))
    (velocity_hasCompactSupport k
      (potential_hasCompactSupport ρ N n k (source_hasCompactSupport hs N k w)))
    (LocalizedStress.directional_potential_spatialDivergence ρ N n k
      (WaveProfile.scalarSource_contDiff hχ N k w) ((0 : ℝ), k)) t y

/-- The pointwise linear momentum equation is proved for the actual cutoff
wave and its actual symmetric stress, with arbitrary fixed drift. -/
theorem linear_momentum_eq_zero {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w : SpatialVector d) (t : ℝ) (y : Torus d) :
    timeDerivative (velocity χ ρ N n k w) t y +
      matrixDivergence (stress χ ρ N n k w t) y = 0 := by
  let ψ := WaveProfile.scalarSource χ N k w
  let Q := LocalizedStress.potential ρ N n k ψ
  let z := LocalizedStress.velocity k Q
  have hψ : ContDiff ℝ ∞ ψ := WaveProfile.scalarSource_contDiff hχ N k w
  have hsψ : HasCompactSupport ψ := source_hasCompactSupport hs N k w
  have hQ : ContDiff ℝ ∞ Q := LocalizedStress.potential_contDiff ρ N n k hψ
  have hsQ : HasCompactSupport Q := potential_hasCompactSupport ρ N n k hsψ
  have hz : ContDiff ℝ ∞ z := directionalDerivative_contDiff hQ ((0 : ℝ), k)
  have hsz : HasCompactSupport z := velocity_hasCompactSupport k hsQ
  change timeDerivative (SpaceTimePeriodization.periodize z) t y +
    matrixDivergence (SpaceTimePeriodization.periodize (LocalizedStress.stress w k Q) t) y = 0
  rw [SpaceTimePeriodization.timeDerivative_periodize hz hsz,
    matrixDivergence_periodize (stress_contDiff w k hQ) (stress_hasCompactSupport w k hsQ)]
  have heq : LocalizedStress.matrixDivergence (LocalizedStress.stress w k Q) =
      fun p ↦ -directionalDerivative ((1 : ℝ), (0 : SpatialVector d)) z p := by
    funext p
    rw [LocalizedStress.potential_stress_cancellation ρ N n k w hψ,
      ← LocalizedStress.directionalDerivative_time_slice ((hz.differentiable (by simp)) p)]
  rw [heq]
  change (∑ᶠ n : Fin d → ℤ,
      directionalDerivative ((1 : ℝ), (0 : SpatialVector d)) z
        ((t, torusRepresentative y) + ((0 : ℝ), TorusPeriodization.integerShift d n))) +
    (∑ᶠ n : Fin d → ℤ,
      -directionalDerivative ((1 : ℝ), (0 : SpatialVector d)) z
        ((t, torusRepresentative y) + ((0 : ℝ), TorusPeriodization.integerShift d n))) = 0
  rw [finsum_neg_distrib]
  exact add_neg_cancel _

/-- The torus velocity is supported inside the actual quotient image of
the cutoff support, so the chosen source time interval and spatial cuboid
are preserved. -/
theorem velocity_tsupport_subset_cutoff {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) (ρ N : ℝ) (n k w : SpatialVector d) :
    tsupport (fun p : ℝ × Torus d ↦ velocity χ ρ N n k w p.1 p.2) ⊆
      (fun p : LocalizedStress.SpaceTime d ↦ (p.1, torusProjection d p.2)) '' tsupport χ := by
  have hsource : tsupport (WaveProfile.scalarSource χ N k w) ⊆ tsupport χ :=
    tsupport_mul_subset_left
  have hz : tsupport (euclideanVelocity χ ρ N n k w) ⊆ tsupport χ :=
    (tsupport_fderiv_apply_subset ℝ ((0 : ℝ), k)).trans
      ((potential_tsupport_subset ρ N n k (WaveProfile.scalarSource χ N k w)).trans hsource)
  exact (SpaceTimePeriodization.periodize_tsupport_subset
    (velocity_hasCompactSupport k
      (potential_hasCompactSupport ρ N n k (source_hasCompactSupport hs N k w)))).trans
    (Set.image_mono hz)

/-- The torus stress retains the same actual localized cutoff support. -/
theorem stress_tsupport_subset_cutoff {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) (ρ N : ℝ) (n k w : SpatialVector d) :
    tsupport (fun p : ℝ × Torus d ↦ stress χ ρ N n k w p.1 p.2) ⊆
      (fun p : LocalizedStress.SpaceTime d ↦ (p.1, torusProjection d p.2)) '' tsupport χ := by
  have hsource : tsupport (WaveProfile.scalarSource χ N k w) ⊆ tsupport χ :=
    tsupport_mul_subset_left
  have hZ : tsupport (euclideanStress χ ρ N n k w) ⊆ tsupport χ :=
    (stress_tsupport_subset w k (euclideanPotential χ ρ N n k w)).trans
      ((potential_tsupport_subset ρ N n k (WaveProfile.scalarSource χ N k w)).trans hsource)
  exact (SpaceTimePeriodization.periodize_tsupport_subset
    (stress_hasCompactSupport w k
      (potential_hasCompactSupport ρ N n k (source_hasCompactSupport hs N k w)))).trans
    (Set.image_mono hZ)

private def transposeHom : Matrix (Fin d) (Fin d) ℝ →+ Matrix (Fin d) (Fin d) ℝ where
  toFun := Matrix.transpose
  map_zero' := by ext i j; rfl
  map_add' _ _ := by ext i j; rfl

/-- Symmetry is preserved for the actual descended stress. -/
theorem stress_symmetric {χ : LocalizedStress.SpaceTime d → ℝ}
    (hs : HasCompactSupport χ) (ρ N : ℝ) (n k w : SpatialVector d) (t : ℝ) (y : Torus d) :
    (stress χ ρ N n k w t y).transpose = stress χ ρ N n k w t y := by
  have hZ : HasCompactSupport (euclideanStress χ ρ N n k w) :=
    stress_hasCompactSupport w k
      (potential_hasCompactSupport ρ N n k (source_hasCompactSupport hs N k w))
  change transposeHom (SpaceTimePeriodization.periodize (euclideanStress χ ρ N n k w) t y) = _
  rw [← periodize_map transposeHom hZ]
  have heq : (fun p ↦ transposeHom (euclideanStress χ ρ N n k w p)) =
      euclideanStress χ ρ N n k w := by
    funext p
    exact LocalizedStress.stress_symmetric w k (euclideanPotential χ ρ N n k w) p
  rw [heq]
  rfl

private theorem periodize_slice_continuous
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : LocalizedStress.SpaceTime d → F} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (t : ℝ) :
    Continuous (SpaceTimePeriodization.periodize f t) :=
  (SpaceTimePeriodization.periodize_continuous hf hs).comp
    (continuous_const.prodMk continuous_id)

private theorem continuous_torus_integrable_vector
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Torus d → F) (hf : Continuous f) : Integrable f (torusVolume d) := by
  simpa only [integrableOn_univ] using
    hf.continuousOn.integrableOn_compact (μ := torusVolume d) isCompact_univ

/-- Every spatial directional derivative of a compact smooth scalar source
has zero mean after actual torus descent. -/
theorem integral_periodize_scalar_spatialDerivative_eq_zero
    {ψ : LocalizedStress.SpaceTime d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) (v : SpatialVector d) (t : ℝ) :
    (∫ y : Torus d, SpaceTimePeriodization.periodize
      (directionalDerivative ((0 : ℝ), v) ψ) t y ∂torusVolume d) = 0 := by
  calc
    _ = ∫ y : Torus d,
        spatialDerivative (SpaceTimePeriodization.periodize ψ t) y v ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with y
      exact (SpaceTimePeriodization.spatialDerivative_periodize_apply hψ hs t y v).symm
    _ = 0 := integral_spatialDerivative_eq_zero (SpaceTimePeriodization.periodize ψ t)
      ((SpaceTimePeriodization.periodize_isSmoothSpaceTime hψ hs).contDiff_space t) v

private theorem coordinate_directionalDerivative
    {Q : LocalizedStress.SpaceTime d → SpatialVector d} (hQ : ContDiff ℝ ∞ Q)
    (v p : LocalizedStress.SpaceTime d) (i : Fin d) :
    directionalDerivative v (fun q ↦ Q q i) p = (directionalDerivative v Q p) i := by
  let L : SpatialVector d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd : HasFDerivAt (fun q : LocalizedStress.SpaceTime d ↦ Q q i)
      (L.comp (fderiv ℝ Q p)) p := by
    change HasFDerivAt (L ∘ Q) (L.comp (fderiv ℝ Q p)) p
    exact (L.hasFDerivAt.comp p (((hQ.differentiable (by simp)) p).hasFDerivAt) :)
  change (fderiv ℝ (fun q : LocalizedStress.SpaceTime d ↦ Q q i) p) v =
    (L.comp (fderiv ℝ Q p)) v
  exact congrArg (fun A : LocalizedStress.SpaceTime d →L[ℝ] ℝ ↦ A v) hd.fderiv

/-- The vector-valued spatial derivative also has zero actual Bochner mean.
Integrability is derived from the smooth compactly supported construction. -/
theorem integral_periodize_vector_spatialDerivative_eq_zero
    {Q : LocalizedStress.SpaceTime d → SpatialVector d} (hQ : ContDiff ℝ ∞ Q)
    (hs : HasCompactSupport Q) (v : SpatialVector d) (t : ℝ) :
    (∫ y : Torus d, SpaceTimePeriodization.periodize
      (directionalDerivative ((0 : ℝ), v) Q) t y ∂torusVolume d) = 0 := by
  have hD := directionalDerivative_contDiff hQ ((0 : ℝ), v)
  have hsD : HasCompactSupport (directionalDerivative ((0 : ℝ), v) Q) :=
    hs.fderiv_apply ℝ ((0 : ℝ), v)
  have hInt := continuous_torus_integrable_vector _ (periodize_slice_continuous hD hsD t)
  ext i
  let L : SpatialVector d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcoord : ContDiff ℝ ∞ (fun p ↦ Q p i) := L.contDiff.comp hQ
  have hscoord : HasCompactSupport (fun p ↦ Q p i) :=
    hs.comp_left (g := fun z : SpatialVector d ↦ L z) L.map_zero
  have heq : (fun p ↦ (directionalDerivative ((0 : ℝ), v) Q p) i) =
      directionalDerivative ((0 : ℝ), v) (fun p ↦ Q p i) := by
    funext p
    exact (coordinate_directionalDerivative hQ ((0 : ℝ), v) p i).symm
  change L (∫ y : Torus d, SpaceTimePeriodization.periodize
    (directionalDerivative ((0 : ℝ), v) Q) t y ∂torusVolume d) = 0
  calc
    _ = ∫ y : Torus d, L (SpaceTimePeriodization.periodize
        (directionalDerivative ((0 : ℝ), v) Q) t y) ∂torusVolume d :=
      (L.integral_comp_comm hInt).symm
    _ = ∫ y : Torus d, SpaceTimePeriodization.periodize
        (fun p ↦ (directionalDerivative ((0 : ℝ), v) Q p) i) t y ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with y
      exact (periodize_map L.toLinearMap.toAddMonoidHom hsD t y).symm
    _ = 0 := by
      rw [heq]
      exact integral_periodize_scalar_spatialDerivative_eq_zero hcoord hscoord v t

private theorem periodize_potential_eq (ρ N : ℝ) (n k : SpatialVector d)
    {ψ : LocalizedStress.SpaceTime d → ℝ} (hs : HasCompactSupport ψ)
    (t : ℝ) (y : Torus d) :
    SpaceTimePeriodization.periodize (LocalizedStress.potential ρ N n k ψ) t y =
      (-(2 * ρ) / N ^ 2) • ((1 / 2 : ℝ) •
        (SpaceTimePeriodization.periodize (directionalDerivative ((0 : ℝ), k) ψ) t y • n -
          SpaceTimePeriodization.periodize (directionalDerivative ((0 : ℝ), n) ψ) t y • k)) := by
  have hk : HasCompactSupport (directionalDerivative ((0 : ℝ), k) ψ) :=
    hs.fderiv_apply ℝ ((0 : ℝ), k)
  have hn : HasCompactSupport (directionalDerivative ((0 : ℝ), n) ψ) :=
    hs.fderiv_apply ℝ ((0 : ℝ), n)
  have hkn : HasCompactSupport (fun p ↦ directionalDerivative ((0 : ℝ), k) ψ p • n) :=
    hk.comp_left (g := fun r : ℝ ↦ r • n) (zero_smul ℝ n)
  have hnk : HasCompactSupport (fun p ↦ directionalDerivative ((0 : ℝ), n) ψ p • k) :=
    hn.comp_left (g := fun r : ℝ ↦ r • k) (zero_smul ℝ k)
  have hsub : HasCompactSupport (fun p ↦
      directionalDerivative ((0 : ℝ), k) ψ p • n -
        directionalDerivative ((0 : ℝ), n) ψ p • k) :=
    hkn.comp₂_left (m := fun a b : SpatialVector d ↦ a - b) hnk
      (sub_zero (0 : SpatialVector d))
  have hhalf : HasCompactSupport (fun p ↦ (1 / 2 : ℝ) •
      (directionalDerivative ((0 : ℝ), k) ψ p • n -
        directionalDerivative ((0 : ℝ), n) ψ p • k)) :=
    hsub.comp_left (g := fun z : SpatialVector d ↦ (1 / 2 : ℝ) • z) (smul_zero _)
  change SpaceTimePeriodization.periodize (fun p ↦ (-(2 * ρ) / N ^ 2) •
    ((1 / 2 : ℝ) • (directionalDerivative ((0 : ℝ), k) ψ p • n -
      directionalDerivative ((0 : ℝ), n) ψ p • k))) t y = _
  rw [periodize_const_smul _ hhalf, periodize_const_smul _ hsub,
    periodize_sub hkn hnk, periodize_smul_const n hk, periodize_smul_const k hn]

/-- The actual descended potential has zero spatial mean because it is a
fixed linear combination of genuine periodic spatial derivatives. -/
theorem integral_periodize_potential_eq_zero (ρ N : ℝ) (n k : SpatialVector d)
    {ψ : LocalizedStress.SpaceTime d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) (t : ℝ) :
    (∫ y : Torus d, SpaceTimePeriodization.periodize
      (LocalizedStress.potential ρ N n k ψ) t y ∂torusVolume d) = 0 := by
  have hk : HasCompactSupport (directionalDerivative ((0 : ℝ), k) ψ) :=
    hs.fderiv_apply ℝ ((0 : ℝ), k)
  have hn : HasCompactSupport (directionalDerivative ((0 : ℝ), n) ψ) :=
    hs.fderiv_apply ℝ ((0 : ℝ), n)
  have hkn : Integrable (fun y : Torus d ↦ SpaceTimePeriodization.periodize
      (directionalDerivative ((0 : ℝ), k) ψ) t y • n) (torusVolume d) :=
    continuous_torus_integrable_vector _
      ((periodize_slice_continuous (directionalDerivative_contDiff hψ ((0 : ℝ), k)) hk t).smul
        continuous_const)
  have hnk : Integrable (fun y : Torus d ↦ SpaceTimePeriodization.periodize
      (directionalDerivative ((0 : ℝ), n) ψ) t y • k) (torusVolume d) :=
    continuous_torus_integrable_vector _
      ((periodize_slice_continuous (directionalDerivative_contDiff hψ ((0 : ℝ), n)) hn t).smul
        continuous_const)
  calc
    _ = ∫ y : Torus d, (-(2 * ρ) / N ^ 2) • ((1 / 2 : ℝ) •
        (SpaceTimePeriodization.periodize (directionalDerivative ((0 : ℝ), k) ψ) t y • n -
          SpaceTimePeriodization.periodize (directionalDerivative ((0 : ℝ), n) ψ) t y • k))
        ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with y
      exact periodize_potential_eq ρ N n k hs t y
    _ = (-(2 * ρ) / N ^ 2) • ((1 / 2 : ℝ) •
        ((∫ y : Torus d, SpaceTimePeriodization.periodize
          (directionalDerivative ((0 : ℝ), k) ψ) t y ∂torusVolume d) • n -
        (∫ y : Torus d, SpaceTimePeriodization.periodize
          (directionalDerivative ((0 : ℝ), n) ψ) t y ∂torusVolume d) • k)) := by
      rw [integral_smul, integral_smul, integral_sub hkn hnk,
        integral_smul_const, integral_smul_const]
    _ = 0 := by
      rw [integral_periodize_scalar_spatialDerivative_eq_zero hψ hs k t,
        integral_periodize_scalar_spatialDerivative_eq_zero hψ hs n t]
      simp

/-- The material derivative of the actual potential has zero mean because
it is the potential of the actual material derivative of the scalar source. -/
theorem integral_periodize_materialPotential_eq_zero (ρ N : ℝ) (n k w : SpatialVector d)
    {ψ : LocalizedStress.SpaceTime d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) (t : ℝ) :
    (∫ y : Torus d, SpaceTimePeriodization.periodize
      (LocalizedStress.materialDerivative w (LocalizedStress.potential ρ N n k ψ)) t y
      ∂torusVolume d) = 0 := by
  have heq : LocalizedStress.materialDerivative w (LocalizedStress.potential ρ N n k ψ) =
      LocalizedStress.potential ρ N n k (directionalDerivative ((1 : ℝ), w) ψ) := by
    funext p
    exact LocalizedStress.directionalDerivative_potential ρ N n k hψ ((1 : ℝ), w) p
  rw [heq]
  exact integral_periodize_potential_eq_zero ρ N n k
    (directionalDerivative_contDiff hψ ((1 : ℝ), w)) (hs.fderiv_apply ℝ ((1 : ℝ), w)) t

private def symmetricTensorHom (a : SpatialVector d) :
    SpatialVector d →+ Matrix (Fin d) (Fin d) ℝ where
  toFun := LocalizedStress.symmetricTensor a
  map_zero' := by
    ext i j
    simp [LocalizedStress.symmetricTensor]
  map_add' b c := by
    ext i j
    change a i * (b j + c j) + a j * (b i + c i) =
      (a i * b j + a j * b i) + (a i * c j + a j * c i)
    ring

private theorem periodize_stress_eq (w k : SpatialVector d)
    {Q : LocalizedStress.SpaceTime d → SpatialVector d} (hs : HasCompactSupport Q)
    (t : ℝ) (y : Torus d) :
    SpaceTimePeriodization.periodize (LocalizedStress.stress w k Q) t y =
      LocalizedStress.symmetricTensor w
        (SpaceTimePeriodization.periodize (LocalizedStress.velocity k Q) t y) -
      LocalizedStress.symmetricTensor k
        (SpaceTimePeriodization.periodize (LocalizedStress.materialDerivative w Q) t y) := by
  have hsz := velocity_hasCompactSupport k hs
  have hsm := materialDerivative_hasCompactSupport w hs
  have hleft : HasCompactSupport (fun p ↦ symmetricTensorHom w (LocalizedStress.velocity k Q p)) :=
    hsz.comp_left (symmetricTensorHom w).map_zero
  have hright : HasCompactSupport
      (fun p ↦ symmetricTensorHom k (LocalizedStress.materialDerivative w Q p)) :=
    hsm.comp_left (symmetricTensorHom k).map_zero
  have heq : LocalizedStress.stress w k Q = fun p ↦
      symmetricTensorHom w (LocalizedStress.velocity k Q p) -
        symmetricTensorHom k (LocalizedStress.materialDerivative w Q p) := by
    funext p
    exact LocalizedStress.stress_eq w k Q p
  rw [heq, periodize_sub hleft hright,
    periodize_map (symmetricTensorHom w) hsz, periodize_map (symmetricTensorHom k) hsm]
  rfl

/-- Subtracting any leading velocity tensor from the actual stress leaves
the corresponding actual velocity error and the actual material potential.
Only compact support is needed for this finite-periodization identity. -/
theorem stress_sub_symmetricTensor_eq
    {χ : LocalizedStress.SpaceTime d → ℝ} (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w L : SpatialVector d) (t : ℝ) (y : Torus d) :
    stress χ ρ N n k w t y - LocalizedStress.symmetricTensor w L =
      LocalizedStress.symmetricTensor w (velocity χ ρ N n k w t y - L) -
      LocalizedStress.symmetricTensor k
        (SpaceTimePeriodization.periodize
          (LocalizedStress.materialDerivative w (euclideanPotential χ ρ N n k w)) t y) := by
  let z : SpatialVector d := velocity χ ρ N n k w t y
  let m : SpatialVector d := SpaceTimePeriodization.periodize
    (LocalizedStress.materialDerivative w (euclideanPotential χ ρ N n k w)) t y
  have hQ : HasCompactSupport (euclideanPotential χ ρ N n k w) :=
    potential_hasCompactSupport ρ N n k (source_hasCompactSupport hs N k w)
  have hZ : stress χ ρ N n k w t y =
      LocalizedStress.symmetricTensor w z - LocalizedStress.symmetricTensor k m :=
    periodize_stress_eq w k hQ t y
  rw [hZ]
  change (LocalizedStress.symmetricTensor w z - LocalizedStress.symmetricTensor k m) -
      LocalizedStress.symmetricTensor w L =
    LocalizedStress.symmetricTensor w (z - L) - LocalizedStress.symmetricTensor k m
  ext i j
  change ((w i * z j + w j * z i) - (k i * m j + k j * m i)) -
      (w i * L j + w j * L i) =
    (w i * (z j - L j) + w j * (z i - L i)) - (k i * m j + k j * m i)
  ring

private theorem integral_periodize_stress_entry_eq_zero
    (ρ N : ℝ) (n k w : SpatialVector d)
    {ψ : LocalizedStress.SpaceTime d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) (t : ℝ) (i j : Fin d) :
    (∫ y : Torus d, (SpaceTimePeriodization.periodize
      (LocalizedStress.stress w k (LocalizedStress.potential ρ N n k ψ)) t y) i j
      ∂torusVolume d) = 0 := by
  let Q := LocalizedStress.potential ρ N n k ψ
  let z := LocalizedStress.velocity k Q
  let m := LocalizedStress.materialDerivative w Q
  have hQ : ContDiff ℝ ∞ Q := LocalizedStress.potential_contDiff ρ N n k hψ
  have hsQ : HasCompactSupport Q := potential_hasCompactSupport ρ N n k hs
  have hz : ContDiff ℝ ∞ z := directionalDerivative_contDiff hQ ((0 : ℝ), k)
  have hm : ContDiff ℝ ∞ m := directionalDerivative_contDiff hQ ((1 : ℝ), w)
  have hsz : HasCompactSupport z := velocity_hasCompactSupport k hsQ
  have hsm : HasCompactSupport m := materialDerivative_hasCompactSupport w hsQ
  have hzc : Continuous (SpaceTimePeriodization.periodize z t) :=
    periodize_slice_continuous hz hsz t
  have hmc : Continuous (SpaceTimePeriodization.periodize m t) :=
    periodize_slice_continuous hm hsm t
  have hzInt := continuous_torus_integrable_vector _ hzc
  have hmInt := continuous_torus_integrable_vector _ hmc
  have hzmean : (∫ y : Torus d, SpaceTimePeriodization.periodize z t y ∂torusVolume d) = 0 :=
    integral_periodize_vector_spatialDerivative_eq_zero hQ hsQ k t
  have hmmean : (∫ y : Torus d, SpaceTimePeriodization.periodize m t y ∂torusVolume d) = 0 :=
    integral_periodize_materialPotential_eq_zero ρ N n k w hψ hs t
  have hzi (a : Fin d) :
      Integrable (fun y : Torus d ↦ SpaceTimePeriodization.periodize z t y a) (torusVolume d) :=
    continuous_torus_integrable _
      ((EuclideanSpace.proj a : SpatialVector d →L[ℝ] ℝ).continuous.comp hzc)
  have hmi (a : Fin d) :
      Integrable (fun y : Torus d ↦ SpaceTimePeriodization.periodize m t y a) (torusVolume d) :=
    continuous_torus_integrable _
      ((EuclideanSpace.proj a : SpatialVector d →L[ℝ] ℝ).continuous.comp hmc)
  have hzi0 (a : Fin d) :
      (∫ y : Torus d, SpaceTimePeriodization.periodize z t y a ∂torusVolume d) = 0 := by
    change (∫ y : Torus d, (EuclideanSpace.proj a : SpatialVector d →L[ℝ] ℝ)
      (SpaceTimePeriodization.periodize z t y) ∂torusVolume d) = 0
    rw [(EuclideanSpace.proj a : SpatialVector d →L[ℝ] ℝ).integral_comp_comm hzInt, hzmean,
      map_zero]
  have hmi0 (a : Fin d) :
      (∫ y : Torus d, SpaceTimePeriodization.periodize m t y a ∂torusVolume d) = 0 := by
    change (∫ y : Torus d, (EuclideanSpace.proj a : SpatialVector d →L[ℝ] ℝ)
      (SpaceTimePeriodization.periodize m t y) ∂torusVolume d) = 0
    rw [(EuclideanSpace.proj a : SpatialVector d →L[ℝ] ℝ).integral_comp_comm hmInt, hmmean,
      map_zero]
  calc
    _ = ∫ y : Torus d,
        ((w i * SpaceTimePeriodization.periodize z t y j +
          w j * SpaceTimePeriodization.periodize z t y i) -
        (k i * SpaceTimePeriodization.periodize m t y j +
          k j * SpaceTimePeriodization.periodize m t y i)) ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with y
      rw [periodize_stress_eq w k hsQ]
      rfl
    _ = (w i * (∫ y : Torus d, SpaceTimePeriodization.periodize z t y j ∂torusVolume d) +
          w j * (∫ y : Torus d, SpaceTimePeriodization.periodize z t y i ∂torusVolume d)) -
        (k i * (∫ y : Torus d, SpaceTimePeriodization.periodize m t y j ∂torusVolume d) +
          k j * (∫ y : Torus d, SpaceTimePeriodization.periodize m t y i ∂torusVolume d)) := by
      have hleft : Integrable (fun y : Torus d ↦
          w i * SpaceTimePeriodization.periodize z t y j +
            w j * SpaceTimePeriodization.periodize z t y i) (torusVolume d) := by
        change Integrable ((fun y : Torus d ↦ w i * SpaceTimePeriodization.periodize z t y j) +
          (fun y : Torus d ↦ w j * SpaceTimePeriodization.periodize z t y i)) (torusVolume d)
        exact ((hzi j).const_mul (w i)).add ((hzi i).const_mul (w j))
      have hright : Integrable (fun y : Torus d ↦
          k i * SpaceTimePeriodization.periodize m t y j +
            k j * SpaceTimePeriodization.periodize m t y i) (torusVolume d) := by
        change Integrable ((fun y : Torus d ↦ k i * SpaceTimePeriodization.periodize m t y j) +
          (fun y : Torus d ↦ k j * SpaceTimePeriodization.periodize m t y i)) (torusVolume d)
        exact ((hmi j).const_mul (k i)).add ((hmi i).const_mul (k j))
      rw [integral_sub hleft hright,
        integral_add ((hzi j).const_mul (w i)) ((hzi i).const_mul (w j)),
        integral_add ((hmi j).const_mul (k i)) ((hmi i).const_mul (k j)),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    _ = 0 := by rw [hzi0 j, hzi0 i, hmi0 j, hmi0 i]; ring

/-- The actual localized torus velocity has zero spatial mean. This is a
property of the perturbation, not an added restriction on background flows. -/
theorem velocity_integral_eq_zero {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w : SpatialVector d) (t : ℝ) :
    (∫ y : Torus d, velocity χ ρ N n k w t y ∂torusVolume d) = 0 :=
  integral_periodize_vector_spatialDerivative_eq_zero
    (LocalizedStress.potential_contDiff ρ N n k (WaveProfile.scalarSource_contDiff hχ N k w))
    (potential_hasCompactSupport ρ N n k (source_hasCompactSupport hs N k w)) k t

/-- The actual descended stress satisfies the paper's integrated trace
constraint. Every diagonal integrand is genuinely integrable by smoothness
on the compact torus, and its mean is proved from spatial derivatives. -/
theorem stress_integral_trace_eq_zero {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w : SpatialVector d) (t : ℝ) :
    (∫ y : Torus d, Matrix.trace (stress χ ρ N n k w t y) ∂torusVolume d) = 0 := by
  have hZjoint : Continuous (fun p : ℝ × Torus d ↦ stress χ ρ N n k w p.1 p.2) := by
    exact ((stress_isSmoothSpaceTime hχ hs ρ N n k w).continuous :)
  have hslice : Continuous (fun y : Torus d ↦ (t, y)) :=
    continuous_const.prodMk continuous_id
  have hZc : Continuous (stress χ ρ N n k w t) := by
    simpa only [Function.comp_def] using (hZjoint.comp hslice :)
  have hi (i : Fin d) :
      Integrable (fun y : Torus d ↦ stress χ ρ N n k w t y i i) (torusVolume d) :=
    continuous_torus_integrable _
      ((continuous_apply i).comp ((continuous_apply i).comp hZc))
  change (∫ y : Torus d, ∑ i : Fin d, stress χ ρ N n k w t y i i ∂torusVolume d) = 0
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hi i)]
  apply Finset.sum_eq_zero
  intro i _
  exact integral_periodize_stress_entry_eq_zero ρ N n k w
    (WaveProfile.scalarSource_contDiff hχ N k w) (source_hasCompactSupport hs N k w) t i i

end AdmissibleEuler.PeriodizedWave

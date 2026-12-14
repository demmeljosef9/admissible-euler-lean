module

public import AdmissibleEuler.FiniteWaveAssembly

/-!
# Actual linear equations for the finite localized wave assembly

The assembled velocity and stress are the finite sums already defined in
`FiniteWaveAssembly`. Their genuine time and spatial derivatives commute
with the finite sums because every summand has a smooth Euclidean lift.
Contracting the actual spatial derivatives then proves both linear Euler
equations at every real time and every torus point.

This is the linear-equation step of the finite perturbation construction
in source Lemma 4. It does not need disjoint supports, chart containment,
orthogonality of spectral vectors, or a positive frequency. Those conditions
belong to other properties of the same constructed waves.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.FiniteWaveAssembly

open scoped BigOperators ContDiff Matrix.Norms.Elementwise

variable {d : ℕ} {ι : Type*} [Fintype ι]

-- Select the seminormed structure through the existing normed matrix
-- structure, as in the actual single-wave matrix-divergence definition.
local instance equationsMatrixSeminormedAddCommGroup (d : ℕ) :
    SeminormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ)).toSeminormedAddCommGroup

private theorem timeDerivative_sum {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → ℝ → Torus d → F) (hf : ∀ i, IsSmoothSpaceTime (f i))
    (t : ℝ) (y : Torus d) :
    timeDerivative (fun s z => ∑ i, f i s z) t y =
      ∑ i, timeDerivative (f i) t y := by
  have hsum : HasDerivAt (fun s : ℝ => ∑ i, f i s y)
      (∑ i, timeDerivative (f i) t y) t :=
    HasDerivAt.fun_sum (fun i _ => timeDerivative_hasDerivAt (f i) (hf i) t y)
  change deriv (fun s : ℝ => ∑ i, f i s y) t = _
  exact hsum.deriv

private theorem spatialDerivative_sum {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → ℝ → Torus d → F) (hf : ∀ i, IsSmoothSpaceTime (f i))
    (t : ℝ) (y : Torus d) :
    spatialDerivative (fun z => ∑ i, f i t z) y =
      ∑ i, spatialDerivative (f i t) y := by
  have hderiv (i : ι) :
      HasFDerivAt (fun x : SpatialVector d => f i t (torusProjection d x))
        (spatialDerivative (f i t) y) (torusRepresentative y) := by
    simpa only [torusProjection_representative] using
      spatialDerivative_hasFDerivAt (f i t) ((hf i).contDiff_space t)
        (torusRepresentative y)
  have hsum : HasFDerivAt
      (fun x : SpatialVector d => ∑ i, f i t (torusProjection d x))
      (∑ i, spatialDerivative (f i t) y) (torusRepresentative y) :=
    HasFDerivAt.fun_sum (fun i _ => hderiv i)
  change fderiv ℝ (fun x : SpatialVector d => ∑ i, f i t (torusProjection d x))
    (torusRepresentative y) = _
  exact hsum.fderiv

private def spatialDivContraction :
    (SpatialVector d →L[ℝ] SpatialVector d) →+ ℝ where
  toFun L := ∑ j : Fin d, (L (EuclideanSpace.single j (1 : ℝ))) j
  map_zero' := by simp
  map_add' A B := by
    change (∑ j : Fin d,
      ((A (EuclideanSpace.single j (1 : ℝ))) j +
        (B (EuclideanSpace.single j (1 : ℝ))) j)) = _
    exact Finset.sum_add_distrib

private def matrixDivContraction :
    (SpatialVector d →L[ℝ] Matrix (Fin d) (Fin d) ℝ) →+ SpatialVector d where
  toFun L := WithLp.toLp 2 (fun i => ∑ j : Fin d,
    (L (EuclideanSpace.single j (1 : ℝ))) i j)
  map_zero' := by ext i; simp
  map_add' A B := by
    ext i
    change (∑ j : Fin d,
      ((A (EuclideanSpace.single j (1 : ℝ))) i j +
        (B (EuclideanSpace.single j (1 : ℝ))) i j)) = _
    exact Finset.sum_add_distrib

private theorem spatialDivergence_sum
    (f : ι → ℝ → Torus d → SpatialVector d)
    (hf : ∀ i, IsSmoothSpaceTime (f i)) (t : ℝ) (y : Torus d) :
    spatialDivergence (fun z => ∑ i, f i t z) y =
      ∑ i, spatialDivergence (f i t) y := by
  change spatialDivContraction (spatialDerivative (fun z => ∑ i, f i t z) y) =
    ∑ i, spatialDivContraction (spatialDerivative (f i t) y)
  rw [spatialDerivative_sum f hf t y, map_sum]

-- Keeping the derivative target abstract fixes the additive and topological
-- structures before specializing to the normed matrix space. This is the
-- same pattern used for the checked single-wave divergence contraction.
private theorem map_spatialDerivative_sum {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommMonoid G]
    (L : (SpatialVector d →L[ℝ] F) →+ G)
    (f : ι → ℝ → Torus d → F) (hf : ∀ i, IsSmoothSpaceTime (f i))
    (t : ℝ) (y : Torus d) :
    L (spatialDerivative (fun z => ∑ i, f i t z) y) =
      ∑ i, L (spatialDerivative (f i t) y) := by
  rw [spatialDerivative_sum f hf t y]
  exact map_sum L _ _

private theorem matrixDivergence_sum
    (A : ι → ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, IsSmoothSpaceTime (A i)) (t : ℝ) (y : Torus d) :
    PeriodizedWave.matrixDivergence (fun z => ∑ i, A i t z) y =
      ∑ i, PeriodizedWave.matrixDivergence (A i t) y := by
  exact (map_spatialDerivative_sum matrixDivContraction A hA t y :)

/-- The actual finite velocity sum has zero spatial divergence everywhere.
No support separation or nondegeneracy of the wave parameters is needed. -/
theorem velocity_spatialDivergence_eq_zero
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) (t : ℝ) (y : Torus d) :
    spatialDivergence (velocity χ ρ N n k w t) y = 0 := by
  have hv (i : ι) :
      IsSmoothSpaceTime (PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i)) :=
    PeriodizedWave.velocity_isSmoothSpaceTime (hχ i) (hs i)
      (ρ i) N (n i) (k i) (w i)
  change spatialDivergence
    (fun z => ∑ i, PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i) t z) y = 0
  rw [spatialDivergence_sum _ hv t y]
  exact Finset.sum_eq_zero (fun i _ =>
    PeriodizedWave.velocity_spatialDivergence_eq_zero (hχ i) (hs i)
      (ρ i) N (n i) (k i) (w i) t y)

/-- The same actual finite velocity and stress satisfy the pointwise linear
momentum equation at every real time and every torus point. -/
theorem linear_momentum_eq_zero
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) (t : ℝ) (y : Torus d) :
    timeDerivative (velocity χ ρ N n k w) t y +
      PeriodizedWave.matrixDivergence (stress χ ρ N n k w t) y = 0 := by
  have hv (i : ι) :
      IsSmoothSpaceTime (PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i)) :=
    PeriodizedWave.velocity_isSmoothSpaceTime (hχ i) (hs i)
      (ρ i) N (n i) (k i) (w i)
  have hA (i : ι) :
      IsSmoothSpaceTime (PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i)) :=
    PeriodizedWave.stress_isSmoothSpaceTime (hχ i) (hs i)
      (ρ i) N (n i) (k i) (w i)
  change timeDerivative
    (fun s z => ∑ i, PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i) s z) t y +
      PeriodizedWave.matrixDivergence
        (fun z => ∑ i, PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) t z) y = 0
  rw [timeDerivative_sum _ hv t y, matrixDivergence_sum _ hA t y,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun i _ =>
    PeriodizedWave.linear_momentum_eq_zero (hχ i) (hs i)
      (ρ i) N (n i) (k i) (w i) t y)

end AdmissibleEuler.FiniteWaveAssembly

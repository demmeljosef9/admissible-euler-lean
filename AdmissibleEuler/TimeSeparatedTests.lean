module

public import AdmissibleEuler.LocalWeakStability
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The actual time-separated Euler tests

In the final proof the test is `φ(t,x) = ψ(t) g(x)`. The formulas below
derive its genuine descended derivatives and divergence, prove that it is
an allowed source test, and factor the actual weak residual into the scalar
pairings used in the temporal primitive argument. The initial value ψ(0)
is retained. No time regularity of the tested velocity is assumed in the
algebraic residual identity.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set
open scoped BigOperators ContDiff

/-- Multiplication by a scalar commutes with the actual descended spatial
derivative of a smooth lifted field. -/
theorem spatialDerivative_const_smul {d : ℕ}
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (c : ℝ) (y : Torus d) :
    spatialDerivative (fun x => c • g x) y = c • spatialDerivative g y := by
  have hderiv :=
    (spatialDerivative_hasFDerivAt g hg (torusRepresentative y)).const_smul c
  have heq : c • (fun z : SpatialVector d => g (torusProjection d z)) =
      (fun z : SpatialVector d => c • g (torusProjection d z)) := by
    funext z
    rfl
  rw [heq] at hderiv
  change fderiv ℝ (fun x : SpatialVector d => c • g (torusProjection d x))
    (torusRepresentative y) = _
  simpa only [torusProjection_representative] using hderiv.fderiv

/-- The actual divergence of a scalar multiple is the same scalar times
the divergence, in the fixed Euclidean coordinate convention. -/
theorem spatialDivergence_const_smul {d : ℕ}
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (c : ℝ) (y : Torus d) :
    spatialDivergence (fun x => c • g x) y = c * spatialDivergence g y := by
  unfold spatialDivergence
  simp_rw [spatialDerivative_const_smul g hg c y]
  change (∑ i : Fin d, c * (spatialDerivative g y (EuclideanSpace.single i (1 : ℝ))) i) =
    c * ∑ i : Fin d, (spatialDerivative g y (EuclideanSpace.single i (1 : ℝ))) i
  rw [Finset.mul_sum]

/-- Genuine smoothness of the separated test follows from smoothness in
time and smoothness of the Euclidean lift of the spatial field. -/
theorem timeSeparated_isSmoothSpaceTime {d : ℕ} (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x))) :
    IsSmoothSpaceTime (fun t x => ψ t • g x) := by
  exact (hψ.comp contDiff_fst).smul (hg.comp contDiff_snd)

/-- The temporal cutoff passes to the vector test without imposing a
condition on the test at time zero. -/
theorem timeSeparated_hasUpperTimeCutoff {d : ℕ} (ψ : ℝ → ℝ)
    (hcut : ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t → ψ t = 0)
    (g : Torus d → SpatialVector d) :
    HasUpperTimeCutoff (fun t x => ψ t • g x) := by
  obtain ⟨T, hT, hzero⟩ := hcut
  refine ⟨T, hT, ?_⟩
  intro t ht x
  change ψ t • g x = 0
  rw [hzero t ht, zero_smul]

/-- The scalar derivative of the temporal factor gives the genuine
time derivative of the vector-valued test. -/
theorem timeDerivative_timeSeparated {d : ℕ} (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (g : Torus d → SpatialVector d)
    (t : ℝ) (x : Torus d) :
    timeDerivative (fun s y => ψ s • g y) t x = deriv ψ t • g x := by
  exact (((hψ.differentiable (by simp)) t).hasDerivAt.smul_const (g x)).deriv

/-- A smooth spatially divergence-free field gives an actual admissible
Euler test after multiplication by any smooth temporal cutoff. -/
theorem timeSeparated_isDivergenceFreeTest {d : ℕ} (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ)
    (hcut : ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t → ψ t = 0)
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (hdiv : ∀ x, spatialDivergence g x = 0) :
    IsDivergenceFreeTest (fun t x => ψ t • g x) := by
  refine ⟨⟨timeSeparated_isSmoothSpaceTime ψ hψ g hg,
    timeSeparated_hasUpperTimeCutoff ψ hcut g⟩, ?_⟩
  intro t _ht x
  rw [spatialDivergence_const_smul g hg (ψ t) x, hdiv x, mul_zero]

/-- Exact factorization of the actual weak residual into scalar temporal
pairings. Every spatial split uses the proved L² test integrability; the
initial term remains `ψ(0)` times the prescribed initial pairing. -/
theorem ambientEulerResidual_timeSeparated {d : ℕ}
    (u₀ : VelocityL2 d) (u : ℝ → VelocityL2 d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x))) :
    ambientEulerResidual u₀ u (fun t x => ψ t • g x) =
      (∫ t in Ici (0 : ℝ),
        (∫ x : Torus d, inner ℝ (u t x) (g x) ∂torusVolume d) * deriv ψ t +
        (∫ x : Torus d, inner ℝ (u t x) (spatialDerivative g x (u t x))
          ∂torusVolume d) * ψ t) +
        (∫ x : Torus d, inner ℝ (u₀ x) (g x) ∂torusVolume d) * ψ 0 := by
  have hgc : Continuous g :=
    (torusProjection_isOpenQuotientMap d).continuous_comp_iff.mp hg.continuous
  have hAc := spatialDerivative_continuous g hg
  unfold ambientEulerResidual
  congr 1
  · apply integral_congr_ae
    filter_upwards with t
    simp_rw [timeDerivative_timeSeparated ψ hψ g,
      spatialDerivative_const_smul g hg, ContinuousLinearMap.smul_apply,
      real_inner_smul_right]
    rw [integral_add
      ((velocity_inner_continuous_integrable (u t) g hgc).const_mul (deriv ψ t))
      ((velocity_inner_operator_integrable (u t) (spatialDerivative g) hAc).const_mul (ψ t)),
      integral_const_mul, integral_const_mul]
    ring
  · simp_rw [real_inner_smul_right]
    rw [integral_const_mul]
    ring

/-- The actual distributional Euler equation implies the scalar weak
identity used to reconstruct each smooth spatial test pairing. -/
theorem ambientEuler_equation_timeSeparated {d : ℕ}
    (u₀ : VelocityL2 d) (u : ℝ → VelocityL2 d)
    (heq : ∀ φ : ℝ → Torus d → SpatialVector d, IsDivergenceFreeTest φ →
      ambientEulerResidual u₀ u φ = 0)
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (hdiv : ∀ x, spatialDivergence g x = 0)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcut : ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t → ψ t = 0) :
    (∫ t in Ici (0 : ℝ),
      (∫ x : Torus d, inner ℝ (u t x) (g x) ∂torusVolume d) * deriv ψ t +
      (∫ x : Torus d, inner ℝ (u t x) (spatialDerivative g x (u t x))
        ∂torusVolume d) * ψ t) +
      (∫ x : Torus d, inner ℝ (u₀ x) (g x) ∂torusVolume d) * ψ 0 = 0 := by
  rw [← ambientEulerResidual_timeSeparated u₀ u ψ hψ g hg]
  exact heq _ (timeSeparated_isDivergenceFreeTest ψ hψ hcut g hg hdiv)

end AdmissibleEuler

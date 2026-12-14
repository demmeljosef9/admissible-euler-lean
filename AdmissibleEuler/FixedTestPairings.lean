module

public import AdmissibleEuler.TimeSeparatedTests
public import AdmissibleEuler.TemporalPrimitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrability and bounds for the final scalar test pairings

The actual weighted limit has locally integrable linear and quadratic
spatial pairings against a fixed smooth field. Its almost-everywhere
energy bound also bounds the quadratic pairing by `2 C E`, where C is
any uniform bound for the spatial derivative's operator norm. This is
the estimate used for the Lipschitz primitive in the final proof.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped ContDiff

/-- The linear pairing of the actual weighted limit with a fixed
continuous spatial test is integrable on every finite source interval. -/
theorem fixed_linear_pairing_intervalIntegrable {d : ℕ}
    (u : WeightedVelocityL2 d) (g : Torus d → SpatialVector d)
    (hg : Continuous g) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable
      (fun t => ∫ x : Torus d, inner ℝ (u t x) (g x) ∂torusVolume d)
      volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
  exact weighted_linear_test_integrableOn_Icc (fun _ => g)
    (hg.comp continuous_snd) T u

/-- The quadratic pairing is locally integrable for the same weighted
limit; this does not need an energy ceiling or weak time continuity. -/
theorem fixed_quadratic_pairing_intervalIntegrable {d : ℕ}
    (u : WeightedVelocityL2 d) (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable
      (fun t => ∫ x : Torus d, inner ℝ (u t x)
        (spatialDerivative g x (u t x)) ∂torusVolume d) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
  exact weighted_quadratic_test_integrableOn_Icc (fun _ => spatialDerivative g)
    ((spatialDerivative_continuous g hg).comp continuous_snd) T u

/-- The genuine quadratic spatial integral is controlled by a uniform
operator bound and twice the actual kinetic energy. No matrix positivity
or symmetry is needed for the test operator field. -/
theorem quadratic_pairing_norm_le_two_mul_energy {d : ℕ}
    (u : VelocityL2 d)
    (A : Torus d → SpatialVector d →L[ℝ] SpatialVector d)
    (hA : Continuous A) {C : ℝ} (hC : ∀ x, ‖A x‖ ≤ C) :
    ‖∫ x : Torus d, inner ℝ (u x) (A x (u x)) ∂torusVolume d‖ ≤
      2 * C * kineticEnergy u := by
  have hpoint (x : Torus d) :
      ‖inner ℝ (u x) (A x (u x))‖ ≤ C * ‖u x‖ ^ 2 := by
    calc
      ‖inner ℝ (u x) (A x (u x))‖ ≤ ‖u x‖ * ‖A x (u x)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u x‖ * (‖A x‖ * ‖u x‖) :=
        mul_le_mul_of_nonneg_left ((A x).le_opNorm (u x)) (norm_nonneg _)
      _ ≤ ‖u x‖ * (C * ‖u x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)) (norm_nonneg _)
      _ = C * ‖u x‖ ^ 2 := by ring
  calc
    ‖∫ x : Torus d, inner ℝ (u x) (A x (u x)) ∂torusVolume d‖ ≤
        ∫ x : Torus d, ‖inner ℝ (u x) (A x (u x))‖ ∂torusVolume d :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : Torus d, C * ‖u x‖ ^ 2 ∂torusVolume d :=
      integral_mono_ae (velocity_inner_operator_integrable u A hA).norm
        ((velocity_integrable_norm_sq u).const_mul C)
        (Filter.Eventually.of_forall hpoint)
    _ = 2 * C * kineticEnergy u := by
      rw [integral_const_mul, kineticEnergy_eq_integral]
      ring

/-- The source a.e. energy ceiling yields exactly the scalar bound used
for the Lipschitz time primitive. The operator bound C concerns the fixed
spatial test, and is independent of time and the approximation index. -/
theorem fixed_quadratic_pairing_bound_ae {d : ℕ}
    (u : ℝ → VelocityL2 d) {E : ℝ}
    (hE : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), kineticEnergy (u t) ≤ E)
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    {C : ℝ} (hC : ∀ x, ‖spatialDerivative g x‖ ≤ C) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ‖∫ x : Torus d, inner ℝ (u t x) (spatialDerivative g x (u t x))
        ∂torusVolume d‖ ≤ 2 * C * E := by
  have hC0 : 0 ≤ C := (norm_nonneg (spatialDerivative g (0 : Torus d))).trans (hC 0)
  filter_upwards [hE] with t ht
  exact (quadratic_pairing_norm_le_two_mul_energy (u t) (spatialDerivative g)
    (spatialDerivative_continuous g hg) hC).trans
      (mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) hC0))

/-- The actual scalar primitive of the Euler pairing with a fixed spatial
test. Its first term is the pairing with the prescribed initial datum. -/
def eulerPairingPrimitive {d : ℕ} (u₀ : VelocityL2 d)
    (u : WeightedVelocityL2 d) (g : Torus d → SpatialVector d) (t : ℝ) : ℝ :=
  (∫ x : Torus d, inner ℝ (u₀ x) (g x) ∂torusVolume d) +
    ∫ s in (0 : ℝ)..t, ∫ x : Torus d,
      inner ℝ (u s x) (spatialDerivative g x (u s x)) ∂torusVolume d

/-- The primitive used for representative reconstruction is continuous
on the whole closed half-line for the actual weighted limit. -/
theorem eulerPairingPrimitive_continuousOn {d : ℕ} (u₀ : VelocityL2 d)
    (u : WeightedVelocityL2 d) (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x))) :
    ContinuousOn (eulerPairingPrimitive u₀ u g) (Ici (0 : ℝ)) := by
  exact TemporalPrimitive.primitive_continuousOn_Ici _
    (fun T hT => fixed_quadratic_pairing_intervalIntegrable u g hg hT)

/-- The actual distributional Euler equation supplies a continuous
representative of each smooth divergence-free test pairing. Its value at
time zero is the prescribed initial pairing, not an extra trace premise.
-/
theorem weightedEuler_pairing_eq_primitive_ae {d : ℕ} (u₀ : VelocityL2 d)
    (u : WeightedVelocityL2 d)
    (heq : ∀ φ : ℝ → Torus d → SpatialVector d, IsDivergenceFreeTest φ →
      ambientEulerResidual u₀ (u : ℝ → VelocityL2 d) φ = 0)
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    (hdiv : ∀ x, spatialDivergence g x = 0) :
    (fun t => ∫ x : Torus d, inner ℝ (u t x) (g x) ∂torusVolume d)
      =ᵐ[volume.restrict (Ici (0 : ℝ))] eulerPairingPrimitive u₀ u g := by
  have hgc : Continuous g :=
    (torusProjection_isOpenQuotientMap d).continuous_comp_iff.mp hg.continuous
  exact TemporalPrimitive.ae_eq_primitive_of_halfLineWeak _
    (fun T hT => fixed_linear_pairing_intervalIntegrable u g hgc hT)
    (fun T hT => fixed_quadratic_pairing_intervalIntegrable u g hg hT)
    (fun ψ hψ hcut => ambientEuler_equation_timeSeparated u₀
      (u : ℝ → VelocityL2 d) heq g hg hdiv ψ hψ hcut)

/-- The source energy ceiling gives the exact Lipschitz estimate for the
same continuous scalar representative at every pair of nonnegative times.
-/
theorem eulerPairingPrimitive_abs_sub_le {d : ℕ} (u₀ : VelocityL2 d)
    (u : WeightedVelocityL2 d) {E : ℝ}
    (hE : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), kineticEnergy (u t) ≤ E)
    (g : Torus d → SpatialVector d)
    (hg : ContDiff ℝ ∞ (fun x : SpatialVector d => g (torusProjection d x)))
    {C : ℝ} (hC : ∀ x, ‖spatialDerivative g x‖ ≤ C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |eulerPairingPrimitive u₀ u g t - eulerPairingPrimitive u₀ u g s| ≤
      (2 * C * E) * |t - s| := by
  apply TemporalPrimitive.primitive_abs_sub_le _
    (fun T hT => fixed_quadratic_pairing_intervalIntegrable u g hg hT) _ hs ht
  simpa only [Real.norm_eq_abs] using
    fixed_quadratic_pairing_bound_ae (u : ℝ → VelocityL2 d) hE g hg hC

end AdmissibleEuler

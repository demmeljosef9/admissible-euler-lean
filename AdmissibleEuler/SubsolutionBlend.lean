module

public import AdmissibleEuler.MomentTimeIntegrals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Convex combinations of genuine measure-valued subsolutions

The convex combination in Lemma 3 has a positive covariance correction:
the new Reynolds defect is the weighted sum of the two original defects
plus `θ * (1 - θ)` times the genuine tensor measure of the velocity
difference. This is proved for actual `L²` classes and finite signed
measures, including singular moments. Every density product is integrable,
and the representative identities are used only almost everywhere.

The trace ceiling becomes `(1 - θ) * E + θ * F`, equivalently
`E - θ * (E - F)`. The weak equation is linear because both its spatial
and time integrals are proved integrable. The final theorem treats two
subsolutions with a common initial datum. Restarting at a positive time
and splicing with the earlier path are separate obligations; no such
splicing theorem is assumed or asserted here.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped BigOperators

/-- Exact covariance identity for the genuine tensor measures of two
`L²` velocities. The identity holds for every real coefficient. -/
theorem velocityMoment_convexBlend {d : ℕ} (u w : VelocityL2 d) (θ : ℝ) :
    velocityMoment ((1 - θ) • u + θ • w) =
      (1 - θ) • velocityMoment u + θ • velocityMoment w -
        (θ * (1 - θ)) • velocityMoment (u - w) := by
  funext i j
  ext s hs
  change velocityMoment ((1 - θ) • u + θ • w) i j s =
    (1 - θ) * velocityMoment u i j s + θ * velocityMoment w i j s -
      (θ * (1 - θ)) * velocityMoment (u - w) i j s
  rw [velocityMoment_apply _ i j hs, velocityMoment_apply u i j hs,
    velocityMoment_apply w i j hs, velocityMoment_apply (u - w) i j hs]
  have hu : Integrable (fun x : Torus d => (1 - θ) * (u x i * u x j))
      ((torusVolume d).restrict s) :=
    ((velocity_component_mul_integrable u i j).const_mul (1 - θ)).integrableOn
  have hw : Integrable (fun x : Torus d => θ * (w x i * w x j))
      ((torusVolume d).restrict s) :=
    ((velocity_component_mul_integrable w i j).const_mul θ).integrableOn
  have hd : Integrable
      (fun x : Torus d => (θ * (1 - θ)) * ((u - w) x i * (u - w) x j))
      ((torusVolume d).restrict s) :=
    ((velocity_component_mul_integrable (u - w) i j).const_mul
      (θ * (1 - θ))).integrableOn
  calc
    (∫ x in s, ((1 - θ) • u + θ • w) x i *
        ((1 - θ) • u + θ • w) x j ∂torusVolume d) =
        ∫ x in s, (1 - θ) * (u x i * u x j) + θ * (w x i * w x j) -
          (θ * (1 - θ)) * ((u - w) x i * (u - w) x j) ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add ((1 - θ) • u) (θ • w)),
        ae_restrict_of_ae (Lp.coeFn_smul (1 - θ) u),
        ae_restrict_of_ae (Lp.coeFn_smul θ w),
        ae_restrict_of_ae (Lp.coeFn_sub u w)] with x hadd hus hws hsub
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hadd hus hws hsub
      rw [hadd, hus, hws, hsub]
      change ((1 - θ) * u x i + θ * w x i) *
          ((1 - θ) * u x j + θ * w x j) =
        (1 - θ) * (u x i * u x j) + θ * (w x i * w x j) -
          (θ * (1 - θ)) * ((u x i - w x i) * (u x j - w x j))
      ring
    _ = (1 - θ) * (∫ x in s, u x i * u x j ∂torusVolume d) +
        θ * (∫ x in s, w x i * w x j ∂torusVolume d) -
        (θ * (1 - θ)) * (∫ x in s, (u - w) x i * (u - w) x j ∂torusVolume d) := by
      have hIntegralSub := integral_sub (hu.add hw) hd
      simp only [Pi.add_apply] at hIntegralSub
      rw [hIntegralSub, integral_add hu hw,
        integral_const_mul, integral_const_mul, integral_const_mul]

/-- The exact signed-measure Reynolds-defect identity in Lemma 3. -/
theorem reynoldsDefect_convexBlend {d : ℕ} (u w : VelocityL2 d)
    (V W : MatrixSignedMeasure d) (θ : ℝ) :
    ((1 - θ) • V + θ • W) - velocityMoment ((1 - θ) • u + θ • w) =
      (1 - θ) • (V - velocityMoment u) + θ • (W - velocityMoment w) +
        (θ * (1 - θ)) • velocityMoment (u - w) := by
  rw [velocityMoment_convexBlend]
  simp only [smul_sub]
  abel

/-- Setwise matrix positivity is preserved by addition of genuine matrix
signed measures. -/
theorem IsPosSemidefMeasure.add {d : ℕ} {V W : MatrixSignedMeasure d}
    (hV : IsPosSemidefMeasure V) (hW : IsPosSemidefMeasure W) :
    IsPosSemidefMeasure (V + W) := by
  intro s hs
  change Matrix.PosSemidef ((fun i j => V i j s) + (fun i j => W i j s))
  exact (hV s hs).add (hW s hs)

/-- Nonnegative scalar multiples preserve setwise matrix positivity. -/
theorem IsPosSemidefMeasure.smul {d : ℕ} {V : MatrixSignedMeasure d}
    (hV : IsPosSemidefMeasure V) {c : ℝ} (hc : 0 ≤ c) :
    IsPosSemidefMeasure (c • V) := by
  intro s hs
  change Matrix.PosSemidef (c • (fun i j => V i j s))
  exact (hV s hs).smul hc

/-- Positive defects of the two actual velocities imply a positive defect
for their convex combination, including the covariance correction. -/
theorem convexBlend_defect_posSemidef {d : ℕ} (u w : VelocityL2 d)
    (V W : MatrixSignedMeasure d) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hV : IsPosSemidefMeasure (V - velocityMoment u))
    (hW : IsPosSemidefMeasure (W - velocityMoment w)) :
    IsPosSemidefMeasure
      (((1 - θ) • V + θ • W) - velocityMoment ((1 - θ) • u + θ • w)) := by
  rw [reynoldsDefect_convexBlend]
  exact ((hV.smul (sub_nonneg.mpr hθ1)).add (hW.smul hθ)).add
    ((velocityMoment_isPosSemidefMeasure (u - w)).smul
      (mul_nonneg hθ (sub_nonneg.mpr hθ1)))

/-- The literal half-trace mass is linear under the same combination. -/
theorem halfTrace_convexBlend {d : ℕ} (V W : MatrixSignedMeasure d)
    (θ : ℝ) (s : Set (Torus d)) :
    (1 / 2 : ℝ) * (∑ i : Fin d, ((1 - θ) • V + θ • W) i i s) =
      (1 - θ) * ((1 / 2 : ℝ) * ∑ i : Fin d, V i i s) +
        θ * ((1 / 2 : ℝ) * ∑ i : Fin d, W i i s) := by
  change (1 / 2 : ℝ) * (∑ i : Fin d, ((1 - θ) * V i i s + θ * W i i s)) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The two source trace ceilings give the corresponding combined ceiling.
For `F < E` and positive `θ`, its gap below `E` is `θ * (E - F)`. -/
theorem halfTrace_convexBlend_le {d : ℕ} (V W : MatrixSignedMeasure d)
    {θ E F : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hV : (1 / 2 : ℝ) * (∑ i : Fin d, V i i Set.univ) ≤ E)
    (hW : (1 / 2 : ℝ) * (∑ i : Fin d, W i i Set.univ) ≤ F) :
    (1 / 2 : ℝ) * (∑ i : Fin d, ((1 - θ) • V + θ • W) i i Set.univ) ≤
      (1 - θ) * E + θ * F := by
  rw [halfTrace_convexBlend]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr hθ1))
    (mul_le_mul_of_nonneg_left hW hθ)

/-- The same moment witnesses give the energy bound for the blended actual
`L²` velocity, by the proved signed-measure defect argument. -/
theorem kineticEnergy_convexBlend_le_of_defects {d : ℕ}
    (u w : VelocityL2 d) (V W : MatrixSignedMeasure d) {θ E F : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hV : IsPosSemidefMeasure (V - velocityMoment u))
    (hW : IsPosSemidefMeasure (W - velocityMoment w))
    (hEV : (1 / 2 : ℝ) * (∑ i : Fin d, V i i Set.univ) ≤ E)
    (hFW : (1 / 2 : ℝ) * (∑ i : Fin d, W i i Set.univ) ≤ F) :
    kineticEnergy ((1 - θ) • u + θ • w) ≤ (1 - θ) * E + θ * F := by
  exact kineticEnergy_le_of_posSemidef_defect _ _
    (convexBlend_defect_posSemidef u w V W hθ hθ1 hV hW)
    (halfTrace_convexBlend_le V W hθ hθ1 hEV hFW)

/-- Actual signed-measure integration is homogeneous in the measure. -/
theorem signedMeasurePairing_smul_measure {d : ℕ}
    (ν : SignedMeasure (Torus d)) (c : ℝ) (f : C(Torus d, ℝ)) :
    signedMeasurePairing (c • ν) f = c * signedMeasurePairing ν f := by
  simpa only [signedMeasurePairing_apply, smul_eq_mul] using
    (VectorMeasure.integral_smul_vectorMeasure (μ := ν)
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (f : Torus d → ℝ) c)

/-- The genuine matrix-measure contraction is homogeneous in the moment.
-/
theorem matrixMeasurePairing_smul_measure {d : ℕ}
    (V : MatrixSignedMeasure d) (c : ℝ) (A : MatrixTestField d) :
    matrixMeasurePairing (c • V) A = c * matrixMeasurePairing V A := by
  change (∑ i : Fin d, ∑ j : Fin d, signedMeasurePairing (c • V i j) (A i j)) =
    c * ∑ i : Fin d, ∑ j : Fin d, signedMeasurePairing (V i j) (A i j)
  simp only [signedMeasurePairing_smul_measure, Finset.mul_sum]

/-- Scalar continuous-test weak measurability is preserved by the actual
convex blend; no norm measurability of the measure-valued path is assumed.
-/
theorem IsWeaklyMeasurableMoment.convexBlend {d : ℕ}
    {V W : ℝ → MatrixSignedMeasure d} (hV : IsWeaklyMeasurableMoment V)
    (hW : IsWeaklyMeasurableMoment W) (θ : ℝ) :
    IsWeaklyMeasurableMoment (fun t => (1 - θ) • V t + θ • W t) := by
  intro i j f
  have heq : (fun t => signedMeasurePairing (((1 - θ) • V t + θ • W t) i j) f) =
      (fun t => (1 - θ) * signedMeasurePairing (V t i j) f +
        θ * signedMeasurePairing (W t i j) f) := by
    funext t
    change signedMeasurePairing ((1 - θ) • V t i j + θ • W t i j) f = _
    rw [signedMeasurePairing_add_measure, signedMeasurePairing_smul_measure,
      signedMeasurePairing_smul_measure]
  rw [heq]
  exact ((hV i j f).const_mul (1 - θ)).add ((hW i j f).const_mul θ)

/-- Linearity of the actual spatial integral of an `L²` velocity against
a continuous test. The identity uses the genuine integrable Hilbert-space
pairing and therefore needs no pointwise choice of `L²` representatives. -/
theorem linearSpatialPairing_smul_add {d : ℕ} (u w : VelocityL2 d)
    (a b : ℝ) (z : Torus d → SpatialVector d) (hz : Continuous z) :
    (∫ x : Torus d, inner ℝ ((a • u + b • w) x) (z x) ∂torusVolume d) =
      a * (∫ x : Torus d, inner ℝ (u x) (z x) ∂torusVolume d) +
        b * (∫ x : Torus d, inner ℝ (w x) (z x) ∂torusVolume d) := by
  rw [← inner_continuousFieldL2_eq_integral (a • u + b • w) z hz,
    ← inner_continuousFieldL2_eq_integral u z hz,
    ← inner_continuousFieldL2_eq_integral w z hz]
  simp only [inner_add_left, real_inner_smul_left]

/-- The genuine weak residual is affine under the blend of two source
subsolutions with the same initial datum. The time integrability needed
for splitting the integral is derived from the two source structures.
The test need only be smooth with compact time support for this identity.
-/
theorem IsSubsolution.residual_convexBlend {d : ℕ}
    {u₀ : SolenoidalL2 d} {E F : ℝ}
    {v w : ℝ → SolenoidalL2 d} {V W : ℝ → MatrixSignedMeasure d}
    (hv : IsSubsolution u₀ E v V) (hw : IsSubsolution u₀ F w W)
    (θ : ℝ) (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    subsolutionResidual u₀ (fun t => (1 - θ) • v t + θ • w t)
      (fun t => (1 - θ) • V t + θ • W t) φ hφ =
      (1 - θ) * subsolutionResidual u₀ v V φ hφ +
        θ * subsolutionResidual u₀ w W φ hφ := by
  let f : ℝ → ℝ := fun t =>
    (∫ x : Torus d, inner ℝ ((v t : VelocityL2 d) x)
      (timeDerivative φ t x) ∂torusVolume d) +
    matrixMeasurePairing (V t)
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))
  let g : ℝ → ℝ := fun t =>
    (∫ x : Torus d, inner ℝ ((w t : VelocityL2 d) x)
      (timeDerivative φ t x) ∂torusVolume d) +
    matrixMeasurePairing (W t)
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))
  have hf : IntegrableOn f (Set.Ici (0 : ℝ)) := hv.weakForm_time_integrable φ hφ
  have hg : IntegrableOn g (Set.Ici (0 : ℝ)) := hw.weakForm_time_integrable φ hφ
  calc
    subsolutionResidual u₀ (fun t => (1 - θ) • v t + θ • w t)
        (fun t => (1 - θ) • V t + θ • W t) φ hφ =
        (∫ t in Set.Ici (0 : ℝ), (1 - θ) * f t + θ * g t) +
          ∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d := by
      unfold subsolutionResidual
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      change (∫ x : Torus d,
          inner ℝ (((1 - θ) • (v t : VelocityL2 d) + θ • (w t : VelocityL2 d)) x)
            (timeDerivative φ t x) ∂torusVolume d) +
          matrixMeasurePairing ((1 - θ) • V t + θ • W t)
            (operatorTestField (spatialDerivative (φ t))
              (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))) = _
      rw [linearSpatialPairing_smul_add _ _ _ _ (timeDerivative φ t)
        ((timeDerivative_joint_continuous φ hφ.1).comp
          (continuous_const.prodMk continuous_id)),
        matrixMeasurePairing_add_measure, matrixMeasurePairing_smul_measure,
        matrixMeasurePairing_smul_measure]
      dsimp [f, g]
      ring
    _ = (1 - θ) * (∫ t in Set.Ici (0 : ℝ), f t) +
        θ * (∫ t in Set.Ici (0 : ℝ), g t) +
        ∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d := by
      rw [integral_add (hf.const_mul (1 - θ)) (hg.const_mul θ),
        integral_const_mul, integral_const_mul]
    _ = (1 - θ) * subsolutionResidual u₀ v V φ hφ +
        θ * subsolutionResidual u₀ w W φ hφ := by
      dsimp [f, g, subsolutionResidual]
      ring

/-- Two actual source subsolutions with the same initial datum can be
convexly blended. The resulting energy ceiling is the same convex
combination of their ceilings; all other source fields are proved for
the displayed velocity and moment witnesses. This is not a time-splicing
or restart theorem. -/
theorem IsSubsolution.convexBlend {d : ℕ}
    {u₀ : SolenoidalL2 d} {E F : ℝ}
    {v w : ℝ → SolenoidalL2 d} {V W : ℝ → MatrixSignedMeasure d}
    (hv : IsSubsolution u₀ E v V) (hw : IsSubsolution u₀ F w W)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsSubsolution u₀ ((1 - θ) * E + θ * F)
      (fun t => (1 - θ) • v t + θ • w t)
      (fun t => (1 - θ) • V t + θ • W t) := by
  refine
    { initial_energy_le := ?_
      weakly_continuous := ?_
      initial_eq := ?_
      symmetric := ?_
      weakly_measurable := hv.weakly_measurable.convexBlend hw.weakly_measurable θ
      equation := ?_
      positive_defect := ?_
      trace_bound := ?_ }
  · calc
      kineticEnergy (u₀ : VelocityL2 d) =
          (1 - θ) * kineticEnergy (u₀ : VelocityL2 d) +
            θ * kineticEnergy (u₀ : VelocityL2 d) := by ring
      _ ≤ (1 - θ) * E + θ * F := add_le_add
        (mul_le_mul_of_nonneg_left hv.initial_energy_le (sub_nonneg.mpr hθ1))
        (mul_le_mul_of_nonneg_left hw.initial_energy_le hθ)
  · have hcont : ContinuousOn
        ((1 - θ) • (fun t : ℝ => toWeakSpace ℝ (SolenoidalL2 d) (v t)) +
          θ • (fun t : ℝ => toWeakSpace ℝ (SolenoidalL2 d) (w t)))
        (Set.Ici (0 : ℝ)) :=
      (hv.weakly_continuous.const_smul (1 - θ)).add (hw.weakly_continuous.const_smul θ)
    have heq :
        ((1 - θ) • (fun t : ℝ => toWeakSpace ℝ (SolenoidalL2 d) (v t)) +
          θ • (fun t : ℝ => toWeakSpace ℝ (SolenoidalL2 d) (w t))) =
        (fun t : ℝ => toWeakSpace ℝ (SolenoidalL2 d) ((1 - θ) • v t + θ • w t)) := by
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    rw [heq] at hcont
    exact hcont
  · rw [hv.initial_eq, hw.initial_eq, ← add_smul, sub_add_cancel, one_smul]
  · intro t ht i j
    change (1 - θ) • V t i j + θ • W t i j = (1 - θ) • V t j i + θ • W t j i
    rw [hv.symmetric t ht i j, hw.symmetric t ht i j]
  · intro φ hφ
    rw [hv.residual_convexBlend hw θ φ hφ.1, hv.equation φ hφ, hw.equation φ hφ]
    ring
  · filter_upwards [hv.positive_defect, hw.positive_defect] with t hV hW
    exact convexBlend_defect_posSemidef (v t : VelocityL2 d) (w t : VelocityL2 d)
      (V t) (W t) hθ hθ1 hV hW
  · filter_upwards [hv.trace_bound, hw.trace_bound] with t hV hW
    exact halfTrace_convexBlend_le (V t) (W t) hθ hθ1 hV hW

end AdmissibleEuler

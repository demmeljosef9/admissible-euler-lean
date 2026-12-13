module

public import AdmissibleEuler.MovingWeakIntegrability
public import AdmissibleEuler.VariableScaleVelocityField
import Mathlib.Tactic.Ring

/-!
# The averaged moving velocity term is the actual velocity pairing

For every source time t ≥ a, the unclamped fixed-parameter moving velocity
agrees κ-almost everywhere with the already constructed solenoidal sample.
The exact affine time and spatial shift are reconciled before integration.
A fixed continuous spatial test gives an actual Hilbert functional, which
commutes with the genuine Bochner average. This identifies the averaged
linear weak term with the same existing variable-scale velocity.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter MovingSubsolutionEquation

variable {d : ℕ}

private theorem velocity_pairing_kernel_support :
    ∀ᵐ p ∂smoothingKernelVolume d, p ∈ tsupport (smoothingKernel d) := by
  have hm := (smoothingKernel_contDiff d).continuous.measurable.ennreal_ofReal
  rw [smoothingKernelVolume, ae_withDensity_iff hm]
  filter_upwards with p hp
  apply subset_tsupport _
  intro hz
  exact hp (by rw [hz]; simp)

private theorem variableScaleSample_eq_moving_ae
    (v : ℝ → SolenoidalL2 d) {a h t : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : a ≤ t) :
    variableScaleVelocitySample v a h t =ᵐ[smoothingKernelVolume d]
      (fun p : ℝ × SpatialVector d => movingVelocity v a (1 + h * p.1) (h • p.2) t) := by
  filter_upwards [velocity_pairing_kernel_support (d := d)] with p hp
  have hτ : 0 < p.1 := (smoothingKernel_tsupport_inside d hp).1.1
  have hs : 0 ≤ t + h * (t - a) * p.1 :=
    add_nonneg (ha.trans ht) (mul_nonneg (mul_nonneg hh (sub_nonneg.mpr ht)) hτ.le)
  have htime : affineTimeChange a (1 + h * p.1) t = t + h * (t - a) * p.1 := by
    unfold affineTimeChange
    ring
  have hshift : (t - a) • (h • p.2) = (h * (t - a)) • p.2 := by
    rw [smul_smul, mul_comm (t - a) h]
  change torusSolenoidalTranslation (torusProjection d ((h * (t - a)) • p.2))
      (v (max 0 (t + h * (t - a) * p.1))) =
    torusSolenoidalTranslation (torusProjection d ((t - a) • (h • p.2)))
      (v (affineTimeChange a (1 + h * p.1) t))
  rw [hshift, htime, max_eq_right hs]

private theorem variableScaleVelocity_eq_kernel_integral
    (v : ℝ → SolenoidalL2 d) (a h t : ℝ) :
    (∫ p, variableScaleVelocitySample v a h t p ∂smoothingKernelVolume d) =
      variableScaleVelocity v a h t := by
  rw [smoothingKernelVolume_integral]
  rfl

/-- Genuine kernel integrability and the exact fixed-test pairing formula
hold for the existing actual variable-scale velocity, including t=a.
The source and smoothing parameters are the same in both constructions. -/
theorem IsSubsolution.variableScaleVelocity_linear_pairing
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a h t : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : a ≤ t)
    (g : Torus d → SpatialVector d) (hg : Continuous g) :
    Integrable (fun p : ℝ × SpatialVector d =>
      ∫ x : Torus d,
        inner ℝ ((movingVelocity v a (1 + h * p.1) (h • p.2) t : VelocityL2 d) x)
          (g x) ∂torusVolume d) (smoothingKernelVolume d) ∧
    (∫ p : ℝ × SpatialVector d,
      (∫ x : Torus d,
        inner ℝ ((movingVelocity v a (1 + h * p.1) (h • p.2) t : VelocityL2 d) x)
          (g x) ∂torusVolume d) ∂smoothingKernelVolume d) =
      ∫ x : Torus d, inner ℝ ((variableScaleVelocity v a h t : VelocityL2 d) x)
        (g x) ∂torusVolume d := by
  let L : SolenoidalL2 d →L[ℝ] ℝ :=
    (innerSL ℝ (continuousFieldL2 g hg)).comp (solenoidalSubspace d).subtypeL
  have hi := variableScaleVelocitySample_integrable_kernel v a h t
    hsub.weakly_continuous hsub.kineticEnergy_le
  have hpoint : (fun p => L (variableScaleVelocitySample v a h t p))
      =ᵐ[smoothingKernelVolume d]
      (fun p : ℝ × SpatialVector d => ∫ x : Torus d,
        inner ℝ ((movingVelocity v a (1 + h * p.1) (h • p.2) t : VelocityL2 d) x)
          (g x) ∂torusVolume d) := by
    filter_upwards [variableScaleSample_eq_moving_ae v ha hh ht] with p hp
    rw [hp]
    change inner ℝ (continuousFieldL2 g hg)
      (movingVelocity v a (1 + h * p.1) (h • p.2) t : VelocityL2 d) = _
    rw [real_inner_comm]
    exact inner_continuousFieldL2_eq_integral _ g hg
  refine ⟨(L.integrable_comp hi).congr hpoint, ?_⟩
  calc
    _ = ∫ p, L (variableScaleVelocitySample v a h t p) ∂smoothingKernelVolume d :=
      integral_congr_ae hpoint.symm
    _ = L (∫ p, variableScaleVelocitySample v a h t p ∂smoothingKernelVolume d) :=
      L.integral_comp_comm hi
    _ = L (variableScaleVelocity v a h t) := by rw [variableScaleVelocity_eq_kernel_integral]
    _ = _ := by
      change inner ℝ (continuousFieldL2 g hg) (variableScaleVelocity v a h t : VelocityL2 d) = _
      rw [real_inner_comm]
      exact inner_continuousFieldL2_eq_integral _ g hg

end AdmissibleEuler

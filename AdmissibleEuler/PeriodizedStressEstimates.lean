module

public import AdmissibleEuler.PeriodizedWaveEstimates
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Ring

/-!
# Stress remainder for the actual localized torus wave

The material potential is the periodization of the material derivative of
the same Euclidean potential that defines the actual velocity and stress.
Its support remains inside the fixed cutoff support, so the existing chart
pullback transfers its proved Euclidean `1/N` bound to the torus.

The stress estimate uses the elementwise matrix norm. Its constant is
exactly `2 * ‖w‖ * velocityConstant + 2 * materialPotentialConstant`, with
the cutoff, amplitude, and vectors fixed before the frequency. No operator
norm comparison, positivity claim, or cuboid assembly is used here.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.PeriodizedStressEstimates

open Set
open scoped ContDiff Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The twice-symmetrized outer product has the stated elementwise norm
bound, using the genuine Euclidean norms of its two vectors. -/
theorem symmetricTensor_norm_le (a b : SpatialVector d) :
    ‖LocalizedStress.symmetricTensor a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  have hnonneg : 0 ≤ 2 * ‖a‖ * ‖b‖ :=
    mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg a)) (norm_nonneg b)
  apply (Matrix.norm_le_iff hnonneg).2
  intro i j
  change ‖a i * b j + a j * b i‖ ≤ 2 * ‖a‖ * ‖b‖
  calc
    ‖a i * b j + a j * b i‖ ≤ ‖a i * b j‖ + ‖a j * b i‖ :=
      norm_add_le _ _
    _ = ‖a i‖ * ‖b j‖ + ‖a j‖ * ‖b i‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ :=
      add_le_add
        (mul_le_mul (PiLp.norm_apply_le a i) (PiLp.norm_apply_le b j)
          (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (PiLp.norm_apply_le a j) (PiLp.norm_apply_le b i)
          (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖a‖ * ‖b‖ := by ring

/-- The actual periodized material potential obeys the Euclidean cutoff
derivative bound, with no overlapping translates inside the source chart. -/
theorem materialPotential_norm_le
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (N : ℝ) (hN : 1 ≤ N) (t : ℝ) (y : Torus d) :
    ‖SpaceTimePeriodization.periodize
      (LocalizedStress.materialDerivative w
        (PeriodizedWave.euclideanPotential χ ρ N n k w)) t y‖ ≤
      WaveBounds.materialPotentialConstant χ ρ n k w / N := by
  have hsource : tsupport (WaveProfile.scalarSource χ N k w) ⊆ tsupport χ :=
    tsupport_mul_subset_left
  have hm : tsupport (LocalizedStress.materialDerivative w
      (PeriodizedWave.euclideanPotential χ ρ N n k w)) ⊆ tsupport χ :=
    (tsupport_fderiv_apply_subset ℝ ((1 : ℝ), w)).trans
      ((PeriodizedWave.potential_tsupport_subset ρ N n k
        (WaveProfile.scalarSource χ N k w)).trans hsource)
  have hpullback : SpaceTimePeriodization.periodize
      (LocalizedStress.materialDerivative w
        (PeriodizedWave.euclideanPotential χ ρ N n k w)) t y =
      LocalizedStress.materialDerivative w
        (PeriodizedWave.euclideanPotential χ ρ N n k w) (t, torusRepresentative y) := by
    simpa only [torusProjection_representative] using
      (SpaceTimePeriodization.periodize_projection_eq_of_support_in_chart
        ((subset_tsupport _).trans (hm.trans hchart))
        (PeriodizedWaveEstimates.representative_mem_spatialChart y) t)
  rw [hpullback]
  exact WaveBounds.materialPotential_norm_le hχ hs ρ n k w hn hk hnk N hN
    (t, torusRepresentative y)

/-- The actual symmetric matrix stress differs from the leading velocity
tensor by the source's explicit, frequency-independent `1/N` bound. -/
theorem stress_remainder_norm_le
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (N : ℝ) (hN : 1 ≤ N) (t : ℝ) (y : Torus d) :
    ‖PeriodizedWave.stress χ ρ N n k w t y -
      LocalizedStress.symmetricTensor w
        (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w t y)‖ ≤
      (2 * ‖w‖ * WaveBounds.velocityConstant χ ρ n k +
        2 * WaveBounds.materialPotentialConstant χ ρ n k w) / N := by
  let e : SpatialVector d := PeriodizedWave.velocity χ ρ N n k w t y -
    PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w t y
  let m : SpatialVector d := SpaceTimePeriodization.periodize
    (LocalizedStress.materialDerivative w
      (PeriodizedWave.euclideanPotential χ ρ N n k w)) t y
  have he : ‖e‖ ≤ WaveBounds.velocityConstant χ ρ n k / N :=
    PeriodizedWaveEstimates.velocity_remainder_norm_le
      hχ hs hchart ρ n k w hn hk hnk N hN t y
  have hm : ‖m‖ ≤ WaveBounds.materialPotentialConstant χ ρ n k w / N :=
    materialPotential_norm_le hχ hs hchart ρ n k w hn hk hnk N hN t y
  have hZ : PeriodizedWave.stress χ ρ N n k w t y -
      LocalizedStress.symmetricTensor w
        (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w t y) =
      LocalizedStress.symmetricTensor w e - LocalizedStress.symmetricTensor k m :=
    PeriodizedWave.stress_sub_symmetricTensor_eq hs ρ N n k w
      (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w t y) t y
  rw [hZ]
  calc
    ‖LocalizedStress.symmetricTensor w e - LocalizedStress.symmetricTensor k m‖ ≤
        ‖LocalizedStress.symmetricTensor w e‖ + ‖LocalizedStress.symmetricTensor k m‖ :=
      norm_sub_le _ _
    _ ≤ 2 * ‖w‖ * ‖e‖ + 2 * ‖k‖ * ‖m‖ :=
      add_le_add (symmetricTensor_norm_le w e) (symmetricTensor_norm_le k m)
    _ = 2 * ‖w‖ * ‖e‖ + 2 * ‖m‖ := by simp only [hk, mul_one]
    _ ≤ 2 * ‖w‖ * (WaveBounds.velocityConstant χ ρ n k / N) +
        2 * (WaveBounds.materialPotentialConstant χ ρ n k w / N) :=
      add_le_add
        (mul_le_mul_of_nonneg_left he
          (mul_nonneg (by norm_num) (norm_nonneg w)))
        (mul_le_mul_of_nonneg_left hm (by norm_num))
    _ = (2 * ‖w‖ * WaveBounds.velocityConstant χ ρ n k +
        2 * WaveBounds.materialPotentialConstant χ ρ n k w) / N := by ring

end AdmissibleEuler.PeriodizedStressEstimates

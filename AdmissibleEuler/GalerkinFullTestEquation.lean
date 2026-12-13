module

public import AdmissibleEuler.GalerkinWeakEquation
public import AdmissibleEuler.FixedTestPairings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing Galerkin residual for every source test

The actual finite-mode weak equation extends to every original smooth
divergence-free test by the three already proved uniform Fourier
approximations. The comparison estimate is uniform in the Galerkin cutoff:
the initial and time-derivative terms use the common velocity norm bound,
and the spatial-derivative term uses the common kinetic-energy ceiling.

A single finite time interval controls every regularization of a fixed
test. The finite-mode identity retains exactly the initial datum `P_N u₀`.
This module proves convergence of its full-test residual along the original
sequence of all Galerkin cutoffs. It does not choose another subsequence or
pass to a limiting velocity or moment family.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set FourierTestApproximation
open scoped InnerProductSpace Topology NNReal

private theorem linear_pairing_norm_le {d : ℕ} (u : VelocityL2 d)
    (b : Torus d → SpatialVector d) (hb : Continuous b)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖b x‖ ≤ C) :
    ‖∫ x : Torus d, inner ℝ (u x) (b x) ∂torusVolume d‖ ≤
      ‖u‖ * ‖ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ‖ * C := by
  let b' : C(Torus d, SpatialVector d) := ⟨b, hb⟩
  let L : C(Torus d, SpatialVector d) →L[ℝ] VelocityL2 d :=
    ContinuousMap.toLp 2 (torusVolume d) ℝ
  have hb' : ‖b'‖ ≤ C := (b'.norm_le hC).mpr hbound
  have hL : ‖continuousFieldL2 b hb‖ ≤ ‖L‖ * C := by
    change ‖L b'‖ ≤ ‖L‖ * C
    exact (L.le_opNorm b').trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg L))
  rw [← inner_continuousFieldL2_eq_integral u b hb]
  calc
    ‖inner ℝ u (continuousFieldL2 b hb)‖ ≤ ‖u‖ * ‖continuousFieldL2 b hb‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖L‖ * C) := mul_le_mul_of_nonneg_left hL (norm_nonneg u)
    _ = _ := by dsimp [L]; ring

private theorem spatial_pairing_sub_norm_le {d : ℕ} (u : VelocityL2 d)
    (b c : Torus d → SpatialVector d) (hb : Continuous b) (hc : Continuous c)
    (A D : Torus d → SpatialVector d →L[ℝ] SpatialVector d)
    (hA : Continuous A) (hD : Continuous D) (εt εx : ℝ≥0)
    (htime : ∀ x, ‖b x - c x‖ ≤ (εt : ℝ))
    (hspace : ∀ x, ‖A x - D x‖ ≤ (εx : ℝ)) :
    ‖(∫ x : Torus d, inner ℝ (u x) (b x) + inner ℝ (u x) (A x (u x))
        ∂torusVolume d) -
      (∫ x : Torus d, inner ℝ (u x) (c x) + inner ℝ (u x) (D x (u x))
        ∂torusVolume d)‖ ≤
      ‖u‖ * ‖ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ‖ *
        (εt : ℝ) + 2 * (εx : ℝ) * kineticEnergy u := by
  have hib := velocity_inner_continuous_integrable u b hb
  have hic := velocity_inner_continuous_integrable u c hc
  have hiA := velocity_inner_operator_integrable u A hA
  have hiD := velocity_inner_operator_integrable u D hD
  have heq :
      (∫ x : Torus d, inner ℝ (u x) (b x) + inner ℝ (u x) (A x (u x))
        ∂torusVolume d) -
      (∫ x : Torus d, inner ℝ (u x) (c x) + inner ℝ (u x) (D x (u x))
        ∂torusVolume d) =
      (∫ x : Torus d, inner ℝ (u x) ((b - c) x) ∂torusVolume d) +
      (∫ x : Torus d, inner ℝ (u x) ((A - D) x (u x)) ∂torusVolume d) := by
    rw [integral_add hib hiA, integral_add hic hiD]
    rw [show (∫ x : Torus d, inner ℝ (u x) ((b - c) x) ∂torusVolume d) =
        (∫ x : Torus d, inner ℝ (u x) (b x) ∂torusVolume d) -
          ∫ x : Torus d, inner ℝ (u x) (c x) ∂torusVolume d by
      simp only [Pi.sub_apply, inner_sub_right]
      exact integral_sub hib hic]
    rw [show (∫ x : Torus d, inner ℝ (u x) ((A - D) x (u x)) ∂torusVolume d) =
        (∫ x : Torus d, inner ℝ (u x) (A x (u x)) ∂torusVolume d) -
          ∫ x : Torus d, inner ℝ (u x) (D x (u x)) ∂torusVolume d by
      simp only [Pi.sub_apply, ContinuousLinearMap.sub_apply, inner_sub_right]
      exact integral_sub hiA hiD]
    ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add
    (linear_pairing_norm_le u (b - c) (hb.sub hc) εt.property htime)
    (quadratic_pairing_norm_le_two_mul_energy u (A - D) (hA.sub hD) hspace))

/-- A comparison estimate uniform in every Galerkin cutoff. The initial
error, time-derivative error and operator-norm spatial-derivative error may
be chosen separately. Only the derivative difference must vanish after the
common finite time bound; both tests retain their actual time-zero values.
-/
theorem galerkin_weakEulerResidual_sub_norm_le {d : ℕ}
    (u₀ : SolenoidalL2 d)
    (φ ψ : ℝ → Torus d → SpatialVector d)
    (hφ : IsSmoothVectorTest φ) (hψ : IsSmoothVectorTest ψ)
    (B : ℝ) (hB : 0 ≤ B) (ε₀ εt εx : ℝ≥0)
    (hzero : ∀ x, ‖φ 0 x - ψ 0 x‖ ≤ (ε₀ : ℝ))
    (htime : ∀ t ∈ Icc (0 : ℝ) B, ∀ x,
      ‖timeDerivative φ t x - timeDerivative ψ t x‖ ≤ (εt : ℝ))
    (hspace : ∀ t ∈ Icc (0 : ℝ) B, ∀ x,
      ‖spatialDerivative (φ t) x - spatialDerivative (ψ t) x‖ ≤ (εx : ℝ))
    (htail : ∀ t, B ≤ t →
      timeDerivative φ t = timeDerivative ψ t ∧
      spatialDerivative (φ t) = spatialDerivative (ψ t)) :
    let K₂ := ‖ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ‖
    ∀ N : ℕ,
      ‖weakEulerResidual (galerkinProjection d N u₀) (galerkinVelocity d N u₀) φ -
        weakEulerResidual (galerkinProjection d N u₀) (galerkinVelocity d N u₀) ψ‖ ≤
        K₂ * ‖u₀‖ * ((ε₀ : ℝ) + B * (εt : ℝ)) +
          2 * B * kineticEnergy (u₀ : VelocityL2 d) * (εx : ℝ) := by
  dsimp only
  let K₂ := ‖ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ‖
  have hK₂ : 0 ≤ K₂ :=
    norm_nonneg (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ)
  intro N
  let F : ℝ → ℝ := fun t => ∫ x : Torus d,
    inner ℝ ((galerkinVelocity d N u₀ t : VelocityL2 d) x) (timeDerivative φ t x) +
      inner ℝ ((galerkinVelocity d N u₀ t : VelocityL2 d) x)
        (spatialDerivative (φ t) x ((galerkinVelocity d N u₀ t : VelocityL2 d) x))
      ∂torusVolume d
  let G : ℝ → ℝ := fun t => ∫ x : Torus d,
    inner ℝ ((galerkinVelocity d N u₀ t : VelocityL2 d) x) (timeDerivative ψ t x) +
      inner ℝ ((galerkinVelocity d N u₀ t : VelocityL2 d) x)
        (spatialDerivative (ψ t) x ((galerkinVelocity d N u₀ t : VelocityL2 d) x))
      ∂torusVolume d
  have hweak : ContinuousOn
      (fun t => toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d N u₀ t))
      (Ici (0 : ℝ)) := by
    have h := ((toWeakSpaceCLM ℝ (SolenoidalL2 d)).continuous.comp
      (galerkinVelocity_continuous d N u₀) :)
    have hcont : Continuous
        (fun t => toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d N u₀ t)) := by
      simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using h
    exact hcont.continuousOn
  have hF : IntegrableOn F (Ici (0 : ℝ)) :=
    weakEuler_time_integrable (galerkinVelocity d N u₀) φ hweak hφ
  have hG : IntegrableOn G (Ici (0 : ℝ)) :=
    weakEuler_time_integrable (galerkinVelocity d N u₀) ψ hweak hψ
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) B) :
      ‖F t - G t‖ ≤ K₂ * ‖u₀‖ * (εt : ℝ) +
        2 * (εx : ℝ) * kineticEnergy (u₀ : VelocityL2 d) := by
    have hcφ : Continuous (timeDerivative φ t) :=
      (timeDerivative_joint_continuous φ hφ.1).comp
        (continuous_const.prodMk continuous_id)
    have hcψ : Continuous (timeDerivative ψ t) :=
      (timeDerivative_joint_continuous ψ hψ.1).comp
        (continuous_const.prodMk continuous_id)
    calc
      ‖F t - G t‖ ≤
          ‖(galerkinVelocity d N u₀ t : VelocityL2 d)‖ * K₂ * (εt : ℝ) +
            2 * (εx : ℝ) * kineticEnergy (galerkinVelocity d N u₀ t : VelocityL2 d) :=
        spatial_pairing_sub_norm_le (galerkinVelocity d N u₀ t : VelocityL2 d)
          (timeDerivative φ t) (timeDerivative ψ t) hcφ hcψ
          (spatialDerivative (φ t)) (spatialDerivative (ψ t))
          (spatialDerivative_continuous _ (hφ.1.contDiff_space t))
          (spatialDerivative_continuous _ (hψ.1.contDiff_space t))
          εt εx (htime t ht) (hspace t ht)
      _ ≤ ‖u₀‖ * K₂ * (εt : ℝ) +
          2 * (εx : ℝ) * kineticEnergy (u₀ : VelocityL2 d) :=
        add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (galerkinVelocity_norm_le d N u₀ t)
              hK₂) εt.property)
          (mul_le_mul_of_nonneg_left (galerkinVelocity_energy_le d N u₀ t)
            (mul_nonneg (by norm_num) εx.property))
      _ = _ := by ring
  have htailFG (t : ℝ) (ht : B ≤ t) : F t - G t = 0 := by
    obtain ⟨htimeEq, hspaceEq⟩ := htail t ht
    dsimp only [F, G]
    rw [htimeEq, hspaceEq, sub_self]
  have htimeInt : ‖∫ t in Ici (0 : ℝ), F t - G t‖ ≤
      B * (K₂ * ‖u₀‖ * (εt : ℝ) +
        2 * (εx : ℝ) * kineticEnergy (u₀ : VelocityL2 d)) := by
    rw [integral_Ici_eq_Icc_of_upper_cutoff (fun t => F t - G t) hB htailFG]
    have h := norm_integral_le_of_norm_le_const
      (μ := volume.restrict (Icc (0 : ℝ) B))
      (f := fun t => F t - G t) (C := K₂ * ‖u₀‖ * (εt : ℝ) +
        2 * (εx : ℝ) * kineticEnergy (u₀ : VelocityL2 d))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hbound t ht)
    have hvolume : (volume.restrict (Icc (0 : ℝ) B)).real univ = B := by
      simp [measureReal_def, hB]
    rw [hvolume] at h
    calc
      ‖∫ t in Icc (0 : ℝ) B, F t - G t‖ ≤
          (K₂ * ‖u₀‖ * (εt : ℝ) +
            2 * (εx : ℝ) * kineticEnergy (u₀ : VelocityL2 d)) * B := h
      _ = B * (K₂ * ‖u₀‖ * (εt : ℝ) +
          2 * (εx : ℝ) * kineticEnergy (u₀ : VelocityL2 d)) := mul_comm _ _
  have hzeroInt :
      ‖(∫ x : Torus d, inner ℝ ((galerkinProjection d N u₀ : VelocityL2 d) x)
          (φ 0 x) ∂torusVolume d) -
        (∫ x : Torus d, inner ℝ ((galerkinProjection d N u₀ : VelocityL2 d) x)
          (ψ 0 x) ∂torusVolume d)‖ ≤ K₂ * ‖u₀‖ * (ε₀ : ℝ) := by
    rw [← integral_sub (euler_initial_integrable _ φ hφ)
      (euler_initial_integrable _ ψ hψ)]
    simp only [← inner_sub_right]
    have hcφ : Continuous (φ 0) :=
      continuous_of_contDiff_torusLift (φ 0) (hφ.1.contDiff_space 0)
    have hcψ : Continuous (ψ 0) :=
      continuous_of_contDiff_torusLift (ψ 0) (hψ.1.contDiff_space 0)
    calc
      _ ≤ ‖(galerkinProjection d N u₀ : VelocityL2 d)‖ * K₂ * (ε₀ : ℝ) :=
        linear_pairing_norm_le (galerkinProjection d N u₀ : VelocityL2 d)
          (φ 0 - ψ 0) (hcφ.sub hcψ) ε₀.property hzero
      _ ≤ ‖u₀‖ * K₂ * (ε₀ : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_galerkinProjection_le N u₀)
            hK₂) ε₀.property
      _ = _ := by ring
  have hres :
      weakEulerResidual (galerkinProjection d N u₀) (galerkinVelocity d N u₀) φ -
        weakEulerResidual (galerkinProjection d N u₀) (galerkinVelocity d N u₀) ψ =
      (∫ t in Ici (0 : ℝ), F t - G t) +
        ((∫ x : Torus d, inner ℝ ((galerkinProjection d N u₀ : VelocityL2 d) x)
          (φ 0 x) ∂torusVolume d) -
        (∫ x : Torus d, inner ℝ ((galerkinProjection d N u₀ : VelocityL2 d) x)
          (ψ 0 x) ∂torusVolume d)) := by
    rw [integral_sub hF hG]
    dsimp only [weakEulerResidual, F, G]
    ring
  rw [hres]
  calc
    _ ≤ ‖∫ t in Ici (0 : ℝ), F t - G t‖ +
        ‖(∫ x : Torus d, inner ℝ ((galerkinProjection d N u₀ : VelocityL2 d) x)
          (φ 0 x) ∂torusVolume d) -
        (∫ x : Torus d, inner ℝ ((galerkinProjection d N u₀ : VelocityL2 d) x)
          (ψ 0 x) ∂torusVolume d)‖ := norm_add_le _ _
    _ ≤ B * (K₂ * ‖u₀‖ * (εt : ℝ) +
        2 * (εx : ℝ) * kineticEnergy (u₀ : VelocityL2 d)) +
        K₂ * ‖u₀‖ * (ε₀ : ℝ) := add_le_add htimeInt hzeroInt
    _ = _ := by ring

/-- Every original source test has vanishing residual along the full
Galerkin sequence. The exact finite initial term is still `P_N u₀`; no
dimension, support-at-zero, negative-time divergence, or approximation
hypothesis is added to the source datum or test.
-/
theorem galerkin_weakEulerResidual_tendsto_zero {d : ℕ}
    (u₀ : SolenoidalL2 d) (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsDivergenceFreeTest φ) :
    Tendsto (fun N => weakEulerResidual (galerkinProjection d N u₀)
      (galerkinVelocity d N u₀) φ) atTop (𝓝 0) := by
  obtain ⟨Tt, hTt, hzeroTime⟩ := hφ.1.2.timeDerivative
  obtain ⟨Tx, hTx, hzeroSpace⟩ := hφ.1.2.spatialDerivative
  let B : ℝ := max Tt Tx
  have hB : 0 ≤ B := hTt.le.trans (le_max_left Tt Tx)
  have htail (r : ℕ) (t : ℝ) (ht : B ≤ t) :
      timeDerivative φ t = timeDerivative (regularizedTest r φ) t ∧
      spatialDerivative (φ t) = spatialDerivative (regularizedTest r φ t) := by
    have htt : Tt ≤ t := (le_max_left Tt Tx).trans ht
    have htx : Tx ≤ t := (le_max_right Tt Tx).trans ht
    constructor
    · funext x
      rw [timeDerivative_regularizedTest r hφ.1.1]
      simp only [regularizedTest, hzeroTime t htt, smul_zero, integral_zero]
    · funext x
      rw [spatialDerivative_regularizedTest r hφ.1.1]
      simp only [regularizedTest, hzeroSpace t htx, smul_zero, integral_zero]
  let K₂ := ‖ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ‖
  let C : ℝ := K₂ * ‖u₀‖ * (1 + B) +
    2 * B * kineticEnergy (u₀ : VelocityL2 d)
  have hE : 0 ≤ kineticEnergy (u₀ : VelocityL2 d) := kineticEnergy_nonneg _
  have hC : 0 ≤ C := by dsimp [C, K₂]; positivity
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ : ℝ := ε / (C + 1)
  have hCpos : 0 < C + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hCpos
  let e : ℝ≥0 := ⟨δ, hδ.le⟩
  have hnearZero := (Metric.tendstoUniformlyOn_iff.mp
    (regularizedTest_tendstoUniformlyOn φ hφ.1.1.continuous
      (Icc (0 : ℝ) B) isCompact_Icc)) δ hδ
  have hnearTime := (Metric.tendstoUniformlyOn_iff.mp
    (timeDerivative_regularizedTest_tendstoUniformlyOn φ hφ.1.1
      (Icc (0 : ℝ) B) isCompact_Icc)) δ hδ
  have hnearSpace := (Metric.tendstoUniformlyOn_iff.mp
    (spatialDerivative_regularizedTest_tendstoUniformlyOn φ hφ.1.1
      (Icc (0 : ℝ) B) isCompact_Icc)) δ hδ
  obtain ⟨r, hrZero, hrTime, hrSpace⟩ :=
    (hnearZero.and (hnearTime.and hnearSpace)).exists
  have hz : ∀ x, ‖φ 0 x - regularizedTest r φ 0 x‖ ≤ (e : ℝ) := by
    intro x
    change ‖φ 0 x - regularizedTest r φ 0 x‖ ≤ δ
    apply le_of_lt
    simpa only [dist_eq_norm, norm_sub_rev] using
      hrZero (0, x) ⟨⟨le_rfl, hB⟩, mem_univ x⟩
  have ht : ∀ t ∈ Icc (0 : ℝ) B, ∀ x,
      ‖timeDerivative φ t x - timeDerivative (regularizedTest r φ) t x‖ ≤
        (e : ℝ) := by
    intro t ht x
    change ‖timeDerivative φ t x - timeDerivative (regularizedTest r φ) t x‖ ≤ δ
    apply le_of_lt
    simpa only [dist_eq_norm, norm_sub_rev] using
      hrTime (t, x) ⟨ht, mem_univ x⟩
  have hx : ∀ t ∈ Icc (0 : ℝ) B, ∀ x,
      ‖spatialDerivative (φ t) x - spatialDerivative (regularizedTest r φ t) x‖ ≤
        (e : ℝ) := by
    intro t ht x
    change ‖spatialDerivative (φ t) x - spatialDerivative (regularizedTest r φ t) x‖ ≤ δ
    apply le_of_lt
    simpa only [dist_eq_norm, norm_sub_rev] using
      hrSpace (t, x) ⟨ht, mem_univ x⟩
  obtain ⟨M, hM⟩ := exists_galerkin_cutoff_regularized_weakEquation d r
  refine ⟨M, fun N hMN => ?_⟩
  have herr := galerkin_weakEulerResidual_sub_norm_le u₀ φ (regularizedTest r φ)
    hφ.1 (regularizedTest_isSmoothVectorTest r hφ.1) B hB e e e hz ht hx (htail r) N
  rw [hM N hMN u₀ φ hφ, sub_zero] at herr
  simp only [dist_eq_norm, sub_zero]
  apply lt_of_le_of_lt herr
  change K₂ * ‖u₀‖ * (δ + B * δ) +
    2 * B * kineticEnergy (u₀ : VelocityL2 d) * δ < ε
  calc
    _ = C * δ := by dsimp [C]; ring
    _ < (C + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one C) hδ
    _ = ε := by dsimp [δ]; field_simp [ne_of_gt hCpos]

end AdmissibleEuler

module

public import AdmissibleEuler.GalerkinTestFunctions
public import AdmissibleEuler.LocalWeakStability
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passage to the linear terms on the same Galerkin sequence

The initial spatial pairing converges by strong convergence of the actual
projected datum. The time-derivative pairing converges by dominated
convergence on the finite interval supplied by the original test cutoff.
Its scalar integrand is the Hilbert pairing with the actual continuous
`L²` path of the test derivative.

Pointwise weak convergence in the actual solenoidal space is transported
through the existing weak inclusion into ambient `L²`. The uniform norm
bound of the same Galerkin trajectories supplies domination. No pointwise
space-time representative of the limiting velocity is chosen, and neither
an additional sequence nor a time-integral convergence hypothesis is used.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

private theorem inner_tendsto_of_weak
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → H} {v : H}
    (h : Tendsto (fun n => toWeakSpace ℝ H (u n)) atTop
      (𝓝 (toWeakSpace ℝ H v))) (g : H) :
    Tendsto (fun n => inner ℝ (u n) g) atTop (𝓝 (inner ℝ v g)) := by
  have heval : Continuous (fun z : WeakSpace ℝ H =>
      inner ℝ g ((toWeakSpace ℝ H).symm z)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ g)
  have hp := (heval.tendsto (toWeakSpace ℝ H v)).comp h
  change Tendsto (fun n => inner ℝ g (u n)) atTop (𝓝 (inner ℝ g v)) at hp
  simpa only [real_inner_comm g] using hp

/-- Strong convergence of `P_(η n) u₀` removes the projection in exactly
the original initial test term. The supplied increasing index map is
retained, and the test may be nonzero at time zero. -/
theorem galerkin_initial_pairing_tendsto {d : ℕ}
    (u₀ : SolenoidalL2 d) (η : ℕ → ℕ) (hη : StrictMono η)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    Tendsto
      (fun n => ∫ x : Torus d,
        inner ℝ ((galerkinProjection d (η n) u₀ : VelocityL2 d) x) (φ 0 x)
          ∂torusVolume d)
      atTop (𝓝 (∫ x : Torus d,
        inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d)) := by
  let b : VelocityL2 d := smoothTestL2 φ hφ.1 0
  have heq (w : SolenoidalL2 d) :
      (∫ x : Torus d, inner ℝ ((w : VelocityL2 d) x) (φ 0 x) ∂torusVolume d) =
        inner ℝ (w : VelocityL2 d) b := by
    exact (inner_continuousFieldL2_eq_integral (w : VelocityL2 d)
      (timeVectorField φ hφ.1.continuous 0)
      (timeVectorField φ hφ.1.continuous 0).continuous).symm
  have hpair : Continuous (fun w : SolenoidalL2 d => inner ℝ (w : VelocityL2 d) b) :=
    (solenoidalSubspace d).subtypeL.continuous.inner continuous_const
  simp_rw [heq]
  exact (hpair.tendsto u₀).comp ((galerkinProjection_tendsto u₀).comp hη.tendsto_atTop)

/-- The unweighted time-derivative integral converges for every original
smooth source test along the supplied Galerkin indices. Only the already
constructed nonnegative-time weak convergence is needed from the limit;
the approximating trajectories provide all norm and measurability bounds.
-/
theorem galerkin_timeDerivative_pairing_tendsto {d : ℕ}
    (u₀ : SolenoidalL2 d) (v : ℝ → SolenoidalL2 d) (η : ℕ → ℕ)
    (hweak : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n => toWeakSpace ℝ (SolenoidalL2 d)
        (galerkinVelocity d (η n) u₀ t)) atTop
          (𝓝 (toWeakSpace ℝ (SolenoidalL2 d) (v t))))
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    Tendsto
      (fun n => ∫ t in Ici (0 : ℝ), ∫ x : Torus d,
        inner ℝ ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x)
          (timeDerivative φ t x) ∂torusVolume d)
      atTop (𝓝 (∫ t in Ici (0 : ℝ), ∫ x : Torus d,
        inner ℝ ((v t : VelocityL2 d) x) (timeDerivative φ t x) ∂torusVolume d)) := by
  let b : ℝ → VelocityL2 d := smoothTestDerivativeL2 φ hφ.1
  have hb : Continuous b := smoothTestDerivativeL2_continuous φ hφ.1
  have heq (w : VelocityL2 d) (t : ℝ) :
      inner ℝ w (b t) =
        ∫ x : Torus d, inner ℝ (w x) (timeDerivative φ t x) ∂torusVolume d := by
    exact inner_continuousFieldL2_eq_integral w
      (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous φ hφ.1) t)
      (timeVectorField (timeDerivative φ)
        (timeDerivative_joint_continuous φ hφ.1) t).continuous
  let F : ℕ → ℝ → ℝ := fun n t =>
    inner ℝ (galerkinVelocity d (η n) u₀ t : VelocityL2 d) (b t)
  let f : ℝ → ℝ := fun t => inner ℝ (v t : VelocityL2 d) (b t)
  have hF (n : ℕ) : Continuous (F n) :=
    ((solenoidalSubspace d).subtypeL.continuous.comp
      (galerkinVelocity_continuous d (η n) u₀)).inner hb
  obtain ⟨T, hT, hzero⟩ := hφ.2.timeDerivative
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
      hb.continuousOn
  have hbound (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ‖F n t‖ ≤ ‖u₀‖ * max C 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    calc
      ‖F n t‖ ≤ ‖(galerkinVelocity d (η n) u₀ t : VelocityL2 d)‖ * ‖b t‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖u₀‖ * max C 0 :=
        mul_le_mul (galerkinVelocity_norm_le d (η n) u₀ t)
          ((hC t ht).trans (le_max_left C 0)) (norm_nonneg _) (norm_nonneg u₀)
  have hpoint : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      Tendsto (fun n => F n t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hw : Tendsto (fun n => toWeakSpace ℝ (VelocityL2 d)
        (galerkinVelocity d (η n) u₀ t : VelocityL2 d)) atTop
        (𝓝 (toWeakSpace ℝ (VelocityL2 d) (v t : VelocityL2 d))) :=
      (((solenoidalWeakInclusion d).continuous.tendsto
        (toWeakSpace ℝ (SolenoidalL2 d) (v t))).comp (hweak t ht.1) :)
    exact inner_tendsto_of_weak hw (b t)
  have hfinite : Tendsto (fun n => ∫ t in Icc (0 : ℝ) T, F n t) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) T, f t)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖u₀‖ * max C 0)
      (fun n => (hF n).aestronglyMeasurable) (integrable_const _) hbound hpoint
  have htail (w : ℝ → VelocityL2 d) (t : ℝ) (ht : T ≤ t) :
      inner ℝ (w t) (b t) = 0 := by
    rw [heq]
    simp only [hzero t ht, inner_zero_right, integral_zero]
  have hcutN (n : ℕ) :
      (∫ t in Ici (0 : ℝ), F n t) = ∫ t in Icc (0 : ℝ) T, F n t :=
    integral_Ici_eq_Icc_of_upper_cutoff (F n) hT.le
      (htail (fun t => (galerkinVelocity d (η n) u₀ t : VelocityL2 d)))
  have hcutv : (∫ t in Ici (0 : ℝ), f t) = ∫ t in Icc (0 : ℝ) T, f t :=
    integral_Ici_eq_Icc_of_upper_cutoff f hT.le
      (htail (fun t => (v t : VelocityL2 d)))
  have hlimit : Tendsto (fun n => ∫ t in Ici (0 : ℝ), F n t) atTop
      (𝓝 (∫ t in Ici (0 : ℝ), f t)) := by
    simp_rw [hcutN, hcutv]
    exact hfinite
  simpa only [F, f, heq] using hlimit

end AdmissibleEuler

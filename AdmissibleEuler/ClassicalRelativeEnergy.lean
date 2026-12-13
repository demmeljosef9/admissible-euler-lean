module

public import AdmissibleEuler.ClassicalEuler
public import AdmissibleEuler.TorusC1Advection
public import AdmissibleEuler.FixedTestPairings
import Mathlib.Tactic.Ring

/-!
# Actual relative-energy integrand for a C¹ classical Euler field

At every interior time, the classical equation and the genuine pressure
and transport cancellations identify the moving-test integrand with the
quadratic form in the difference of the rough and classical velocities.
All spatial integrals are integrable before algebraic splitting. The
operator bound controls this form by twice the actual relative energy.

This is the spatial part of weak-strong uniqueness. The moving-test time
identity is a separate obligation, not a hypothesis concealed in this file.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set

variable {d : ℕ} {T : ℝ}
variable {U : ℝ → Torus d → SpatialVector d} {p : ℝ → Torus d → ℝ}

/-- The interior classical equation identifies the actual time derivative
with the continuous pressure and transport fields. -/
theorem IsClassicalEulerSolutionOn.timeDerivative_eq
    (hU : IsClassicalEulerSolutionOn T U p) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (x : Torus d) :
    timeDerivative U t x =
      -(spatialDerivative (U t) x (U t x) + scalarTestGradient (p t) x) := by
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [add_assoc] using hU.equation t ht x

theorem IsClassicalEulerSolutionOn.timeDerivative_slice_continuous
    (hU : IsClassicalEulerSolutionOn T U p) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    Continuous (timeDerivative U t) := by
  have hspace := hU.regularity.contDiff_space ⟨ht.1.le, ht.2.le⟩
  have hc := continuous_of_contDiff_torusLift_c1 (U t) hspace
  have heq : timeDerivative U t = fun x =>
      -(spatialAdvection (U t) (U t) x + scalarTestGradient (p t) x) := by
    funext x
    exact hU.timeDerivative_eq ht x
  rw [heq]
  exact ((spatialAdvection_continuous_c1 (U t) (U t) hc hspace).add
    (scalarTestGradient_continuous_c1 (p t) (hU.pressure_regularity t ht))).neg

/-- The actual moving-test integrand is spatially integrable against
every rough L² velocity at an interior time. -/
theorem IsClassicalEulerSolutionOn.pairing_integrand_integrable
    (hU : IsClassicalEulerSolutionOn T U p) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (v : VelocityL2 d) :
    Integrable (fun x : Torus d => inner ℝ (v x) (timeDerivative U t x) +
      inner ℝ (v x) (spatialDerivative (U t) x (v x))) (torusVolume d) :=
  (velocity_inner_continuous_integrable v _ (hU.timeDerivative_slice_continuous ht)).add
    (velocity_inner_operator_integrable v _
      (spatialDerivative_continuous_c1 (U t)
        (hU.regularity.contDiff_space ⟨ht.1.le, ht.2.le⟩)))

/-- The moving-test integrand equals the genuine quadratic relative-energy
integrand. The rough velocity needs only membership in the original H. -/
theorem IsClassicalEulerSolutionOn.pairing_integrand_eq_relative
    (hU : IsClassicalEulerSolutionOn T U p) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (v : SolenoidalL2 d) :
    (∫ x : Torus d, inner ℝ ((v : VelocityL2 d) x) (timeDerivative U t x) +
      inner ℝ ((v : VelocityL2 d) x)
        (spatialDerivative (U t) x ((v : VelocityL2 d) x)) ∂torusVolume d) =
      ∫ x : Torus d, inner ℝ ((v : VelocityL2 d) x - U t x)
        (spatialDerivative (U t) x ((v : VelocityL2 d) x - U t x)) ∂torusVolume d := by
  have hs := hU.regularity.contDiff_space ⟨ht.1.le, ht.2.le⟩
  have hc := continuous_of_contDiff_torusLift_c1 (U t) hs
  have hA := spatialDerivative_continuous_c1 (U t) hs
  let a := fun x : Torus d => inner ℝ ((v : VelocityL2 d) x)
    (spatialDerivative (U t) x ((v : VelocityL2 d) x))
  let b := fun x : Torus d => inner ℝ ((v : VelocityL2 d) x)
    (spatialDerivative (U t) x (U t x))
  let c := fun x : Torus d => inner ℝ (U t x)
    (spatialDerivative (U t) x ((v : VelocityL2 d) x))
  let e := fun x : Torus d => inner ℝ (U t x) (spatialDerivative (U t) x (U t x))
  let r := fun x : Torus d => inner ℝ ((v : VelocityL2 d) x) (scalarTestGradient (p t) x)
  have ha : Integrable a (torusVolume d) := velocity_inner_operator_integrable _ _ hA
  have hb : Integrable b (torusVolume d) :=
    velocity_inner_continuous_integrable _ _ (hA.clm_apply hc)
  have hcint : Integrable c (torusVolume d) :=
    spatialAdvection_mixed_energy_integrable_c1 (v : VelocityL2 d) (U t) hs
  have he : Integrable e (torusVolume d) := spatialAdvection_energy_integrable_c1 (U t) hs
  have hr : Integrable r (torusVolume d) :=
    velocity_inner_continuous_integrable _ _
      (scalarTestGradient_continuous_c1 (p t) (hU.pressure_regularity t ht))
  have hczero : (∫ x, c x ∂torusVolume d) = 0 :=
    integral_spatialAdvection_mixed_energy_eq_zero_c1 v (U t) hs
  have hezero : (∫ x, e x ∂torusVolume d) = 0 :=
    integral_spatialAdvection_energy_eq_zero_c1 (U t) hs
      (hU.divergence_eq_zero t ⟨ht.1.le, ht.2.le⟩)
  have hrzero : (∫ x, r x ∂torusVolume d) = 0 :=
    integral_inner_scalarTestGradient_eq_zero_c1 v (p t) (hU.pressure_regularity t ht)
  have hq : (fun x : Torus d => inner ℝ ((v : VelocityL2 d) x - U t x)
        (spatialDerivative (U t) x ((v : VelocityL2 d) x - U t x))) =
      fun x => (a x - b x) - c x + e x := by
    funext x
    simp only [map_sub, inner_sub_left, inner_sub_right, a, b, c, e]
    ring
  calc
    _ = ∫ x, (a x - b x) - r x ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hU.timeDerivative_eq ht x, inner_neg_right, inner_add_right]
      dsimp only [a, b, r]
      ring
    _ = ((∫ x, a x ∂torusVolume d) - (∫ x, b x ∂torusVolume d)) -
        (∫ x, r x ∂torusVolume d) := by
      rw [integral_sub (ha.sub hb) hr, integral_sub ha hb]
    _ = (((∫ x, a x ∂torusVolume d) - (∫ x, b x ∂torusVolume d)) -
        (∫ x, c x ∂torusVolume d)) + (∫ x, e x ∂torusVolume d) := by
      rw [hrzero, hczero, hezero]
      ring
    _ = _ := by
      rw [hq, integral_add ((ha.sub hb).sub hcint) he,
        integral_sub (ha.sub hb) hcint, integral_sub ha hb]

/-- The relative quadratic integrand obeys the actual Euclidean operator
bound, with no coordinate-supremum-norm substitution. -/
theorem IsClassicalEulerSolutionOn.pairing_integrand_norm_le
    (hU : IsClassicalEulerSolutionOn T U p) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (v : SolenoidalL2 d) {C : ℝ}
    (hC : ∀ x : Torus d, ‖spatialDerivative (U t) x‖ ≤ C) :
    ‖∫ x : Torus d, inner ℝ ((v : VelocityL2 d) x) (timeDerivative U t x) +
      inner ℝ ((v : VelocityL2 d) x)
        (spatialDerivative (U t) x ((v : VelocityL2 d) x)) ∂torusVolume d‖ ≤
      2 * C * kineticEnergy ((v : VelocityL2 d) -
        (hU.velocity ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ : VelocityL2 d)) := by
  let w : VelocityL2 d := (v : VelocityL2 d) -
    (hU.velocity ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ : VelocityL2 d)
  have hrep : (w : Torus d → SpatialVector d) =ᵐ[torusVolume d]
      (fun x => (v : VelocityL2 d) x - U t x) := by
    filter_upwards [Lp.coeFn_sub (v : VelocityL2 d)
      (hU.velocity ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ : VelocityL2 d),
      hU.velocity_coeFn_ae ⟨t, ⟨ht.1.le, ht.2.le⟩⟩] with x hsub hfield
    simpa only [hfield] using hsub
  have heq : (∫ x : Torus d, inner ℝ ((v : VelocityL2 d) x - U t x)
      (spatialDerivative (U t) x ((v : VelocityL2 d) x - U t x)) ∂torusVolume d) =
      ∫ x : Torus d, inner ℝ (w x) (spatialDerivative (U t) x (w x)) ∂torusVolume d := by
    apply integral_congr_ae
    filter_upwards [hrep] with x hx
    rw [hx]
  rw [hU.pairing_integrand_eq_relative ht v, heq]
  exact quadratic_pairing_norm_le_two_mul_energy w _
    (spatialDerivative_continuous_c1 (U t)
      (hU.regularity.contDiff_space ⟨ht.1.le, ht.2.le⟩)) hC

end AdmissibleEuler

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.NormNum

/-!
# The torus, Euclidean-valued L², and kinetic energy

These are the spatial space and energy from the introduction preceding
Definition 1. The spatial domain is the actual product `(ℝ / ℤ)^d`, equipped
with product volume of total mass one. Values lie in Euclidean space, so the
energy uses the sum of coordinate squares rather than the function-space
supremum norm.

The velocity type consists of L² equivalence classes. Solenoidality, time
continuity and the weak Euler equation are separate definitions and are not
asserted here. The definitions and energy identities work in every dimension;
the paper's existence theorem will additionally assume `1 < d`.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory
open scoped BigOperators ENNReal MeasureTheory

/-- Euclidean spatial vectors, with their actual Euclidean norm. -/
abbrev SpatialVector (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The unit-period flat torus `(ℝ / ℤ)^d`. -/
abbrev Torus (d : ℕ) := Fin d → AddCircle (1 : ℝ)

/-- Product volume on the unit-period torus. -/
def torusVolume (d : ℕ) : Measure (Torus d) :=
  Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ))))

/-- Product volume has the unit normalization used in the paper. -/
@[simp]
theorem torusVolume_univ (d : ℕ) : torusVolume d Set.univ = 1 := by
  simp [torusVolume, Measure.pi_univ, AddCircle.measure_univ]

instance torusVolume_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (torusVolume d) :=
  ⟨torusVolume_univ d⟩

/-- Square-integrable Euclidean vector fields on the torus, modulo a.e. equality. -/
abbrev VelocityL2 (d : ℕ) := Lp (SpatialVector d) 2 (torusVolume d)

/-- The kinetic energy, expressed using the actual Hilbert-space norm. -/
def kineticEnergy {d : ℕ} (u : VelocityL2 d) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2

/-- The pointwise squared Euclidean norm is genuinely integrable. -/
theorem velocity_integrable_norm_sq {d : ℕ} (u : VelocityL2 d) :
    Integrable (fun x : Torus d => ‖u x‖ ^ 2) (torusVolume d) := by
  simpa only [real_inner_self_eq_norm_sq] using
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u u)

/-- The Hilbert-norm definition equals the paper's kinetic-energy integral. -/
theorem kineticEnergy_eq_integral {d : ℕ} (u : VelocityL2 d) :
    kineticEnergy u =
      (1 / 2 : ℝ) * ∫ x : Torus d, ‖u x‖ ^ 2 ∂torusVolume d := by
  have hnorm : ‖u‖ ^ 2 = ∫ x : Torus d, ‖u x‖ ^ 2 ∂torusVolume d := by
    simpa only [real_inner_self_eq_norm_sq] using
      (MeasureTheory.L2.inner_def (𝕜 := ℝ) u u)
  exact congrArg (fun s : ℝ => (1 / 2 : ℝ) * s) hnorm

/-- In coordinates, kinetic energy is half the integral of the sum of squares. -/
theorem kineticEnergy_eq_integral_sum_sq {d : ℕ} (u : VelocityL2 d) :
    kineticEnergy u =
      (1 / 2 : ℝ) * ∫ x : Torus d, ∑ i : Fin d, (u x i) ^ 2 ∂torusVolume d := by
  rw [kineticEnergy_eq_integral]
  simp only [EuclideanSpace.real_norm_sq_eq]

theorem kineticEnergy_nonneg {d : ℕ} (u : VelocityL2 d) :
    0 ≤ kineticEnergy u := by
  exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖u‖)

/-- Zero energy means zero as an L² class, not pointwise for an arbitrary representative. -/
theorem kineticEnergy_eq_zero_iff {d : ℕ} (u : VelocityL2 d) :
    kineticEnergy u = 0 ↔ u = 0 := by
  simp [kineticEnergy, mul_eq_zero]

end AdmissibleEuler

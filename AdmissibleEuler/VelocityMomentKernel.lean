module

public import AdmissibleEuler.WeakQuadratic
public import AdmissibleEuler.WeightedMomentTightness
public import AdmissibleEuler.Solenoidal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Kernel.Defs
import Mathlib.Tactic.NormNum

/-!
# The genuine directional velocity-density kernel

For the weakly continuous velocity path in source Lemma 1, each spatial
direction defines the positive measure `(a · v(t))² dx`. Its mass on a
measurable set is the squared norm of an actual bounded linear map on L²:
take the directional component and multiply by the set indicator.

Weak lower semicontinuity of that squared norm proves measurability of
the measure-valued path. Thus no jointly measurable choice of pointwise
L² representatives is assumed. The actual kinetic-energy ceiling gives
the uniform kernel-mass bound `2 E ‖a‖²`.

Comparison with the common moment limit and positivity of the limiting
matrix defect are separate obligations. This module constructs only the
velocity-density side of that comparison.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Topology

/-- Restriction to a measurable set followed by the actual directional
component, as a bounded linear map between the genuine L² spaces. -/
def indicatorDirectionalL2 {d : ℕ} (s : Set (Torus d))
    (hs : MeasurableSet s) (a : SpatialVector d) :
    VelocityL2 d →L[ℝ] Lp ℝ 2 (torusVolume d) := by
  classical
  -- Keep the indicator-bound proof abstract before specializing its codomain.
  have hbounded {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
      (μ : Measure X) (r : Set X) (hr : MeasurableSet r) (c : F) :
      MemLp (r.indicator (fun _ : X => c)) (∞ : ℝ≥0∞) μ := by
    have hc : MemLp (fun _ : X => c) (∞ : ℝ≥0∞) μ :=
      memLp_top_const (μ := μ) c
    exact MemLp.indicator (p := ∞) (μ := μ) (f := fun _ : X => c) hr hc
  exact WeakQuadratic.scalarAction (X := Torus d) (H := SpatialVector d)
    (μ := torusVolume d)
    (s.indicator (fun _ : Torus d => (innerSL ℝ a : SpatialVector d →L[ℝ] ℝ)))
    (hbounded (torusVolume d) s hs (innerSL ℝ a : SpatialVector d →L[ℝ] ℝ))

/-- The positive spatial measure defined by the square of one actual
directional L² component. -/
def velocityDirectionalMeasure {d : ℕ} (u : VelocityL2 d)
    (a : SpatialVector d) : Measure (Torus d) :=
  (torusVolume d).withDensity
    (fun x => ENNReal.ofReal ((inner ℝ a (u x)) ^ 2))

private theorem directional_square_integrable {d : ℕ}
    (u : VelocityL2 d) (a : SpatialVector d) :
    Integrable (fun x : Torus d => (inner ℝ a (u x)) ^ 2) (torusVolume d) := by
  have hm := MemLp.const_inner (𝕜 := ℝ) a (Lp.memLp u)
  simpa only [Pi.mul_def, pow_two] using hm.integrable_mul hm

/-- The indicator-direction map has exactly the required measurable-set
energy, not merely an upper bound. -/
theorem indicatorDirectionalL2_norm_sq {d : ℕ} (s : Set (Torus d))
    (hs : MeasurableSet s) (a : SpatialVector d) (u : VelocityL2 d) :
    ‖indicatorDirectionalL2 s hs a u‖ ^ 2 =
      ∫ x in s, (inner ℝ a (u x)) ^ 2 ∂torusVolume d := by
  classical
  rw [indicatorDirectionalL2, WeakQuadratic.scalarAction_norm_sq]
  calc
    (∫ x, ((s.indicator (fun _ : Torus d =>
          (innerSL ℝ a : SpatialVector d →L[ℝ] ℝ))) x (u x)) ^ 2 ∂torusVolume d) =
        ∫ x, s.indicator (fun y => (inner ℝ a (u y)) ^ 2) x ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ s <;> simp [hx, innerSL_apply_apply]
    _ = ∫ x in s, (inner ℝ a (u x)) ^ 2 ∂torusVolume d := integral_indicator hs

/-- Every measurable-set mass is the genuine directional square integral.
Integrability is established before converting the Bochner integral. -/
theorem velocityDirectionalMeasure_apply {d : ℕ} (u : VelocityL2 d)
    (a : SpatialVector d) {s : Set (Torus d)} (hs : MeasurableSet s) :
    velocityDirectionalMeasure u a s =
      ENNReal.ofReal (∫ x in s, (inner ℝ a (u x)) ^ 2 ∂torusVolume d) := by
  rw [velocityDirectionalMeasure, withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal
    (directional_square_integrable u a).integrableOn
    (Eventually.of_forall fun x => sq_nonneg (inner ℝ a (u x)))).symm

/-- Each set-mass functional factors through the squared norm of the
constructed bounded linear L² operator. -/
theorem velocityDirectionalMeasure_apply_eq_norm_sq {d : ℕ}
    (u : VelocityL2 d) (a : SpatialVector d)
    {s : Set (Torus d)} (hs : MeasurableSet s) :
    velocityDirectionalMeasure u a s =
      ENNReal.ofReal (‖indicatorDirectionalL2 s hs a u‖ ^ 2) := by
  rw [velocityDirectionalMeasure_apply u a hs, indicatorDirectionalL2_norm_sq]

/-- The same weakly continuous solenoidal path defines a measurable path
of genuine spatial measures. No joint pointwise representative is needed. -/
theorem velocityDirectionalMeasure_measurable {d : ℕ}
    (v : ℝ → SolenoidalL2 d)
    (hv : Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)))
    (a : SpatialVector d) :
    Measurable (fun t => velocityDirectionalMeasure (v t : VelocityL2 d) a) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hvc : Continuous (fun t =>
      toWeakSpace ℝ (VelocityL2 d) (v t : VelocityL2 d)) :=
    (solenoidalWeakInclusion d).continuous.comp hv
  have hlsc : LowerSemicontinuous (fun t =>
      ‖indicatorDirectionalL2 s hs a (v t : VelocityL2 d)‖ ^ 2) :=
    (WeakQuadratic.norm_sq_map_lowerSemicontinuous_weak
      (H := VelocityL2 d) (G := Lp ℝ 2 (torusVolume d))
      (indicatorDirectionalL2 s hs a)).comp hvc
  have heq : (fun t => velocityDirectionalMeasure (v t : VelocityL2 d) a s) =
      fun t => ENNReal.ofReal
        (‖indicatorDirectionalL2 s hs a (v t : VelocityL2 d)‖ ^ 2) := by
    funext t
    exact velocityDirectionalMeasure_apply_eq_norm_sq (v t : VelocityL2 d) a hs
  rw [heq]
  exact hlsc.measurable.ennreal_ofReal

/-- The directional velocity-density kernel for the actual weakly
continuous path, with its measurable structure proved from L² operators. -/
def velocityDirectionalKernel {d : ℕ} (v : ℝ → SolenoidalL2 d)
    (hv : Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)))
    (a : SpatialVector d) : Kernel ℝ (Torus d) where
  toFun t := velocityDirectionalMeasure (v t : VelocityL2 d) a
  measurable' := velocityDirectionalMeasure_measurable v hv a

/-- The actual energy ceiling gives a uniform mass bound with the exact
directional constant, including zero energy and the zero direction. -/
theorem velocityDirectionalKernel_mass_le {d : ℕ} (v : ℝ → SolenoidalL2 d)
    (hv : Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)))
    (a : SpatialVector d) (E : ℝ≥0)
    (hE : ∀ t, kineticEnergy (v t : VelocityL2 d) ≤ (E : ℝ)) (t : ℝ) :
    velocityDirectionalKernel v hv a t Set.univ ≤
      ENNReal.ofReal (2 * (E : ℝ) * ‖a‖ ^ 2) := by
  change velocityDirectionalMeasure (v t : VelocityL2 d) a Set.univ ≤ _
  rw [velocityDirectionalMeasure_apply _ _ MeasurableSet.univ, Measure.restrict_univ]
  apply ENNReal.ofReal_le_ofReal
  exact (velocity_directional_square_integral_le (v t : VelocityL2 d) a).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hE t) (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg ‖a‖))

/-- Uniform finiteness follows from the energy ceiling. Consumers can
install this proposition as a local instance for the same constructed kernel. -/
theorem velocityDirectionalKernel_isFinite {d : ℕ} (v : ℝ → SolenoidalL2 d)
    (hv : Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)))
    (a : SpatialVector d) (E : ℝ≥0)
    (hE : ∀ t, kineticEnergy (v t : VelocityL2 d) ≤ (E : ℝ)) :
    IsFiniteKernel (velocityDirectionalKernel v hv a) :=
  ⟨⟨ENNReal.ofReal (2 * (E : ℝ) * ‖a‖ ^ 2), ENNReal.ofReal_lt_top,
    fun t => velocityDirectionalKernel_mass_le v hv a E hE t⟩⟩

end AdmissibleEuler

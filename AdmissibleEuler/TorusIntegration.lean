module

public import AdmissibleEuler.TorusDerivative
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Integration over a fundamental cube

The torus measure used by the velocity space agrees with product Lebesgue
measure on the fundamental cube `[0, 1)^d` under the coordinatewise quotient
map. The proof uses the actual quotient measure on each circle and the product
measure theorem. Changing `(0, 1]` to `[0, 1)` is justified by the null boundary.

The coordinates of the cube are ordinary real tuples. Their projection agrees
with the Euclidean projection already used for spatial differentiation, after
applying `WithLp.toLp 2`. No equality between differently normed spaces or their
volume constructions is assumed.

The integral bridge includes integrability transport. Its energy specialization
uses the integrability of the squared norm of an actual `VelocityL2` element.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory
open scoped MeasureTheory

/-- Product Lebesgue measure on the real coordinate space. -/
def coordinateVolume (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => (volume : Measure ℝ))

/-- The unit fundamental cube, with left endpoints included. -/
def fundamentalCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1)

/-- The coordinatewise quotient map from real tuples to the unit torus. -/
def torusCoordinateProjection (d : ℕ) (x : Fin d → ℝ) : Torus d :=
  fun i => (x i : AddCircle (1 : ℝ))

/-- The coordinate quotient is the projection used by the Euclidean lifts. -/
theorem torusCoordinateProjection_eq (d : ℕ) (x : Fin d → ℝ) :
    torusCoordinateProjection d x = torusProjection d (WithLp.toLp 2 x) :=
  rfl

/-- The fundamental cube is a measurable subset of the coordinate space. -/
theorem fundamentalCube_measurableSet (d : ℕ) : MeasurableSet (fundamentalCube d) := by
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

/-- Restricting product Lebesgue measure to `[0, 1)^d` and projecting gives
exactly the product torus measure, including its normalization. -/
theorem torusCoordinateProjection_measurePreserving (d : ℕ) :
    MeasurePreserving (torusCoordinateProjection d)
      ((coordinateVolume d).restrict (fundamentalCube d)) (torusVolume d) := by
  have hcircle : MeasurePreserving
      (fun r : ℝ => (r : AddCircle (1 : ℝ)))
      (volume.restrict (Set.Ico (0 : ℝ) 1))
      (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using AddCircle.measurePreserving_mk (1 : ℝ) (0 : ℝ)
  rw [coordinateVolume, fundamentalCube, Measure.restrict_pi_pi]
  exact measurePreserving_pi
    (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
    (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ))))
    (fun _ => hcircle)

section Integrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- An integrable torus field has an integrable lift on the fundamental cube. -/
theorem integrableOn_fundamentalCube_lift {d : ℕ} (f : Torus d → E)
    (hf : Integrable f (torusVolume d)) :
    IntegrableOn (fun x => f (torusCoordinateProjection d x))
      (fundamentalCube d) (coordinateVolume d) := by
  exact (torusCoordinateProjection_measurePreserving d).integrable_comp_of_integrable hf

/-- The actual torus integral equals the product Lebesgue integral of its lift
over `[0, 1)^d`; the integrability premise rules out totalized-integral shortcuts. -/
theorem integral_fundamentalCube_lift {d : ℕ} (f : Torus d → E)
    (hf : Integrable f (torusVolume d)) :
    (∫ x in fundamentalCube d, f (torusCoordinateProjection d x) ∂coordinateVolume d) =
      ∫ y : Torus d, f y ∂torusVolume d := by
  have hmp := torusCoordinateProjection_measurePreserving d
  have hfmap : AEStronglyMeasurable f
      (Measure.map (torusCoordinateProjection d)
        ((coordinateVolume d).restrict (fundamentalCube d))) := by
    rw [hmp.map_eq]
    exact hf.aestronglyMeasurable
  calc
    (∫ x in fundamentalCube d, f (torusCoordinateProjection d x) ∂coordinateVolume d) =
        ∫ y : Torus d, f y ∂Measure.map (torusCoordinateProjection d)
          ((coordinateVolume d).restrict (fundamentalCube d)) :=
      (integral_map hmp.measurable.aemeasurable hfmap).symm
    _ = ∫ y : Torus d, f y ∂torusVolume d := by rw [hmp.map_eq]

end Integrals

/-- The kinetic energy of an actual L² velocity has the fundamental-cube
formula, with genuine integrability inherited from its L² norm. -/
theorem kineticEnergy_eq_integral_fundamentalCube {d : ℕ} (u : VelocityL2 d) :
    kineticEnergy u = (1 / 2 : ℝ) *
      ∫ x in fundamentalCube d, ‖u (torusCoordinateProjection d x)‖ ^ 2 ∂coordinateVolume d := by
  exact (kineticEnergy_eq_integral u).trans
    (congrArg (fun r : ℝ => (1 / 2 : ℝ) * r)
      (integral_fundamentalCube_lift (fun y : Torus d => ‖u y‖ ^ 2)
        (velocity_integrable_norm_sq u)).symm)

end AdmissibleEuler

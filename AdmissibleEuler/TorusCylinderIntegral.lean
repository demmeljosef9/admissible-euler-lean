module

public import AdmissibleEuler.SpaceTimeCoordinates
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Exact integration over the closed source cylinder

The actual Euclidean closed unit cube projects to the normalized torus
measure. The duplicate boundary faces have zero Lebesgue measure; no
injectivity of the quotient on the closed cube is asserted. Taking the
product with the unchanged time coordinate gives the exact closed-cylinder
integral used in the finite cutoff mass estimate in source Lemma 4.

Integrability is transported before applying the integral identity or
Fubini. A background continuous only on the source closed cylinder is
sufficient. No global extension or chart restriction on that background
is needed, and the Euclidean volume normalization is proved explicitly.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.TorusCylinderIntegral

open MeasureTheory Set Function

variable {d : ℕ}

/-- The closed coordinate cube, before identifying coordinates with the
actual Euclidean space. -/
def closedCoordinateCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)

/-- The actual closed unit cube in the Euclidean spatial vector space. -/
def closedSpatialCube (d : ℕ) : Set (SpatialVector d) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Including both faces of the coordinate cube does not alter its
pushforward: every boundary face has zero Lebesgue measure. -/
theorem coordinateProjection_measurePreserving (d : ℕ) :
    MeasurePreserving (torusCoordinateProjection d)
      ((coordinateVolume d).restrict (closedCoordinateCube d)) (torusVolume d) := by
  have hcircle : MeasurePreserving
      (fun r : ℝ => (r : AddCircle (1 : ℝ)))
      (volume.restrict (Set.Icc (0 : ℝ) 1))
      (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [← restrict_Ico_eq_restrict_Icc, restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using AddCircle.measurePreserving_mk (1 : ℝ) (0 : ℝ)
  rw [coordinateVolume, closedCoordinateCube, Measure.restrict_pi_pi]
  exact measurePreserving_pi
    (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
    (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ))))
    (fun _ => hcircle)

/-- The same normalized quotient statement holds for actual Euclidean
volume, using the proved volume preservation of `WithLp.ofLp`. -/
theorem spatialProjection_measurePreserving (d : ℕ) :
    MeasurePreserving (torusProjection d)
      ((volume : Measure (SpatialVector d)).restrict (closedSpatialCube d))
      (torusVolume d) := by
  have hcoords : MeasurePreserving
      (WithLp.ofLp : SpatialVector d → (Fin d → ℝ))
      (volume : Measure (SpatialVector d)) (coordinateVolume d) :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hmeas : MeasurableSet (closedCoordinateCube d) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hpre : (WithLp.ofLp : SpatialVector d → (Fin d → ℝ)) ⁻¹'
      closedCoordinateCube d = closedSpatialCube d := by
    ext x
    change (∀ i ∈ (univ : Set (Fin d)), 0 ≤ x i ∧ x i ≤ 1) ↔
      ∀ i, 0 ≤ x i ∧ x i ≤ 1
    simp only [Set.mem_univ, forall_const]
  have hrestrict := hcoords.restrict_preimage hmeas
  rw [hpre] at hrestrict
  exact (coordinateProjection_measurePreserving d).comp hrestrict

/-- Restricting time to the same closed interval and projecting the spatial
closed cube gives the actual source cylinder measure. -/
theorem cylinderProjection_measurePreserving (b c : ℝ) :
    MeasurePreserving
      (fun p : LocalizedStress.SpaceTime d => (p.1, torusProjection d p.2))
      ((volume : Measure (LocalizedStress.SpaceTime d)).restrict
        (Icc b c ×ˢ closedSpatialCube d))
      (((volume : Measure ℝ).restrict (Icc b c)).prod (torusVolume d)) := by
  have h := (MeasurePreserving.id ((volume : Measure ℝ).restrict (Icc b c))).prod
    (spatialProjection_measurePreserving d)
  rw [Measure.prod_restrict] at h
  exact h

section Integrals

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Genuine torus-cylinder integrability pulls back to the actual closed
Euclidean cylinder. -/
theorem integrableOn_cylinder_lift (b c : ℝ) (f : ℝ × Torus d → F)
    (hf : Integrable f (((volume : Measure ℝ).restrict (Icc b c)).prod (torusVolume d))) :
    IntegrableOn (fun p : LocalizedStress.SpaceTime d => f (p.1, torusProjection d p.2))
      (Icc b c ×ˢ closedSpatialCube d) volume :=
  (cylinderProjection_measurePreserving b c).integrable_comp_of_integrable hf

/-- The exact cylinder integral has no unspecified normalization factor. -/
theorem integral_cylinder_lift (b c : ℝ) (f : ℝ × Torus d → F)
    (hf : Integrable f (((volume : Measure ℝ).restrict (Icc b c)).prod (torusVolume d))) :
    (∫ p : LocalizedStress.SpaceTime d in Icc b c ×ˢ closedSpatialCube d,
      f (p.1, torusProjection d p.2)) =
      ∫ p : ℝ × Torus d, f p
        ∂(((volume : Measure ℝ).restrict (Icc b c)).prod (torusVolume d)) := by
  have hmp := cylinderProjection_measurePreserving (d := d) b c
  have hm : AEStronglyMeasurable f
      (Measure.map (fun p : LocalizedStress.SpaceTime d => (p.1, torusProjection d p.2))
        ((volume : Measure (LocalizedStress.SpaceTime d)).restrict
          (Icc b c ×ˢ closedSpatialCube d))) := by
    rw [hmp.map_eq]
    exact hf.aestronglyMeasurable
  calc
    _ = ∫ p : ℝ × Torus d, f p ∂Measure.map
        (fun p : LocalizedStress.SpaceTime d => (p.1, torusProjection d p.2))
        ((volume : Measure (LocalizedStress.SpaceTime d)).restrict
          (Icc b c ×ˢ closedSpatialCube d)) :=
      (integral_map hmp.measurable.aemeasurable hm).symm
    _ = _ := by rw [hmp.map_eq]

/-- The source iterated integral follows by Fubini after genuine product
integrability has been established. -/
theorem integral_cylinder_lift_iterated (b c : ℝ) (f : ℝ × Torus d → F)
    (hf : Integrable f (((volume : Measure ℝ).restrict (Icc b c)).prod (torusVolume d))) :
    (∫ p : LocalizedStress.SpaceTime d in Icc b c ×ˢ closedSpatialCube d,
      f (p.1, torusProjection d p.2)) =
      ∫ t in Icc b c, ∫ y : Torus d, f (t, y) ∂torusVolume d :=
  (integral_cylinder_lift b c f hf).trans (integral_prod f hf)

/-- Continuity only on the compact source cylinder supplies the required
integrability; no regularity of an extension is assumed. -/
theorem continuousOn_cylinder_integrable (b c : ℝ) (f : ℝ × Torus d → F)
    (hf : ContinuousOn f (Icc b c ×ˢ (univ : Set (Torus d)))) :
    Integrable f (((volume : Measure ℝ).restrict (Icc b c)).prod (torusVolume d)) := by
  have hi : IntegrableOn f (Icc b c ×ˢ (univ : Set (Torus d)))
      ((volume : Measure ℝ).prod (torusVolume d)) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  change Integrable f (((volume : Measure ℝ).prod (torusVolume d)).restrict
    (Icc b c ×ˢ (univ : Set (Torus d)))) at hi
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hi
  exact hi

/-- The actual outer closed cell of the native partition has the same
integral as the source torus cylinder, together with genuine integrability.
This is the form used to sum the finite-cell trace estimates. -/
theorem continuousOn_closedCell_lift (b c : ℝ) (hbc : b < c)
    (f : ℝ × Torus d → F)
    (hf : ContinuousOn f (Icc b c ×ˢ (univ : Set (Torus d)))) :
    IntegrableOn (fun p : LocalizedStress.SpaceTime d => f (p.1, torusProjection d p.2))
        (SpaceTimeCoordinates.closedCell (SpaceTimeCoordinates.cylinderBox d b c hbc)) volume ∧
      (∫ p : LocalizedStress.SpaceTime d in
        SpaceTimeCoordinates.closedCell (SpaceTimeCoordinates.cylinderBox d b c hbc),
        f (p.1, torusProjection d p.2)) =
        ∫ t in Icc b c, ∫ y : Torus d, f (t, y) ∂torusVolume d := by
  rw [SpaceTimeCoordinates.closedCell_cylinderBox]
  have hi := continuousOn_cylinder_integrable b c f hf
  exact ⟨integrableOn_cylinder_lift b c f hi, integral_cylinder_lift_iterated b c f hi⟩

end Integrals

end AdmissibleEuler.TorusCylinderIntegral

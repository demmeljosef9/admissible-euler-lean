module

public import AdmissibleEuler.TorusDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Continuity and bounds for derivatives on the torus

The spatial derivative is defined in `TorusDerivative` using a Euclidean
representative, but its regularity is proved through the quotient map. No
continuity of the chosen representative is used or assumed.

A smooth actual Euclidean lift gives a continuous torus function and a
continuous spatial derivative. Compactness then bounds the operator norm of
that derivative. The same argument applies jointly to time and space and
gives a uniform bound on any compact interval of time times the torus.

These are representation lemmas for the smooth tests in Definition 1. They
do not yet define the test class, assert its equivalence with the manuscript's
test class, or prove integrability of the Euler weak-form terms.
-/

public section

namespace AdmissibleEuler

open scoped ContDiff

/-- The spatial projection is an open quotient map. The homeomorphism from
Euclidean space to its coordinate product is used only for the topology. -/
theorem torusProjection_isOpenQuotientMap (d : ℕ) :
    IsOpenQuotientMap (torusProjection d) := by
  let q : ℝ → AddCircle (1 : ℝ) := fun r ↦ (r : AddCircle (1 : ℝ))
  have hq : IsOpenQuotientMap q :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have hpi : IsOpenQuotientMap (Pi.map (fun _ : Fin d ↦ q)) :=
    IsOpenQuotientMap.piMap (fun _ ↦ hq)
  exact hpi.comp
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isOpenQuotientMap

/-- Adding an unchanged real time coordinate preserves the open quotient
property of the spatial projection. -/
theorem spaceTimeProjection_isOpenQuotientMap (d : ℕ) :
    IsOpenQuotientMap
      (Prod.map (id : ℝ → ℝ) (torusProjection d)) :=
  IsOpenQuotientMap.id.prodMap (torusProjection_isOpenQuotientMap d)

section Spatial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness of the actual Euclidean lift implies continuity on the torus.
-/
theorem continuous_of_contDiff_torusLift {d : ℕ} (φ : Torus d → F)
    (hφ : ContDiff ℝ ∞ (fun x : SpatialVector d ↦ φ (torusProjection d x))) :
    Continuous φ := by
  apply (torusProjection_isOpenQuotientMap d).continuous_comp_iff.mp
  exact hφ.continuous

/-- The descended spatial derivative of a smooth actual lift is continuous
as a map into continuous linear maps with their operator norm. -/
theorem spatialDerivative_continuous {d : ℕ} (φ : Torus d → F)
    (hφ : ContDiff ℝ ∞ (fun x : SpatialVector d ↦ φ (torusProjection d x))) :
    Continuous (spatialDerivative φ) := by
  apply (torusProjection_isOpenQuotientMap d).continuous_comp_iff.mp
  change Continuous (fun x : SpatialVector d ↦
    spatialDerivative φ (torusProjection d x))
  simpa only [spatialDerivative_projection] using
    hφ.continuous_fderiv (by simp)

/-- The spatial derivative of a smooth actual lift has uniformly bounded
operator norm on the compact torus. Boundedness is derived from smoothness.
-/
theorem spatialDerivative_norm_bounded {d : ℕ} (φ : Torus d → F)
    (hφ : ContDiff ℝ ∞ (fun x : SpatialVector d ↦ φ (torusProjection d x))) :
    ∃ C : ℝ, ∀ y : Torus d, ‖spatialDerivative φ y‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Torus d))).exists_bound_of_continuousOn
      (spatialDerivative_continuous φ hφ).continuousOn
  exact ⟨C, fun y ↦ hC y (Set.mem_univ y)⟩

end Spatial

section SpaceTime

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint smoothness of the actual space-time lift implies joint continuity
of its descended spatial derivative. No separate slice-regularity hypothesis
is imposed. -/
theorem spatialDerivative_joint_continuous {d : ℕ} (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ ∞
      (fun p : ℝ × SpatialVector d ↦ φ p.1 (torusProjection d p.2))) :
    Continuous (fun p : ℝ × Torus d ↦ spatialDerivative (φ p.1) p.2) := by
  have hfamily : ContDiff ℝ ∞
      (fun p : (ℝ × SpatialVector d) × SpatialVector d ↦
        φ p.1.1 (torusProjection d p.2)) :=
    hφ.comp₂ contDiff_fst.fst contDiff_snd
  have hpartial : Continuous (fun p : ℝ × SpatialVector d ↦
      fderiv ℝ (fun z : SpatialVector d ↦ φ p.1 (torusProjection d z)) p.2) :=
    Continuous.fderiv
      (f := fun p : ℝ × SpatialVector d ↦
        fun z : SpatialVector d ↦ φ p.1 (torusProjection d z))
      (g := fun p : ℝ × SpatialVector d ↦ p.2)
      hfamily continuous_snd (by simp)
  apply (spaceTimeProjection_isOpenQuotientMap d).continuous_comp_iff.mp
  change Continuous (fun p : ℝ × SpatialVector d ↦
    spatialDerivative (φ p.1) (torusProjection d p.2))
  simpa only [spatialDerivative_projection] using hpartial

/-- The spatial derivative has a uniform operator-norm bound on `[0, T]`
times the torus. The endpoints are included; no positivity assumption on `T`
is necessary. -/
theorem spatialDerivative_norm_bounded_on_Icc {d : ℕ} (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ ∞
      (fun p : ℝ × SpatialVector d ↦ φ p.1 (torusProjection d p.2))) (T : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y : Torus d,
      ‖spatialDerivative (φ t) y‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).prod
      (isCompact_univ : IsCompact (Set.univ : Set (Torus d)))).exists_bound_of_continuousOn
        (spatialDerivative_joint_continuous φ hφ).continuousOn
  exact ⟨C, fun t ht y ↦ hC (t, y) ⟨ht, Set.mem_univ y⟩⟩

end SpaceTime

end AdmissibleEuler

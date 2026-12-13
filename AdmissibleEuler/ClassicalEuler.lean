module

public import AdmissibleEuler.TorusC1Calculus
public import AdmissibleEuler.SmoothTests
public import AdmissibleEuler.EulerTimeIntegrals

/-!
# Classical Euler fields on the source finite closed cylinder

The strong velocity has exactly C¹ regularity on `[0,T]` times the torus,
expressed using its periodic Euclidean lift. Its values outside this cylinder
are arbitrary. The classical momentum equation is required only at interior
times, so unrestricted time derivatives at the endpoints are never used.
The pressure has one continuous spatial derivative at each interior time;
no time derivative of pressure is assumed.

The actual continuous spatial field determines an element of the existing
solenoidal L² space. This module records that path and its norm continuity.
It does not assume an energy identity or the weak-strong uniqueness result.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set
open scoped ContDiff

/-- C¹ regularity on the actual finite closed space-time cylinder. -/
def IsC1SpaceTimeOn {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ → Torus d → F) (T : ℝ) : Prop :=
  ContDiffOn ℝ 1
    (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))
    (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d)))

/-- A closed-cylinder C¹ field has a C¹ spatial lift at each endpoint as
well as each interior time. No off-cylinder regularity is needed. -/
theorem IsC1SpaceTimeOn.contDiff_space {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → Torus d → F} {T t : ℝ} (hφ : IsC1SpaceTimeOn φ T)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ContDiff ℝ 1 (fun x : SpatialVector d => φ t (torusProjection d x)) := by
  apply contDiffOn_univ.mp
  exact hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨ht, mem_univ x⟩)

/-- Joint continuity on the finite cylinder descends through the genuine
torus quotient. The time coordinate remains restricted to `[0,T]`. -/
theorem IsC1SpaceTimeOn.continuous {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → Torus d → F} {T : ℝ} (hφ : IsC1SpaceTimeOn φ T) :
    Continuous (fun p : Icc (0 : ℝ) T × Torus d => φ p.1 p.2) := by
  apply (IsOpenQuotientMap.id.prodMap (torusProjection_isOpenQuotientMap d)).continuous_comp_iff.mp
  change Continuous (fun p : Icc (0 : ℝ) T × SpatialVector d =>
    φ p.1 (torusProjection d p.2))
  exact hφ.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨p.1.property, mem_univ p.2⟩)

/-- A classical Euler solution on a finite cylinder: one actual C¹
velocity, one pressure with C¹ spatial slices, the pointwise momentum
equation at interior times, and divergence zero including the endpoints.
No energy or weak-solution predicate is inserted as an assumption. -/
structure IsClassicalEulerSolutionOn {d : ℕ} (T : ℝ)
    (U : ℝ → Torus d → SpatialVector d) (p : ℝ → Torus d → ℝ) : Prop where
  regularity : IsC1SpaceTimeOn U T
  pressure_regularity : ∀ t ∈ Ioo (0 : ℝ) T,
    ContDiff ℝ 1 (fun x : SpatialVector d => p t (torusProjection d x))
  divergence_eq_zero : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Torus d,
    spatialDivergence (U t) x = 0
  equation : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Torus d,
    timeDerivative U t x + spatialDerivative (U t) x (U t x) +
      scalarTestGradient (p t) x = 0

/-- The actual source H-valued path of a classical solution on its given
closed time interval. -/
def IsClassicalEulerSolutionOn.velocity {d : ℕ} {T : ℝ}
    {U : ℝ → Torus d → SpatialVector d} {p : ℝ → Torus d → ℝ}
    (hU : IsClassicalEulerSolutionOn T U p) (t : Icc (0 : ℝ) T) : SolenoidalL2 d :=
  ⟨continuousFieldL2 (U t)
      (continuous_of_contDiff_torusLift_c1 (U t) (hU.regularity.contDiff_space t.property)),
    divergenceFree_mem_solenoidal_c1 (U t) (hU.regularity.contDiff_space t.property)
      (hU.divergence_eq_zero t t.property)⟩

/-- The continuous classical field is an actual representative of the
same L² velocity class at each source time. -/
theorem IsClassicalEulerSolutionOn.velocity_coeFn_ae {d : ℕ} {T : ℝ}
    {U : ℝ → Torus d → SpatialVector d} {p : ℝ → Torus d → ℝ}
    (hU : IsClassicalEulerSolutionOn T U p) (t : Icc (0 : ℝ) T) :
    ((hU.velocity t : VelocityL2 d) : Torus d → SpatialVector d) =ᵐ[torusVolume d] U t :=
  continuousFieldL2_coeFn_ae (U t) _

/-- Joint closed-cylinder continuity gives norm continuity of the actual
strong velocity in H. This is a property of the classical solution only. -/
theorem IsClassicalEulerSolutionOn.velocity_continuous {d : ℕ} {T : ℝ}
    {U : ℝ → Torus d → SpatialVector d} {p : ℝ → Torus d → ℝ}
    (hU : IsClassicalEulerSolutionOn T U p) : Continuous hU.velocity := by
  let F : C(Icc (0 : ℝ) T × Torus d, SpatialVector d) :=
    ⟨fun q => U q.1 q.2, hU.regularity.continuous⟩
  have hc : Continuous (fun t : Icc (0 : ℝ) T =>
      ContinuousMap.toLp 2 (torusVolume d) ℝ (F.curry t)) :=
    (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
      F.curry.continuous
  exact hc.subtype_mk (fun t => (hU.velocity t).property)

end AdmissibleEuler

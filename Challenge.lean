module

public import Mathlib

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators ContDiff

/-!
# Explicit admissible Euler specification

The main existence specification combines Theorem 1 with the construction's
almost-everywhere energy equality. A separate statement formalizes the
introduction's nonuniqueness remark as an additional result, separate from
Theorem 1. The earlier statements specify supporting matrix, energy,
derivative and measure facts.

Only mathlib is imported. The fifteen transparent definitions below give
the complete meanings of the PDE objects in the two standalone statements; their
bodies are included in the separate definition comparison. Deliberate theorem
holes are compared with the independently compiled Solution environment.
-/

/-- Equation `reynoldscorr`, with the symmetric part and stress expanded. -/
theorem AdmissibleEuler.stress_cancellation
    {ι : Type*} (w n : ι → ℝ) (W : Matrix ι ι ℝ) (r : ℝ) :
    W + (2 * r) • ((1 / 2 : ℝ) •
        (Matrix.vecMulVec n w + (Matrix.vecMulVec n w).transpose)) -
        Matrix.vecMulVec (w + r • n) (w + r • n) =
      (W - Matrix.vecMulVec w w) - r ^ 2 • Matrix.vecMulVec n n := by
  sorry

/-- The positive-definiteness assertion in Step A of Lemma 4 for a supplied
unit eigendirection. The following target also supplies such a direction. -/
theorem AdmissibleEuler.rank_one_perturbation_posDef
    {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {n : ι → ℝ} {eigenvalue r : ℝ}
    (hn : dotProduct n n = 1)
    (heig : R.mulVec n = eigenvalue • n)
    (hr : r ^ 2 ≤ eigenvalue / 2) :
    (R - r ^ 2 • Matrix.vecMulVec n n).PosDef := by
  sorry

/-- The matrix choice in Step A: one unit eigendirection, with a positive
eigenvalue and the trace bound, works for every amplitude in the stated range.
No existence of a localized PDE perturbation is asserted here. -/
theorem AdmissibleEuler.exists_positive_stress_perturbation
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (W : Matrix ι ι ℝ)
    (hR : (W - Matrix.vecMulVec w w).PosDef) :
    ∃ (n : ι → ℝ) (eigenvalue : ℝ),
      dotProduct n n = 1 ∧
      (W - Matrix.vecMulVec w w).mulVec n = eigenvalue • n ∧
      0 < eigenvalue ∧
      Matrix.trace (W - Matrix.vecMulVec w w) / (Fintype.card ι : ℝ) ≤ eigenvalue ∧
      ∀ r : ℝ, r ^ 2 ≤ eigenvalue / 2 →
        (W + (2 * r) • ((1 / 2 : ℝ) •
          (Matrix.vecMulVec n w + (Matrix.vecMulVec n w).transpose)) -
          Matrix.vecMulVec (w + r • n) (w + r • n)).PosDef := by
  sorry

/-- The spatial L² norm gives exactly the kinetic-energy integral on the torus. -/
theorem AdmissibleEuler.euclidean_torus_energy_formula
    {d : ℕ}
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ)))))) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 =
      (1 / 2 : ℝ) * ∫ x : Fin d → AddCircle (1 : ℝ), ‖u x‖ ^ 2
        ∂Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ)))) := by
  sorry

/-- The perpendicular unit direction used in Lemma 4 Step C exists for d>1. -/
theorem AdmissibleEuler.unit_perpendicular_exists
    {d : ℕ} (hd : 1 < d) (n : Fin d → ℝ) (hn : dotProduct n n = 1) :
    ∃ k : Fin d → ℝ, dotProduct k k = 1 ∧ dotProduct n k = 0 := by
  sorry

/-- The weak-continuity step in Lemma 2 includes every time, including zero. -/
theorem AdmissibleEuler.weak_energy_bound_all_times
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℝ → H} {C : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ H (u t)) (Set.Ici 0))
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      (1 / 2 : ℝ) * ‖u t‖ ^ 2 ≤ C) :
    ∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) * ‖u t‖ ^ 2 ≤ C := by
  sorry

/-- A torus lift has the same derivative at every representative of a point. -/
theorem AdmissibleEuler.torus_lift_derivative_independent
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : (Fin d → AddCircle (1 : ℝ)) → F)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : (fun i : Fin d => (x i : AddCircle (1 : ℝ))) =
      (fun i : Fin d => (y i : AddCircle (1 : ℝ)))) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) =>
      φ (fun i : Fin d => (z i : AddCircle (1 : ℝ)))) x =
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) =>
      φ (fun i : Fin d => (z i : AddCircle (1 : ℝ)))) y := by
  sorry

/-- The actual matrix-measure defect and trace bound imply the energy bound
at every nonnegative time, through weak continuity of the actual torus L² path. -/
theorem AdmissibleEuler.measure_defect_energy_bound_all_times
    {d : ℕ}
    {u : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2
      (Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ)))))}
    {V : ℝ → Matrix (Fin d) (Fin d)
      (SignedMeasure (Fin d → AddCircle (1 : ℝ)))} {E : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ
      (Lp (EuclideanSpace ℝ (Fin d)) 2
        (Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ))))))
      (u t)) (Set.Ici 0))
    (hdefect : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      ∀ s : Set (Fin d → AddCircle (1 : ℝ)), MeasurableSet s →
        Matrix.PosSemidef (fun i j =>
          (V t i j -
            (Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ))))).withDensityᵥ
              (fun x => u t x i * u t x j)) s
          : Matrix (Fin d) (Fin d) ℝ))
    (htrace : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      (1 / 2 : ℝ) * (∑ i : Fin d, V t i i Set.univ) ≤ E) :
    ∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) * ‖u t‖ ^ 2 ≤ E := by
  sorry

/-!
# Explicit canonical meanings for the main existence specification

The half-line test convention is the recorded smooth real-time extension of
periodic Euclidean lifts. Tests may be nonzero at time zero. Negative-time
path values are unconstrained. Alternative manifold/one-sided conventions
are not identified by an unproved equivalence assertion.
-/

noncomputable section

namespace AdmissibleEuler

open MeasureTheory
open scoped BigOperators ContDiff

/-- Euclidean d-dimensional real velocity vectors, with their Euclidean norm. -/
abbrev SpatialVector (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The unit-period flat torus, as the product of d real circles modulo ℤ. -/
abbrev Torus (d : ℕ) := Fin d → AddCircle (1 : ℝ)

/-- Product Lebesgue volume on the unit-period torus, of total mass one. -/
def torusVolume (d : ℕ) : Measure (Torus d) :=
  Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ))))

/-- Square-integrable Euclidean vector fields, identified up to a.e. equality. -/
abbrev VelocityL2 (d : ℕ) := Lp (SpatialVector d) 2 (torusVolume d)

/-- The additive quotient map reducing each Euclidean coordinate modulo one. -/
def torusProjection (d : ℕ) : SpatialVector d →+ Torus d where
  toFun x := fun i ↦ (x i : AddCircle (1 : ℝ))
  map_zero' := by
    funext i
    rfl
  map_add' x y := by
    funext i
    rfl

/-- The coordinatewise representative of a torus point in the cube [0,1). -/
def torusRepresentative {d : ℕ} (y : Torus d) : SpatialVector d :=
  WithLp.toLp 2 (fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (y i)).val)

section SpatialDerivativeDefinition

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Fréchet derivative of the periodic Euclidean lift at the selected
representative. The compared lift theorem proves representative independence. -/
def spatialDerivative {d : ℕ} (φ : Torus d → F) (y : Torus d) :
    SpatialVector d →L[ℝ] F :=
  fderiv ℝ (fun x : SpatialVector d ↦ φ (torusProjection d x))
    (torusRepresentative y)

end SpatialDerivativeDefinition

/-- The field vanishes at every time above a single positive bound; values
near time zero are allowed and negative-time support is unrestricted. -/
def HasUpperTimeCutoff {d : ℕ} {F : Type*} [Zero F]
    (φ : ℝ → Torus d → F) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t → ∀ y, φ t y = 0

section TimeDerivativeDefinitions

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint C∞ regularity of the real-time, periodic Euclidean spatial lift. -/
def IsSmoothSpaceTime (φ : ℝ → Torus d → F) : Prop :=
  ContDiff ℝ ∞
    (fun p : ℝ × SpatialVector d ↦ φ p.1 (torusProjection d p.2))

/-- The ordinary derivative in real time, with the torus point fixed. -/
def timeDerivative (φ : ℝ → Torus d → F) (t : ℝ) (y : Torus d) : F :=
  deriv (fun s : ℝ ↦ φ s y) t

end TimeDerivativeDefinitions

/-- A smooth vector test with bounded positive-time support; it may be
nonzero at time zero and therefore detects the initial-data term. -/
def IsSmoothVectorTest {d : ℕ} (φ : ℝ → Torus d → SpatialVector d) : Prop :=
  IsSmoothSpaceTime φ ∧ HasUpperTimeCutoff φ

/-- The trace of the descended spatial derivative in the Euclidean basis. -/
def spatialDivergence {d : ℕ} (v : Torus d → SpatialVector d) (y : Torus d) : ℝ :=
  ∑ i : Fin d, (spatialDerivative v y (EuclideanSpace.single i (1 : ℝ))) i

/-- A smooth vector test whose spatial divergence vanishes at every
nonnegative time and every torus point. -/
def IsDivergenceFreeTest {d : ℕ} (φ : ℝ → Torus d → SpatialVector d) : Prop :=
  IsSmoothVectorTest φ ∧
    ∀ t : ℝ, 0 ≤ t → ∀ y : Torus d, spatialDivergence (φ t) y = 0

end AdmissibleEuler


/-- The source main theorem and the construction's a.e. energy equality,
with all PDE meanings explicit and genuine time integrability displayed.
The datum may have arbitrary mean. Tests use the recorded smooth-extension
convention and may be nonzero at time zero. -/
theorem AdmissibleEuler.main_existence_specification
    {d : ℕ} (hd : 1 < d)
    (u₀ : AdmissibleEuler.VelocityL2 d)
    (hdiv₀ : ∀ (ψ : AdmissibleEuler.Torus d → ℝ),
      ContDiff ℝ ∞ (fun x : AdmissibleEuler.SpatialVector d =>
        ψ (AdmissibleEuler.torusProjection d x)) →
      (∫ x : AdmissibleEuler.Torus d,
        AdmissibleEuler.spatialDerivative ψ x (u₀ x)
          ∂AdmissibleEuler.torusVolume d) = 0) :
    ∃ u : ℝ → AdmissibleEuler.VelocityL2 d,
      u 0 = u₀ ∧
      ContinuousOn
        (fun t => toWeakSpace ℝ (AdmissibleEuler.VelocityL2 d) (u t))
        (Set.Ici (0 : ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ (ψ : AdmissibleEuler.Torus d → ℝ),
        ContDiff ℝ ∞ (fun x : AdmissibleEuler.SpatialVector d =>
          ψ (AdmissibleEuler.torusProjection d x)) →
        (∫ x : AdmissibleEuler.Torus d,
          AdmissibleEuler.spatialDerivative ψ x (u t x)
            ∂AdmissibleEuler.torusVolume d) = 0) ∧
      (∀ (φ : ℝ → AdmissibleEuler.Torus d → AdmissibleEuler.SpatialVector d),
        AdmissibleEuler.IsDivergenceFreeTest φ →
        let F : ℝ → ℝ := fun t =>
          ∫ x : AdmissibleEuler.Torus d,
            inner ℝ (u t x) (AdmissibleEuler.timeDerivative φ t x) +
              inner ℝ (u t x)
                (AdmissibleEuler.spatialDerivative (φ t) x (u t x))
            ∂AdmissibleEuler.torusVolume d
        IntegrableOn F (Set.Ici (0 : ℝ)) ∧
          (∫ t in Set.Ici (0 : ℝ), F t) +
            (∫ x : AdmissibleEuler.Torus d, inner ℝ (u₀ x) (φ 0 x)
              ∂AdmissibleEuler.torusVolume d) = 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        (1 / 2 : ℝ) * ‖u t‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
        (1 / 2 : ℝ) * ‖u t‖ ^ 2 = (1 / 2 : ℝ) * ‖u₀‖ ^ 2) := by
  sorry

@[expose] public section

noncomputable section

namespace AdmissibleEuler

/-- An admissible Euler path, stated directly in the ambient torus L² space.
Every value is distributionally divergence-free; negative-time values are
arbitrary solenoidal extensions. Initial trace, weak continuity, the genuine
integrable Euler equation and the initial-energy bound concern nonnegative
time. The initial trace and integrability are consequences of the source
definition, retained here to make the standalone statement explicit. -/
def AdmissiblePathSpecification {d : ℕ} (u₀ : VelocityL2 d)
    (u : ℝ → VelocityL2 d) : Prop :=
  (∀ t : ℝ, ∀ ψ : Torus d → ℝ,
    ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x)) →
    (∫ x : Torus d, spatialDerivative ψ x (u t x) ∂torusVolume d) = 0) ∧
  u 0 = u₀ ∧
  ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t)) (Set.Ici (0 : ℝ)) ∧
  (∀ φ : ℝ → Torus d → SpatialVector d, IsDivergenceFreeTest φ →
    let F : ℝ → ℝ := fun t => ∫ x : Torus d,
      inner ℝ (u t x) (timeDerivative φ t x) +
        inner ℝ (u t x) (spatialDerivative (φ t) x (u t x)) ∂torusVolume d
    IntegrableOn F (Set.Ici (0 : ℝ)) ∧
      (∫ t in Set.Ici (0 : ℝ), F t) +
        (∫ x : Torus d, inner ℝ (u₀ x) (φ 0 x) ∂torusVolume d) = 0) ∧
  ∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) * ‖u t‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2

/-- A measure-valued subsolution with energy ceiling exactly the initial
kinetic energy. Moment entries are genuine finite signed measures; positivity
and the trace bound hold a.e. in nonnegative time. Weak measurability means
a.e. measurability of every continuous-test pairing, as in the library's
recorded Lebesgue convention. The displayed time integrability is derived
from these source conditions. Negative-time velocity values are arbitrary
solenoidal extensions, and the moment has no negative-time requirements. -/
def SubsolutionSpecification {d : ℕ} (u₀ : VelocityL2 d)
    (w : ℝ → VelocityL2 d)
    (W : ℝ → Matrix (Fin d) (Fin d) (SignedMeasure (Torus d))) : Prop :=
  (∀ t : ℝ, ∀ ψ : Torus d → ℝ,
    ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x)) →
    (∫ x : Torus d, spatialDerivative ψ x (w t x) ∂torusVolume d) = 0) ∧
  w 0 = u₀ ∧
  ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (w t)) (Set.Ici (0 : ℝ)) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ i j : Fin d, W t i j = W t j i) ∧
  (∀ (i j : Fin d) (f : C(Torus d, ℝ)),
    AEMeasurable (fun t => ∫ᵛ x, f x ∂•(W t i j))
      (volume.restrict (Set.Ici (0 : ℝ)))) ∧
  (∀ φ : ℝ → Torus d → SpatialVector d, IsDivergenceFreeTest φ →
    let F : ℝ → ℝ := fun t =>
      (∫ x : Torus d, inner ℝ (w t x) (timeDerivative φ t x) ∂torusVolume d) +
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ᵛ x, (spatialDerivative (φ t) x (EuclideanSpace.single j (1 : ℝ))) i
            ∂•(W t i j)
    IntegrableOn F (Set.Ici (0 : ℝ)) ∧
      (∫ t in Set.Ici (0 : ℝ), F t) +
        (∫ x : Torus d, inner ℝ (u₀ x) (φ 0 x) ∂torusVolume d) = 0) ∧
  (∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
    ∀ s : Set (Torus d), MeasurableSet s →
      Matrix.PosSemidef (fun i j =>
        (W t i j - (torusVolume d).withDensityᵥ
          (fun x => w t x i * w t x j)) s : Matrix (Fin d) (Fin d) ℝ)) ∧
  ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
    (1 / 2 : ℝ) * (∑ i : Fin d, W t i i Set.univ) ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2

/-- The introductory nonuniqueness equivalence U1 for each fixed solenoidal
datum in dimension greater than one. Two admissible paths differ as L²
classes at a nonnegative time exactly when a subsolution with the same datum
and initial-energy ceiling has strictly positive exponential energy deficit.
This does not assert nonuniqueness for every datum. -/
theorem nonuniqueness_specification
    {d : ℕ} (hd : 1 < d) (u₀ : VelocityL2 d)
    (hdiv₀ : ∀ ψ : Torus d → ℝ,
      ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x)) →
      (∫ x : Torus d, spatialDerivative ψ x (u₀ x) ∂torusVolume d) = 0) :
    (∃ u v : ℝ → VelocityL2 d,
      AdmissiblePathSpecification u₀ u ∧ AdmissiblePathSpecification u₀ v ∧
        ∃ t : ℝ, 0 ≤ t ∧ u t ≠ v t) ↔
    ∃ (w : ℝ → VelocityL2 d)
      (W : ℝ → Matrix (Fin d) (Fin d) (SignedMeasure (Torus d))),
      SubsolutionSpecification u₀ w W ∧
        0 < ∫ t in Set.Ici (0 : ℝ),
          Real.exp (-t) * ((1 / 2 : ℝ) * ‖u₀‖ ^ 2 - (1 / 2 : ℝ) * ‖w t‖ ^ 2) := by
  sorry

end AdmissibleEuler


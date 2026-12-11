module

public import AdmissibleEuler.Solenoidal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Weak topology and separability of the actual velocity spaces

The closed solenoidal subspace has a genuine orthogonal projection from
ambient `VelocityL2`. Continuous linear maps remain continuous between the
corresponding weak topologies. Since projection is the identity on the
subspace, weak continuity in the solenoidal space is equivalent to ambient
weak `L²` continuity on the same set.

The second-countability instances concern the norm topologies. Their proof
uses the actual finite Borel torus measure and finite-dimensional Euclidean
target: the Borel space is countably generated, the probability measure is
s-finite and hence separable, and mathlib's finite-exponent `Lp` theorem
applies. The subspace inherits second countability. No separability premise
is added to the paper's data, path or theorem.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory TopologicalSpace
open scoped ENNReal

/-- Orthogonal projection onto the actual closed solenoidal Hilbert subspace.
Its existence uses the completeness proved in `Solenoidal`. -/
def solenoidalProjection (d : ℕ) : VelocityL2 d →L[ℝ] SolenoidalL2 d :=
  (solenoidalSubspace d).orthogonalProjectionOnto

/-- The projection is the identity on every actual solenoidal velocity. -/
theorem solenoidalProjection_coe {d : ℕ} (u : SolenoidalL2 d) :
    solenoidalProjection d (u : VelocityL2 d) = u := by
  simp [solenoidalProjection]

/-- Weak continuity in the solenoidal space and ambient weak `L²` continuity
are equivalent, for the same path and the same domain set. -/
theorem solenoidal_weak_continuousOn_iff {d : ℕ} {α : Type*}
    [TopologicalSpace α] {s : Set α} {u : α → SolenoidalL2 d} :
    ContinuousOn (fun t => toWeakSpace ℝ (SolenoidalL2 d) (u t)) s ↔
      ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t : VelocityL2 d)) s := by
  constructor
  · intro hu
    exact solenoidal_weak_continuousOn_inclusion hu
  · intro hu
    have hproj : ContinuousOn
        (fun t => toWeakSpace ℝ (SolenoidalL2 d)
          (solenoidalProjection d (u t : VelocityL2 d))) s := by
      exact (WeakSpace.map (solenoidalProjection d)).continuous.comp_continuousOn hu
    simpa only [solenoidalProjection_coe] using hproj

/-- The actual Euclidean-valued torus `L²` space is second-countable in its
norm topology. All measure and exponent conditions are discharged here. -/
instance velocityL2_secondCountableTopology (d : ℕ) :
    SecondCountableTopology (VelocityL2 d) := by
  letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  infer_instance

/-- The actual solenoidal Hilbert space inherits second countability from
ambient `L²`; it is not assumed as an additional hypothesis. -/
instance solenoidalL2_secondCountableTopology (d : ℕ) :
    SecondCountableTopology (SolenoidalL2 d) := by
  infer_instance

end AdmissibleEuler

module

public import AdmissibleEuler.SpatialIntegrals
public import AdmissibleEuler.TorusRegularity
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# The solenoidal velocity Hilbert space

The space `H` preceding Definition 1 consists of the Euclidean-valued `L²`
classes with zero distributional divergence. For every scalar torus function
with a smooth actual Euclidean lift, its spatial derivative has a continuous
Riesz gradient. The gradient therefore determines an actual `L²` element.
Negative Hilbert pairing against this element is a continuous linear
functional and equals the usual distributional-divergence test integral.
Integrability of that integral is proved separately.

`solenoidalSubspace` is the intersection of all these functional kernels.
Its subtype inherits the ambient real inner product; closedness supplies
completeness. The resulting `SolenoidalL2` has no zero-mean condition and no
velocity regularity requirement beyond membership in the actual `L²` space.

The final map and theorem use the genuine weak topologies on the subspace
and ambient space. They establish the inclusion direction needed for the
energy argument, without identifying weak topology with norm topology.
The paper's smooth-test convention is represented by smooth periodic lifts;
its full equivalence with a manifold formulation remains a separate bridge.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped ContDiff

/-- The Riesz vector representing the actual descended spatial derivative.
Smoothness is needed for its continuity, not for this total definition. -/
def scalarTestGradient {d : ℕ} (ψ : Torus d → ℝ) : Torus d → SpatialVector d :=
  fun x => (InnerProductSpace.toDual ℝ (SpatialVector d)).symm (spatialDerivative ψ x)

/-- The gradient represents the descended derivative in the actual
Euclidean inner product. -/
theorem scalarTestGradient_inner {d : ℕ} (ψ : Torus d → ℝ)
    (x : Torus d) (v : SpatialVector d) :
    inner ℝ (scalarTestGradient ψ x) v = spatialDerivative ψ x v := by
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)

/-- A smooth actual lift gives a continuous Riesz gradient on the quotient
torus. No continuity of a chosen representative is used. -/
theorem scalarTestGradient_continuous {d : ℕ} (ψ : Torus d → ℝ)
    (hψ : ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x))) :
    Continuous (scalarTestGradient ψ) := by
  exact (InnerProductSpace.toDual ℝ (SpatialVector d)).symm.continuous.comp
    (spatialDerivative_continuous ψ hψ)

/-- The distributional test pairing is genuinely integrable for every
velocity class and every scalar test with a smooth lift. -/
theorem divergenceTest_integrable {d : ℕ} (u : VelocityL2 d) (ψ : Torus d → ℝ)
    (hψ : ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x))) :
    Integrable (fun x : Torus d => spatialDerivative ψ x (u x)) (torusVolume d) := by
  refine (velocity_inner_continuous_integrable u (scalarTestGradient ψ)
    (scalarTestGradient_continuous ψ hψ)).congr ?_
  filter_upwards with x
  rw [real_inner_comm, scalarTestGradient_inner]

/-- The actual distributional divergence evaluated on a smooth scalar test:
the negative pairing with its `L²` gradient. -/
def divergenceTestFunctional {d : ℕ} (ψ : Torus d → ℝ)
    (hψ : ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x))) :
    VelocityL2 d →L[ℝ] ℝ :=
  -(innerSL ℝ (continuousFieldL2 (scalarTestGradient ψ)
    (scalarTestGradient_continuous ψ hψ)))

/-- The continuous linear functional is exactly the distributional integral,
with the conventional minus sign for divergence. -/
theorem divergenceTestFunctional_apply {d : ℕ} (ψ : Torus d → ℝ)
    (hψ : ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x)))
    (u : VelocityL2 d) :
    divergenceTestFunctional ψ hψ u =
      -(∫ x : Torus d, spatialDerivative ψ x (u x) ∂torusVolume d) := by
  change -inner ℝ
      (continuousFieldL2 (scalarTestGradient ψ) (scalarTestGradient_continuous ψ hψ)) u = _
  rw [real_inner_comm, inner_continuousFieldL2_eq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_comm, scalarTestGradient_inner]

/-- Distributionally divergence-free velocity classes, as the intersection
of the kernels of all genuine smooth-scalar-test functionals. -/
def solenoidalSubspace (d : ℕ) : Submodule ℝ (VelocityL2 d) :=
  ⨅ (ψ : Torus d → ℝ)
    (hψ : ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x))),
      (divergenceTestFunctional ψ hψ).toLinearMap.ker

/-- Membership means exactly that the actual gradient test integral vanishes
for every scalar function with a smooth periodic Euclidean lift. -/
theorem mem_solenoidalSubspace_iff {d : ℕ} (u : VelocityL2 d) :
    u ∈ solenoidalSubspace d ↔
      ∀ (ψ : Torus d → ℝ)
        (hψ : ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x))),
        (∫ x : Torus d, spatialDerivative ψ x (u x) ∂torusVolume d) = 0 := by
  simp [solenoidalSubspace, divergenceTestFunctional_apply]

/-- The solenoidal subspace is closed in the actual `L²` norm topology. -/
theorem solenoidalSubspace_isClosed (d : ℕ) :
    IsClosed (solenoidalSubspace d : Set (VelocityL2 d)) := by
  simp only [solenoidalSubspace, Submodule.coe_iInf]
  refine isClosed_iInter fun ψ => isClosed_iInter fun hψ => ?_
  change IsClosed {u : VelocityL2 d | divergenceTestFunctional ψ hψ u = 0}
  exact isClosed_eq (divergenceTestFunctional ψ hψ).continuous continuous_const

/-- The paper's solenoidal velocity space, with the inherited real inner
product and no additional condition on the mean of a velocity. -/
abbrev SolenoidalL2 (d : ℕ) := ↥(solenoidalSubspace d)

/-- Closedness makes the inherited real inner product space complete. -/
instance solenoidalL2_completeSpace (d : ℕ) : CompleteSpace (SolenoidalL2 d) :=
  (solenoidalSubspace_isClosed d).isComplete.completeSpace_coe

/-- Inclusion of the solenoidal space into ambient `L²`, with the actual
weak topology on each side, is a continuous linear map. -/
def solenoidalWeakInclusion (d : ℕ) :
    WeakSpace ℝ (SolenoidalL2 d) →L[ℝ] WeakSpace ℝ (VelocityL2 d) :=
  WeakSpace.map (solenoidalSubspace d).subtypeL

/-- Weak continuity in the actual solenoidal space implies ambient weak
`L²` continuity on the same set, including any initial endpoint in that set. -/
theorem solenoidal_weak_continuousOn_inclusion {d : ℕ} {α : Type*}
    [TopologicalSpace α] {s : Set α} {u : α → SolenoidalL2 d}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (SolenoidalL2 d) (u t)) s) :
    ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t : VelocityL2 d)) s := by
  exact (solenoidalWeakInclusion d).continuous.comp_continuousOn hu

end AdmissibleEuler

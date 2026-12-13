module

public import AdmissibleEuler.AllTimeBound
public import AdmissibleEuler.TorusEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous pairings of weak and strong velocity paths

A uniformly norm-bounded weakly continuous Hilbert-valued path can be
paired continuously with a strongly continuous path. The proof splits
the change into a fixed-test weak pairing and a term bounded by the norm
change of the strong path. No norm continuity of the weak path is used.

For the actual torus L² velocity space, the canonical kinetic energy of
the difference has the exact polarization identity. A common energy bound
for the weak velocity and energy equality for the strong velocity yield
the usual nonnegative upper envelope `2 * E - inner ℝ u U`. These are
analytic ingredients for relative energy, not an assumption or proof of
the Euler weak-strong uniqueness theorem.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open Filter Set
open scoped Topology

/-- A bounded weakly continuous path paired with a strongly continuous
path gives a continuous scalar function on any parameter space. -/
theorem inner_continuous_of_weak_and_strong
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace X] {u U : X → H} {M : ℝ}
    (hu : Continuous (fun x => toWeakSpace ℝ H (u x)))
    (hU : Continuous U) (hbound : ∀ x, ‖u x‖ ≤ M) :
    Continuous (fun x => inner ℝ (u x) (U x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun r => inner ℝ (u r) (U r)) (𝓝 x)
    (𝓝 (inner ℝ (u x) (U x)))
  have hfixed : Tendsto (fun r => inner ℝ (u r) (U x)) (𝓝 x)
      (𝓝 (inner ℝ (u x) (U x))) := by
    have heval : Continuous (fun z : WeakSpace ℝ H =>
        (innerSL ℝ (U x)) ((toWeakSpace ℝ H).symm z)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (U x))
    have hc := heval.comp hu
    have ht := hc.tendsto x
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply,
      innerSL_apply_apply, real_inner_comm] using ht
  have hsmall : Tendsto (fun r => inner ℝ (u r) (U r - U x)) (𝓝 x) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun r => M * ‖U r - U x‖)
    · exact Eventually.of_forall fun r =>
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hbound r) (norm_nonneg _))
    · simpa only [sub_self, norm_zero, mul_zero] using
        (((hU.tendsto x).sub_const (U x)).norm.const_mul M)
  have heq : (fun r => inner ℝ (u r) (U x) + inner ℝ (u r) (U r - U x)) =
      (fun r => inner ℝ (u r) (U r)) := by
    funext r
    rw [inner_sub_right]
    ring
  have hsum := hfixed.add hsmall
  simpa only [heq, add_zero] using hsum

/-- The same pairing-continuity implication on a specified parameter set,
including its boundary. The norm bound is needed only on that set. -/
theorem inner_continuousOn_of_weak_and_strong
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace X] {u U : X → H} {s : Set X} {M : ℝ}
    (hu : ContinuousOn (fun x => toWeakSpace ℝ H (u x)) s)
    (hU : ContinuousOn U s) (hbound : ∀ x ∈ s, ‖u x‖ ≤ M) :
    ContinuousOn (fun x => inner ℝ (u x) (U x)) s := by
  apply continuousOn_iff_continuous_restrict.mpr
  exact inner_continuous_of_weak_and_strong
    (continuousOn_iff_continuous_restrict.mp hu)
    (continuousOn_iff_continuous_restrict.mp hU)
    (fun x => hbound x x.property)

/-- Exact relative-energy polarization in the actual Euclidean-valued
torus L² space, using the existing canonical kinetic energy. -/
theorem kineticEnergy_sub_eq {d : ℕ} (u U : VelocityL2 d) :
    kineticEnergy (u - U) = kineticEnergy u + kineticEnergy U - inner ℝ u U := by
  simp only [kineticEnergy, norm_sub_sq_real]
  ring

/-- The actual relative energy is nonnegative and bounded by the scalar
pairing envelope when the weak velocity obeys the common ceiling and the
strong velocity has exactly that energy. -/
theorem kineticEnergy_sub_envelope_bounds {d : ℕ}
    {u U : VelocityL2 d} {E : ℝ}
    (hu : kineticEnergy u ≤ E) (hU : kineticEnergy U = E) :
    0 ≤ kineticEnergy (u - U) ∧
      kineticEnergy (u - U) ≤ 2 * E - inner ℝ u U := by
  refine ⟨kineticEnergy_nonneg _, ?_⟩
  rw [kineticEnergy_sub_eq, hU]
  linarith

end AdmissibleEuler

module

public import AdmissibleEuler.GalerkinEvolution
public import AdmissibleEuler.FixedTestPairings
public import Mathlib.Topology.Bases
public import Mathlib.Topology.CompactOpen
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Actual Galerkin trajectories and a dense family of compactness tests

The trajectory for each cutoff is chosen from the proved global Galerkin
existence theorem. Its H inclusion, jointly continuous space-time field,
initial value, equation and energy bounds all concern that same choice.
The field represents the actual velocity class on every time slice, so it
can be used to construct genuine space-time moment densities.

For weak-path compactness we use the union of the finite Galerkin spaces.
It is a real submodule and is dense by the proved projection convergence.
For a fixed member g of that union, the projections P_N g equal g for all
sufficiently large N. Uniqueness of continuous representatives then makes
their spatial derivatives identical on that tail. Compactness bounds each
of the finitely many remaining derivatives. The genuine quadratic pairing
estimate and energy bound consequently give a time-Lipschitz constant
independent of N for each such test. Actual separability supplies a chosen
countable dense sequence of these finite-mode tests.

This changes the paper's all-smooth-test presentation of the first scalar
compactness step to a dense family of finite-mode tests. No uniform C¹
bound for arbitrary smooth tests, limiting trajectory, or limiting
subsolution is assumed or asserted here.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace NNReal Topology

/-- One actual global trajectory for each projected initial datum and
cutoff, supplied by the proved Galerkin ODE construction. -/
def galerkinTrajectory (d N : ℕ) (u₀ : SolenoidalL2 d) : ℝ → GalerkinSpace d N :=
  (exists_global_galerkin_evolution d N u₀).choose

private theorem galerkinTrajectory_spec (d N : ℕ) (u₀ : SolenoidalL2 d) :
    galerkinTrajectory d N u₀ 0 = galerkinInitial d N u₀ ∧
    (∀ t : ℝ, HasDerivAt (galerkinTrajectory d N u₀)
      (galerkinVectorField d N (galerkinTrajectory d N u₀ t)) t) ∧
    (∀ t : ℝ,
      kineticEnergy ((galerkinTrajectory d N u₀ t : SolenoidalL2 d) : VelocityL2 d) =
        kineticEnergy (galerkinProjection d N u₀ : VelocityL2 d)) ∧
    ∀ t : ℝ,
      kineticEnergy ((galerkinTrajectory d N u₀ t : SolenoidalL2 d) : VelocityL2 d) ≤
        kineticEnergy (u₀ : VelocityL2 d) :=
  (exists_global_galerkin_evolution d N u₀).choose_spec

theorem galerkinTrajectory_zero (d N : ℕ) (u₀ : SolenoidalL2 d) :
    galerkinTrajectory d N u₀ 0 = galerkinInitial d N u₀ :=
  (galerkinTrajectory_spec d N u₀).1

theorem galerkinTrajectory_hasDerivAt (d N : ℕ) (u₀ : SolenoidalL2 d) (t : ℝ) :
    HasDerivAt (galerkinTrajectory d N u₀)
      (galerkinVectorField d N (galerkinTrajectory d N u₀ t)) t :=
  (galerkinTrajectory_spec d N u₀).2.1 t

private theorem continuous_of_hasDerivAt_real
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f f' : ℝ → H) (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (hf t).continuousAt

theorem galerkinTrajectory_continuous (d N : ℕ) (u₀ : SolenoidalL2 d) :
    Continuous (galerkinTrajectory d N u₀) := by
  exact (continuous_of_hasDerivAt_real (H := GalerkinSpace d N)
    (galerkinTrajectory d N u₀)
    (fun t => galerkinVectorField d N (galerkinTrajectory d N u₀ t))
    (galerkinTrajectory_hasDerivAt d N u₀) :)

/-- The same finite-dimensional trajectory, included in the actual H. -/
def galerkinVelocity (d N : ℕ) (u₀ : SolenoidalL2 d) (t : ℝ) : SolenoidalL2 d :=
  galerkinTrajectory d N u₀ t

theorem galerkinVelocity_zero (d N : ℕ) (u₀ : SolenoidalL2 d) :
    galerkinVelocity d N u₀ 0 = galerkinProjection d N u₀ := by
  exact (congrArg (fun u : GalerkinSpace d N => (u : SolenoidalL2 d))
    (galerkinTrajectory_zero d N u₀)).trans (galerkinInitial_coe u₀)

theorem galerkinVelocity_mem (d N : ℕ) (u₀ : SolenoidalL2 d) (t : ℝ) :
    galerkinVelocity d N u₀ t ∈ galerkinSubspace d N :=
  (galerkinTrajectory d N u₀ t).property

theorem galerkinVelocity_continuous (d N : ℕ) (u₀ : SolenoidalL2 d) :
    Continuous (galerkinVelocity d N u₀) :=
  (galerkinSubspace d N).subtypeL.continuous.comp
    (galerkinTrajectory_continuous d N u₀)

/-- Exact energy equality for this chosen trajectory, at every real time.
-/
theorem galerkinVelocity_energy_eq (d N : ℕ) (u₀ : SolenoidalL2 d) (t : ℝ) :
    kineticEnergy (galerkinVelocity d N u₀ t : VelocityL2 d) =
      kineticEnergy (galerkinProjection d N u₀ : VelocityL2 d) :=
  (galerkinTrajectory_spec d N u₀).2.2.1 t

/-- The same source ceiling holds for every cutoff and every time. -/
theorem galerkinVelocity_energy_le (d N : ℕ) (u₀ : SolenoidalL2 d) (t : ℝ) :
    kineticEnergy (galerkinVelocity d N u₀ t : VelocityL2 d) ≤
      kineticEnergy (u₀ : VelocityL2 d) :=
  (galerkinTrajectory_spec d N u₀).2.2.2 t

theorem galerkinVelocity_norm_le (d N : ℕ) (u₀ : SolenoidalL2 d) (t : ℝ) :
    ‖galerkinVelocity d N u₀ t‖ ≤ ‖u₀‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := galerkinVelocity_energy_le d N u₀ t
  change (1 / 2 : ℝ) * ‖galerkinVelocity d N u₀ t‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖u₀‖ ^ 2 at h
  linarith

/-- The actual smooth spatial representative of the chosen trajectory. -/
def galerkinField (d N : ℕ) (u₀ : SolenoidalL2 d) (t : ℝ)
    (x : Torus d) : SpatialVector d :=
  galerkinRepresentative d N (galerkinTrajectory d N u₀ t) x

/-- Joint continuity is inherited from the representative CLM and the
continuous trajectory, using actual continuous evaluation on the torus. -/
theorem galerkinField_joint_continuous (d N : ℕ) (u₀ : SolenoidalL2 d) :
    Continuous (fun p : ℝ × Torus d => galerkinField d N u₀ p.1 p.2) := by
  have hrep : Continuous (fun t : ℝ =>
      galerkinRepresentative d N (galerkinTrajectory d N u₀ t)) :=
    (galerkinRepresentative d N).continuous.comp
      (galerkinTrajectory_continuous d N u₀)
  have heval : Continuous
      (fun p : C(Torus d, SpatialVector d) × Torus d => p.1 p.2) := continuous_eval
  exact heval.comp ((hrep.comp continuous_fst).prodMk continuous_snd)

/-- Every field slice is the same actual L² velocity class. -/
theorem galerkinField_toLp (d N : ℕ) (u₀ : SolenoidalL2 d) (t : ℝ) :
    continuousFieldL2 (galerkinField d N u₀ t)
      (galerkinRepresentative d N (galerkinTrajectory d N u₀ t)).continuous =
        (galerkinVelocity d N u₀ t : VelocityL2 d) :=
  galerkinRepresentative_toLp (galerkinTrajectory d N u₀ t)

/-- The joint field is an a.e. representative of the actual class on
every time slice; no separate choice of a time-dependent representative is
assumed. This orientation is convenient for moment densities. -/
theorem galerkinField_coeFn_ae (d N : ℕ) (u₀ : SolenoidalL2 d) (t : ℝ) :
    galerkinField d N u₀ t =ᵐ[torusVolume d]
      ((galerkinVelocity d N u₀ t : VelocityL2 d) : Torus d → SpatialVector d) :=
  (galerkinRepresentative_coeFn_ae (galerkinTrajectory d N u₀ t)).symm

/-- The scalar trajectory against an actual H test. -/
def galerkinPairing (d N : ℕ) (u₀ g : SolenoidalL2 d) : C(ℝ, ℝ) :=
  ⟨fun t => ⟪galerkinVelocity d N u₀ t, g⟫_ℝ,
    (galerkinVelocity_continuous d N u₀).inner continuous_const⟩

/-- A bound for the scalar trajectories, uniform in time and cutoff. -/
theorem galerkinPairing_norm_le (d N : ℕ) (u₀ g : SolenoidalL2 d) (t : ℝ) :
    ‖galerkinPairing d N u₀ g t‖ ≤ ‖u₀‖ * ‖g‖ := by
  exact (norm_inner_le_norm (galerkinVelocity d N u₀ t) g).trans
    (mul_le_mul_of_nonneg_right (galerkinVelocity_norm_le d N u₀ t) (norm_nonneg g))

/-- The union of the nested finite Fourier spaces, as an actual real
submodule of H. Every member belongs to some finite cutoff. -/
def galerkinTestSubmodule (d : ℕ) : Submodule ℝ (SolenoidalL2 d) where
  carrier := {g | ∃ M : ℕ, g ∈ galerkinSubspace d M}
  zero_mem' := ⟨0, (galerkinSubspace d 0).zero_mem⟩
  add_mem' := by
    rintro g h ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨max M N, (galerkinSubspace d (max M N)).add_mem
      (galerkinSubspace_mono d (le_max_left M N) hM)
      (galerkinSubspace_mono d (le_max_right M N) hN)⟩
  smul_mem' := by
    rintro c g ⟨N, hN⟩
    exact ⟨N, (galerkinSubspace d N).smul_mem c hN⟩

/-- Density follows from the actual orthogonal projection convergence. -/
theorem galerkinTestSubmodule_dense (d : ℕ) :
    Dense (galerkinTestSubmodule d : Set (SolenoidalL2 d)) := by
  intro u
  exact isClosed_closure.mem_of_tendsto (galerkinProjection_tendsto u)
    (Eventually.of_forall fun N =>
      subset_closure (show galerkinProjection d N u ∈ galerkinTestSubmodule d from
        ⟨N, galerkinProjection_mem N u⟩))

/-- The continuous representative of the actual projected H test. -/
def galerkinProjectedTest (d N : ℕ) (g : SolenoidalL2 d) :
    C(Torus d, SpatialVector d) :=
  galerkinRepresentative d N (galerkinInitial d N g)

theorem galerkinProjectedTest_contDiff_lift (d N : ℕ) (g : SolenoidalL2 d) :
    ContDiff ℝ ∞ (fun x : SpatialVector d =>
      galerkinProjectedTest d N g (torusProjection d x)) :=
  galerkinRepresentative_contDiff_lift (galerkinInitial d N g)

theorem galerkinProjectedTest_toLp (d N : ℕ) (g : SolenoidalL2 d) :
    ContinuousMap.toLp 2 (torusVolume d) ℝ (galerkinProjectedTest d N g) =
      (galerkinProjection d N g : VelocityL2 d) := by
  exact (galerkinRepresentative_toLp (galerkinInitial d N g)).trans
    (congrArg (fun u : SolenoidalL2 d => (u : VelocityL2 d)) (galerkinInitial_coe g))

/-- Once a test belongs to both finite spaces, its projected continuous
fields coincide pointwise, by equality of the actual L² classes. -/
theorem galerkinProjectedTest_eq_of_mem {d M N : ℕ} (g : SolenoidalL2 d)
    (hM : g ∈ galerkinSubspace d M) (hN : g ∈ galerkinSubspace d N) :
    galerkinProjectedTest d M g = galerkinProjectedTest d N g := by
  letI : (torusVolume d).IsOpenPosMeasure := by
    change (Measure.pi (fun _ : Fin d =>
      (volume : Measure (AddCircle (1 : ℝ))))).IsOpenPosMeasure
    infer_instance
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (torusVolume d)
  rw [galerkinProjectedTest_toLp, galerkinProjectedTest_toLp,
    galerkinProjection_eq_self hM, galerkinProjection_eq_self hN]

/-- Every finite-mode test has an operator-norm bound for all its projected
spatial derivatives, uniform in the cutoff and the spatial point. The
infinite tail is exactly constant and the finite prefix is bounded.
-/
theorem galerkinProjectedTest_derivative_uniformly_bounded {d : ℕ}
    (g : SolenoidalL2 d) (hg : g ∈ galerkinTestSubmodule d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (x : Torus d),
      ‖spatialDerivative (galerkinProjectedTest d N g) x‖ ≤ C := by
  classical
  obtain ⟨M, hM⟩ := hg
  have hex (N : ℕ) : ∃ B : ℝ, ∀ x : Torus d,
      ‖spatialDerivative (galerkinProjectedTest d N g) x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Torus d))).exists_bound_of_continuousOn
        (spatialDerivative_continuous _ (galerkinProjectedTest_contDiff_lift d N g)).continuousOn
    exact ⟨B, fun x => hB x (Set.mem_univ x)⟩
  let B : ℕ → ℝ := fun N => (hex N).choose
  have hB (N : ℕ) (x : Torus d) :
      ‖spatialDerivative (galerkinProjectedTest d N g) x‖ ≤ B N :=
    (hex N).choose_spec x
  obtain ⟨C, hC⟩ := (Set.finite_range (fun n : Fin (M + 1) => B n)).bddAbove
  have hprefix (N : ℕ) (hN : N ≤ M) : B N ≤ C :=
    hC ⟨⟨N, Nat.lt_succ_of_le hN⟩, rfl⟩
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  intro N x
  by_cases hN : N ≤ M
  · exact (hB N x).trans ((hprefix N hN).trans (le_max_left C 0))
  · have hMN : M ≤ N := (lt_of_not_ge hN).le
    have hmem : g ∈ galerkinSubspace d N := galerkinSubspace_mono d hMN hM
    rw [galerkinProjectedTest_eq_of_mem g hmem hM]
    exact (hB M x).trans ((hprefix M le_rfl).trans (le_max_left C 0))

/-- The scalar equation for the chosen trajectories, expressed using their
joint field and the actual projected test representative. -/
theorem galerkinPairing_hasDerivAt (d N : ℕ) (u₀ g : SolenoidalL2 d) (t : ℝ) :
    HasDerivAt (galerkinPairing d N u₀ g)
      (∫ x : Torus d, ⟪galerkinField d N u₀ t x,
        spatialDerivative (galerkinProjectedTest d N g) x
          (galerkinField d N u₀ t x)⟫_ℝ ∂torusVolume d) t :=
  galerkin_scalar_pairing_hasDerivAt (galerkinTrajectory d N u₀)
    (galerkinTrajectory_hasDerivAt d N u₀) g t

/-- Each actual finite-mode test has a common time-Lipschitz constant for
the entire Galerkin sequence. This follows from the proved Euler pairing
identity, its actual quadratic integral bound, and the source energy ceiling.
-/
theorem galerkinPairing_uniform_lipschitz {d : ℕ} (u₀ g : SolenoidalL2 d)
    (hg : g ∈ galerkinTestSubmodule d) :
    ∃ L : ℝ≥0, ∀ N : ℕ, LipschitzWith L (galerkinPairing d N u₀ g) := by
  obtain ⟨C, hC0, hC⟩ := galerkinProjectedTest_derivative_uniformly_bounded g hg
  let L : ℝ≥0 := ⟨2 * C * kineticEnergy (u₀ : VelocityL2 d),
    mul_nonneg (mul_nonneg (by norm_num) hC0) (kineticEnergy_nonneg _)⟩
  have hbound (N : ℕ) (t : ℝ) :
      ‖deriv (galerkinPairing d N u₀ g) t‖ ≤ (L : ℝ) := by
    rw [(galerkinPairing_hasDerivAt d N u₀ g t).deriv]
    have heq :
        (∫ x : Torus d, ⟪galerkinField d N u₀ t x,
          spatialDerivative (galerkinProjectedTest d N g) x
            (galerkinField d N u₀ t x)⟫_ℝ ∂torusVolume d) =
        ∫ x : Torus d, ⟪(galerkinVelocity d N u₀ t : VelocityL2 d) x,
          spatialDerivative (galerkinProjectedTest d N g) x
            ((galerkinVelocity d N u₀ t : VelocityL2 d) x)⟫_ℝ ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards [galerkinField_coeFn_ae d N u₀ t] with x hx
      rw [hx]
    rw [heq]
    exact (quadratic_pairing_norm_le_two_mul_energy
      (galerkinVelocity d N u₀ t : VelocityL2 d)
      (spatialDerivative (galerkinProjectedTest d N g))
      (spatialDerivative_continuous _ (galerkinProjectedTest_contDiff_lift d N g)) (hC N)).trans
      (mul_le_mul_of_nonneg_left (galerkinVelocity_energy_le d N u₀ t)
        (mul_nonneg (by norm_num) hC0))
  refine ⟨L, fun N => lipschitzWith_of_nnnorm_deriv_le
    (fun t => (galerkinPairing_hasDerivAt d N u₀ g t).differentiableAt) ?_⟩
  intro t
  exact NNReal.coe_le_coe.mp (hbound N t)

/-- A chosen countable dense sequence consisting entirely of actual
finite-mode elements of H. Subtype separability is inherited from the
proved second countability of H. -/
def galerkinDenseTests (d : ℕ) : ℕ → SolenoidalL2 d :=
  fun n => (TopologicalSpace.denseSeq (galerkinTestSubmodule d) n : SolenoidalL2 d)

theorem galerkinDenseTests_mem (d n : ℕ) :
    galerkinDenseTests d n ∈ galerkinTestSubmodule d :=
  (TopologicalSpace.denseSeq (galerkinTestSubmodule d) n).property

/-- This countable test sequence is norm-dense in the actual H. -/
theorem galerkinDenseTests_denseRange (d : ℕ) : DenseRange (galerkinDenseTests d) :=
  (galerkinTestSubmodule_dense d).denseRange_val.comp
    (TopologicalSpace.denseRange_denseSeq (galerkinTestSubmodule d)) continuous_subtype_val

end AdmissibleEuler

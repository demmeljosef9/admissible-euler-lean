module

public import AdmissibleEuler.EulerRepresentative
public import AdmissibleEuler.ZeroDeficit
public import AdmissibleEuler.VelocityQuadraticMeasure

/-!
# Every admissible Euler solution is a genuine subsolution

The nonuniqueness discussion uses an arbitrary admissible weak solution as
a subsolution with moment `u ⊗ u dx`. Definition 1 encodes the initial datum
only in the weak equation, whereas Definition 2 displays the initial trace.
That trace is derived here using the existing scalar-representative theorem
and uniqueness of a weakly continuous representative. It is not imposed as
an additional hypothesis on the solution.

The velocity moment is a genuine family of finite signed measures. Its
continuous-test pairings are quadratic norm-continuous functions of the L2
velocity, hence a.e. measurable along the weakly continuous path. No joint
pointwise representative or norm continuity in time is assumed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

/-- Weakly continuous Hilbert-valued representatives that agree almost
everywhere on the half-line agree at every time, including its endpoint. -/
theorem WeakPath.eq_on_Ici_of_weak_continuousOn_of_ae_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : ℝ → H} {a : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ H (u t)) (Ici a))
    (hv : ContinuousOn (fun t => toWeakSpace ℝ H (v t)) (Ici a))
    (hae : u =ᵐ[volume.restrict (Ici a)] v) :
    ∀ t ∈ Ici a, u t = v t := by
  intro t ht
  apply ext_inner_left ℝ
  intro z
  apply WeakPath.eq_on_Ici_of_continuousOn_of_ae_eq
    (AllTimeBound.pairings_continuousOn_of_weak_continuousOn hu z)
    (AllTimeBound.pairings_continuousOn_of_weak_continuousOn hv z) _ t ht
  filter_upwards [hae] with s hs
  rw [hs]

/-- The source weak formulation determines the initial trace of every
admissible solution; Definition 1 needs no separate initial-equality field. -/
theorem IsAdmissibleWeakEulerSolution.initial_eq {d : ℕ}
    {u₀ : SolenoidalL2 d} {u : ℝ → SolenoidalL2 d}
    (hu : IsAdmissibleWeakEulerSolution u₀ u) : u 0 = u₀ := by
  let hmem := memLp_weightedTimeVolume_of_bound (fun t => (u t : VelocityL2 d))
    (solenoidal_weak_continuousOn_inclusion hu.weakly_continuous) hu.energy_le
  let U := weightedPathL2 (fun t => (u t : VelocityL2 d)) hmem
  have hUeq : (U : ℝ → VelocityL2 d) =ᵐ[volume.restrict (Ici (0 : ℝ))]
      (fun t => (u t : VelocityL2 d)) :=
    weightedPathL2_coeFn_ae_Ici _ hmem
  have hH : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), U t ∈ solenoidalSubspace d := by
    filter_upwards [hUeq] with t ht
    rw [ht]
    exact (u t).property
  have hEnergy : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      kineticEnergy (U t) ≤ kineticEnergy (u₀ : VelocityL2 d) := by
    filter_upwards [hUeq, ae_restrict_mem measurableSet_Ici] with t ht ht0
    rw [ht]
    exact hu.energy_le t ht0
  have hEquation : ∀ φ : ℝ → Torus d → SpatialVector d, IsDivergenceFreeTest φ →
      ambientEulerResidual (u₀ : VelocityL2 d) (U : ℝ → VelocityL2 d) φ = 0 := by
    intro φ hφ
    rw [ambientEulerResidual_congr_ae (u₀ : VelocityL2 d) hUeq φ,
      ← weakEulerResidual_eq_ambient u₀ u φ]
    exact hu.equation φ hφ
  obtain ⟨v, hv, hv0, hvU⟩ :=
    weightedEuler_exists_admissible_representative u₀ U hH hEnergy hEquation
  have hvu : v =ᵐ[volume.restrict (Ici (0 : ℝ))] u := by
    filter_upwards [hvU.trans hUeq] with t ht
    exact Subtype.ext ht
  have heq := WeakPath.eq_on_Ici_of_weak_continuousOn_of_ae_eq
    hv.weakly_continuous hu.weakly_continuous hvu 0 (le_refl 0)
  exact heq.symm.trans hv0

/-- Continuous scalar tests of the actual tensor-density moment are
a.e. measurable for every weakly continuous L2 path. -/
theorem velocityMoment_weaklyMeasurable_of_weak_continuousOn {d : ℕ}
    (u : ℝ → VelocityL2 d)
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t))
      (Ici (0 : ℝ))) :
    IsWeaklyMeasurableMoment (fun t => velocityMoment (u t)) := by
  intro i j f
  let A : ContinuousOperatorField d :=
    ⟨fun x => f x •
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).smulRight
        (EuclideanSpace.single i (1 : ℝ)),
      f.continuous.smul continuous_const⟩
  have hpair (w : VelocityL2 d) :
      signedMeasurePairing (velocityMoment w i j) f = quadraticIntegral A w := by
    rw [show velocityMoment w i j =
      (torusVolume d).withDensityᵥ (fun x => w x i * w x j) from rfl,
      signedMeasurePairing_withDensity (velocity_component_mul_integrable w i j)]
    unfold quadraticIntegral
    apply integral_congr_ae
    filter_upwards with x
    change f x * (w x i * w x j) =
      inner ℝ (w x) ((f x •
        (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).smulRight
          (EuclideanSpace.single i (1 : ℝ))) (w x))
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, real_inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    simp [mul_comm, mul_left_comm, mul_assoc]
  have hmeas := quadraticIntegral_aestronglyMeasurable (fun _ : ℝ => A) u
    continuous_const (WeakPath.aestronglyMeasurable_restrict_of_weak_continuousOn
      (μ := volume) measurableSet_Ici hu)
  simpa only [hpair] using hmeas.aemeasurable

/-- An arbitrary admissible weak Euler solution, with its derived exact
initial trace, is a source subsolution with the same initial-energy ceiling
and its actual tensor-density moment. -/
theorem IsAdmissibleWeakEulerSolution.isSubsolution {d : ℕ}
    {u₀ : SolenoidalL2 d} {u : ℝ → SolenoidalL2 d}
    (hu : IsAdmissibleWeakEulerSolution u₀ u) :
    IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) u
      (fun t => velocityMoment (u t : VelocityL2 d)) := by
  refine
    { initial_energy_le := le_refl _
      weakly_continuous := hu.weakly_continuous
      initial_eq := hu.initial_eq
      symmetric := fun t _ i j => velocityMoment_symmetric (u t : VelocityL2 d) i j
      weakly_measurable := velocityMoment_weaklyMeasurable_of_weak_continuousOn
        (fun t => (u t : VelocityL2 d))
        (solenoidal_weak_continuousOn_inclusion hu.weakly_continuous)
      equation := ?_
      positive_defect := ?_
      trace_bound := ?_ }
  · intro φ hφ
    rw [subsolutionResidual_eq_weakEulerResidual_of_moment_ae u₀ u
      (fun t => velocityMoment (u t : VelocityL2 d)) φ hφ.1
      (Filter.Eventually.of_forall fun _ => rfl)]
    exact hu.equation φ hφ
  · filter_upwards with t
    rw [sub_self]
    intro s _hs
    change Matrix.PosSemidef (0 : Matrix (Fin d) (Fin d) ℝ)
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext
      intro i j
      simp
    · intro a
      simp
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [velocityMoment_trace_apply (u t : VelocityL2 d) MeasurableSet.univ,
      Measure.restrict_univ, ← kineticEnergy_eq_integral]
    exact hu.energy_le t ht

end AdmissibleEuler

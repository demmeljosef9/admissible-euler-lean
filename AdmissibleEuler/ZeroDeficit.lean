module

public import AdmissibleEuler.MomentTimeIntegrals
public import AdmissibleEuler.WeightedEnergy
public import AdmissibleEuler.MeasureDensityPairing

/-!
# A zero-deficit subsolution is an Euler solution

The deficit introduced after Definition 2 uses the strictly positive
exponential time weight. If it vanishes, the actual kinetic energy equals
the ceiling almost everywhere. Positivity and the trace bound then force
the genuine measure-valued Reynolds defect to have zero trace and hence
to vanish as a matrix of signed measures.

The density-pairing identity turns the subsolution equation into the
nonlinear Euler equation for the same path and initial datum. When the
ceiling is the initial energy, the existing every-time subsolution bound
gives admissibility. Energy equality is used only almost everywhere;
no equality or norm continuity at exceptional times is asserted.

This handles the zero-deficit situation underlying the stationary branch
of `convex-integration-step`, and gives an exact instance of the measure
defect argument in the final existence proof. It constructs neither a
subsolution nor a limiting path. The current smooth-lift test convention
is retained without adding density or velocity smoothness assumptions.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped BigOperators

/-- At any time when the energy reaches the ceiling, the positive measure
defect and the trace ceiling force the full moment to be exactly the
velocity density measure. Singular parts are excluded by the conclusion,
not by a premise. -/
theorem moment_eq_velocityMoment_of_energy_eq {d : ℕ}
    (u : VelocityL2 d) (V : MatrixSignedMeasure d) {E : ℝ}
    (hdefect : IsPosSemidefMeasure (V - velocityMoment u))
    (htrace : (1 / 2 : ℝ) * (∑ i : Fin d, V i i Set.univ) ≤ E)
    (henergy : kineticEnergy u = E) : V = velocityMoment u := by
  have hnonneg := (hdefect Set.univ MeasurableSet.univ).trace_nonneg
  change 0 ≤ ∑ i : Fin d, (V - velocityMoment u) i i Set.univ at hnonneg
  have htrace_defect :
      (∑ i : Fin d, (V - velocityMoment u) i i Set.univ) =
        (∑ i : Fin d, V i i Set.univ) -
          ∫ x : Torus d, ‖u x‖ ^ 2 ∂torusVolume d := by
    change (∑ i : Fin d, (V i i Set.univ - velocityMoment u i i Set.univ)) = _
    rw [Finset.sum_sub_distrib, velocityMoment_trace_apply u MeasurableSet.univ,
      Measure.restrict_univ]
  have htracezero : (∑ i : Fin d, (V - velocityMoment u) i i Set.univ) = 0 := by
    rw [htrace_defect] at hnonneg ⊢
    have hformula := kineticEnergy_eq_integral u
    linarith
  exact sub_eq_zero.mp
    (posSemidefMeasure_eq_zero_of_trace_eq_zero hdefect htracezero)

/-- Zero weighted deficit forces the moment of an actual subsolution to
equal the velocity tensor measure at almost every nonnegative time. The
same full matrix equality holds simultaneously for all entries. -/
theorem IsSubsolution.moment_eq_velocityMoment_ae_of_energyDeficit_eq_zero {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (hzero : energyDeficit E (fun t => (v t : VelocityL2 d)) = 0) :
    ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      V t = velocityMoment (v t : VelocityL2 d) := by
  have henergy : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      kineticEnergy (v t : VelocityL2 d) = E :=
    (energyDeficit_eq_zero_iff (fun t => (v t : VelocityL2 d))
      (solenoidal_weak_continuousOn_inclusion h.weakly_continuous)
      h.kineticEnergy_le).mp hzero
  filter_upwards [h.positive_defect, h.trace_bound, henergy] with t hp ht he
  exact moment_eq_velocityMoment_of_energy_eq (v t : VelocityL2 d) (V t) hp ht he

/-- Almost-everywhere equality of the moment and the velocity tensor
identifies the exact source residuals. The density pairing and the merge
of the two spatial integrals are justified by actual spatial integrability.
For subsolutions, `IsSubsolution.weakForm_time_integrable` and
`weakEuler_time_integrable` separately provide time integrability. -/
theorem subsolutionResidual_eq_weakEulerResidual_of_moment_ae {d : ℕ}
    (u₀ : SolenoidalL2 d) (v : ℝ → SolenoidalL2 d)
    (V : ℝ → MatrixSignedMeasure d)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ)
    (hmoment : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      V t = velocityMoment (v t : VelocityL2 d)) :
    subsolutionResidual u₀ v V φ hφ = weakEulerResidual u₀ v φ := by
  unfold subsolutionResidual weakEulerResidual
  congr 1
  apply integral_congr_ae
  filter_upwards [hmoment] with t ht
  rw [ht, matrixMeasurePairing_velocityMoment]
  have htime : Continuous (timeDerivative φ t) :=
    (timeDerivative_joint_continuous φ hφ.1).comp
      ((continuous_const : Continuous (fun _ : Torus d => t)).prodMk continuous_id)
  exact (integral_add
    (velocity_inner_continuous_integrable (v t : VelocityL2 d)
      (timeDerivative φ t) htime)
    (velocity_inner_operator_integrable (v t : VelocityL2 d)
      (spatialDerivative (φ t))
      (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))).symm

/-- An actual zero-deficit subsolution satisfies the nonlinear weak Euler
equation for the same solenoidal path and the same initial datum. -/
theorem IsSubsolution.isWeakEulerSolution_of_energyDeficit_eq_zero {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (hzero : energyDeficit E (fun t => (v t : VelocityL2 d)) = 0) :
    IsWeakEulerSolution u₀ v := by
  refine ⟨h.weakly_continuous, ?_⟩
  intro φ hφ
  exact (subsolutionResidual_eq_weakEulerResidual_of_moment_ae u₀ v V φ hφ.1
    (h.moment_eq_velocityMoment_ae_of_energyDeficit_eq_zero hzero)).symm.trans
      (h.equation φ hφ)

/-- With the source ceiling equal to the initial energy, a zero-deficit
subsolution is admissible at every nonnegative time. The every-time bound
comes from weak continuity and positivity, not from changing the path on
an exceptional set. -/
theorem IsSubsolution.isAdmissibleWeakEulerSolution_of_energyDeficit_eq_zero {d : ℕ}
    {u₀ : SolenoidalL2 d} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d}
    (h : IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) v V)
    (hzero : energyDeficit (kineticEnergy (u₀ : VelocityL2 d))
      (fun t => (v t : VelocityL2 d)) = 0) :
    IsAdmissibleWeakEulerSolution u₀ v := by
  exact
    { toIsWeakEulerSolution := h.isWeakEulerSolution_of_energyDeficit_eq_zero hzero
      energy_le := h.kineticEnergy_le }

end AdmissibleEuler

module

public import AdmissibleEuler.GalerkinCommonLimit
public import AdmissibleEuler.GalerkinDefectPositivity
public import AdmissibleEuler.GalerkinLimitEquation

/-!
# Existence of actual measure-valued subsolutions

This assembles every field of source Definition 2 from the same common
Galerkin velocity and polarization limits. The weak equation, signed-moment
positivity and exact trace bound use the same subsequence and moment family.
No additional premise is imposed on the initial solenoidal L² datum.

The first theorem exposes the pointwise Borel measurability of the actual
moment pairings as well as every subsolution field, at every allowed energy
ceiling. The two wrappers retain the original subsolution interfaces. Only
the initial-energy inequality and trace ceiling change with the ceiling. The construction also works in natural dimensions
zero and one, although the paper assumes dimension greater than one.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory
open scoped NNReal

/-- The source Lemma 1 witnesses can be chosen with genuinely Borel
measurable scalar moment pairings on the whole real time line. This retains
the stronger property of the constructed conditional kernels rather than
forgetting it into the generic a.e.-measurability field of IsSubsolution. -/
theorem exists_subsolution_measurable_moment {d : ℕ}
    (u₀ : SolenoidalL2 d) (Ebar : ℝ)
    (hEbar : kineticEnergy (u₀ : VelocityL2 d) ≤ Ebar) :
    ∃ (v : ℝ → SolenoidalL2 d) (V : ℝ → MatrixSignedMeasure d),
      IsSubsolution u₀ Ebar v V ∧
        ∀ (i j : Fin d) (f : C(Torus d, ℝ)),
          Measurable (fun t => signedMeasurePairing (V t i j) f) := by
  obtain ⟨v, η, ν, hη, hv, hvzero, hE, _hscalar, hweak, _hmass, hlim⟩ :=
    exists_common_galerkin_velocity_and_moment_limits u₀
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  refine ⟨v, limitMatrixMoment ν E, ?_, ?_⟩
  · refine
      { initial_energy_le := hEbar
        weakly_continuous := hv.continuousOn
        initial_eq := hvzero
        symmetric := fun t _ i j => limitMatrixMoment_symmetric ν E t i j
        weakly_measurable := limitMatrixMoment_weaklyMeasurable ν E
        equation := fun φ hφ =>
          galerkin_limitMatrixMoment_equation u₀ v η ν hη hv hweak hlim φ hφ
        positive_defect :=
          galerkin_limitMatrixMoment_positive_defect u₀ v η ν hv hE hweak hlim
        trace_bound := ?_ }
    filter_upwards [limitMatrixMoment_trace_bound u₀ η ν hlim] with t ht
    exact ht.trans hEbar
  · exact limitMatrixMoment_pairing_measurable ν E

/-- The actual Galerkin construction supplies all eight fields of the
source subsolution definition at the initial kinetic-energy ceiling. -/
theorem exists_subsolution_initial_energy {d : ℕ} (u₀ : SolenoidalL2 d) :
    ∃ (v : ℝ → SolenoidalL2 d) (V : ℝ → MatrixSignedMeasure d),
      IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) v V := by
  obtain ⟨v, V, h, _hmeas⟩ := exists_subsolution_measurable_moment u₀
    (kineticEnergy (u₀ : VelocityL2 d)) le_rfl
  exact ⟨v, V, h⟩

/-- Source Lemma 1: every solenoidal L² initial datum and every generalized
energy at least its kinetic energy admit an actual measure-valued subsolution.
The prescribed initial trace, original test class, spatially singular moments,
and common a.e. positive-defect and trace conditions are retained. -/
theorem exists_subsolution {d : ℕ} (u₀ : SolenoidalL2 d) (Ebar : ℝ)
    (hEbar : kineticEnergy (u₀ : VelocityL2 d) ≤ Ebar) :
    ∃ (v : ℝ → SolenoidalL2 d) (V : ℝ → MatrixSignedMeasure d),
      IsSubsolution u₀ Ebar v V := by
  obtain ⟨v, V, h⟩ := exists_subsolution_initial_energy u₀
  refine ⟨v, V,
    { initial_energy_le := hEbar
      weakly_continuous := h.weakly_continuous
      initial_eq := h.initial_eq
      symmetric := h.symmetric
      weakly_measurable := h.weakly_measurable
      equation := h.equation
      positive_defect := h.positive_defect
      trace_bound := ?_ }⟩
  filter_upwards [h.trace_bound] with t ht
  exact ht.trans hEbar

end AdmissibleEuler

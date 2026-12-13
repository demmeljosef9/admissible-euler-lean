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

The first theorem constructs a subsolution at the initial kinetic energy.
The second is the full statement of source Lemma 1 (`existence-sub`): any
larger generalized energy is allowed. Only its initial-energy inequality and
trace ceiling change. The construction also works in natural dimensions
zero and one, although the paper assumes dimension greater than one.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory
open scoped NNReal

/-- The actual Galerkin construction supplies all eight fields of the
source subsolution definition at the initial kinetic-energy ceiling. -/
theorem exists_subsolution_initial_energy {d : ℕ} (u₀ : SolenoidalL2 d) :
    ∃ (v : ℝ → SolenoidalL2 d) (V : ℝ → MatrixSignedMeasure d),
      IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) v V := by
  obtain ⟨v, η, ν, hη, hv, hvzero, hE, _hscalar, hweak, _hmass, hlim⟩ :=
    exists_common_galerkin_velocity_and_moment_limits u₀
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  refine ⟨v, limitMatrixMoment ν E, ?_⟩
  exact
    { initial_energy_le := le_rfl
      weakly_continuous := hv.continuousOn
      initial_eq := hvzero
      symmetric := fun t _ i j => limitMatrixMoment_symmetric ν E t i j
      weakly_measurable := limitMatrixMoment_weaklyMeasurable ν E
      equation := fun φ hφ =>
        galerkin_limitMatrixMoment_equation u₀ v η ν hη hv hweak hlim φ hφ
      positive_defect :=
        galerkin_limitMatrixMoment_positive_defect u₀ v η ν hv hE hweak hlim
      trace_bound := limitMatrixMoment_trace_bound u₀ η ν hlim }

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

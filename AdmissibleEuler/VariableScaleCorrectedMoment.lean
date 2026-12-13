module

public import AdmissibleEuler.VariableScaleMomentTrace
public import AdmissibleEuler.VariableScaleVelocityCorrection
public import AdmissibleEuler.TraceNormalization
import Mathlib.Tactic.Linarith

/-!
# The actual corrected and trace-normalized variable-scale moment

The principal signed-measure average and the velocity correction are
combined with their exact source coefficient. The resulting continuous
matrix field has the principal average's spatial trace because the actual
velocity correction has zero integrated trace. Its discrepancy therefore
has the source lower bound slack-hE. The literal isotropic normalization
has trace energy exactly E.

The corrected weak equation and covariance are separate analytic
obligations. The positivity bridge here explicitly requires that covariance
for these same fields and uses the actual proved discrepancy lower bound.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set TraceNormalization
open scoped BigOperators

variable {d : ℕ}

/-- The literal source corrected moment before isotropic normalization. -/
def variableScaleCorrectedMoment (v : ℝ → SolenoidalL2 d)
    (V : ℝ → MatrixSignedMeasure d) (a : ℝ) (h : Ioi (0 : ℝ))
    (t : Ioi a) (x : Torus d) : Matrix (Fin d) (Fin d) ℝ :=
  variableScalePrincipalMoment a h V t x -
    (h : ℝ) • variableScaleVelocityCorrection v a h t x

/-- The same actual corrected field with the source trace normalization. -/
def variableScaleNormalizedMoment (E : ℝ) (v : ℝ → SolenoidalL2 d)
    (V : ℝ → MatrixSignedMeasure d) (a : ℝ) (h : Ioi (0 : ℝ))
    (t : Ioi a) (x : Torus d) : Matrix (Fin d) (Fin d) ℝ :=
  normalizedMoment E (variableScaleCorrectedMoment v V a h t) x

private theorem principalMoment_symmetric
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) (x : Torus d) :
    (variableScalePrincipalMoment a h V t x).transpose =
      variableScalePrincipalMoment a h V t x := by
  ext i j
  change (∫ s in Ici (0 : ℝ), variableScaleMomentTimeWeight a h t s *
      signedMeasurePairing (V s j i) (translatedSpatialKernelMap d (variableScaleMomentRadius a h t) x)) =
    ∫ s in Ici (0 : ℝ), variableScaleMomentTimeWeight a h t s *
      signedMeasurePairing (V s i j) (translatedSpatialKernelMap d (variableScaleMomentRadius a h t) x)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  rw [hV.symmetric s hs j i]

/-- The actual two components give joint continuity of the corrected
moment for the original weak subsolution, including singular source moments. -/
theorem IsSubsolution.variableScaleCorrectedMoment_continuous
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) :
    Continuous (fun p : Ioi a × Torus d => variableScaleCorrectedMoment v V a h p.1 p.2) := by
  exact (hV.variableScalePrincipalMoment_continuous a h).sub
    ((variableScaleVelocityCorrection_joint_continuous v a h
      hV.weakly_continuous hV.kineticEnergy_le).const_smul (h : ℝ))

/-- The same corrected moment is symmetric at every post-activation point. -/
theorem IsSubsolution.variableScaleCorrectedMoment_symmetric
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) (x : Torus d) :
    (variableScaleCorrectedMoment v V a h t x).transpose =
      variableScaleCorrectedMoment v V a h t x := by
  simp only [variableScaleCorrectedMoment, Matrix.transpose_sub, Matrix.transpose_smul,
    principalMoment_symmetric hV, variableScaleVelocityCorrection_symmetric v a h
      hV.weakly_continuous hV.kineticEnergy_le t x]

private theorem correctedMoment_spatial_continuous
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) :
    Continuous (variableScaleCorrectedMoment v V a h t) := by
  have hc := (hV.variableScaleCorrectedMoment_continuous a h).comp
    ((continuous_const : Continuous (fun _ : Torus d => t)).prodMk continuous_id)
  simpa only [Function.comp_def, id_eq] using hc

/-- The actual velocity correction has zero spatial trace, so the
corrected and principal moments have exactly the same integrated trace. -/
theorem IsSubsolution.variableScaleCorrectedMoment_trace_integral
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) :
    (∫ x : Torus d, Matrix.trace (variableScaleCorrectedMoment v V a h t x)
      ∂torusVolume d) =
      ∫ x : Torus d, Matrix.trace (variableScalePrincipalMoment a h V t x) ∂torusVolume d := by
  have hP := hV.variableScalePrincipalMoment_trace_integrable a h t
  have hC := variableScaleVelocityCorrection_trace_integrable v a h t
  simp only [variableScaleCorrectedMoment, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [integral_sub hP (hC.const_mul (h : ℝ)), integral_const_mul,
    variableScaleVelocityCorrection_trace_integral_eq_zero v a h
      hV.weakly_continuous hV.kineticEnergy_le t, mul_zero, sub_zero]

/-- The actual discrepancy has the source lower bound slack-hE, using
the original a.e. tail ceiling and the same principal/correction fields. -/
theorem IsSubsolution.variableScaleCorrectedMoment_discrepancy_ge
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (slack : ℝ)
    (hslack : ∀ᵐ s ∂volume.restrict (Ioi a),
      (1 / 2 : ℝ) * (∑ i : Fin d, V s i i univ) ≤ E - slack) :
    slack - (h : ℝ) * E ≤ traceDiscrepancy E (variableScaleCorrectedMoment v V a h t) := by
  unfold traceDiscrepancy
  rw [hV.variableScaleCorrectedMoment_trace_integral]
  have hb := hV.variableScalePrincipalMoment_trace_le a ha h t slack hslack
  linarith

/-- The literal normalized moment is jointly continuous for t>a. -/
theorem IsSubsolution.variableScaleNormalizedMoment_continuous
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) :
    Continuous (fun p : Ioi a × Torus d => variableScaleNormalizedMoment E v V a h p.1 p.2) := by
  letI : LocallyCompactSpace (Ioi a) := isOpen_Ioi.locallyCompactSpace
  exact normalizedMoment_continuous E (variableScaleCorrectedMoment v V a h)
    (hV.variableScaleCorrectedMoment_continuous a h)

/-- The same normalized moment remains pointwise symmetric. -/
theorem IsSubsolution.variableScaleNormalizedMoment_symmetric
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) (x : Torus d) :
    (variableScaleNormalizedMoment E v V a h t x).transpose =
      variableScaleNormalizedMoment E v V a h t x :=
  normalizedMoment_symmetric E (variableScaleCorrectedMoment v V a h t)
    (hV.variableScaleCorrectedMoment_symmetric a h t) x

/-- The exact trace energy of the actual normalized field is E at every
post-activation time. Positive dimension is the source specialization. -/
theorem IsSubsolution.variableScaleNormalizedMoment_half_trace
    (hd : 0 < d) {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) :
    (1 / 2 : ℝ) * (∫ x : Torus d, Matrix.trace (variableScaleNormalizedMoment E v V a h t x)
      ∂torusVolume d) = E :=
  half_trace_integral_normalizedMoment hd E (variableScaleCorrectedMoment v V a h t)
    (correctedMoment_spatial_continuous hV a h t)

/-- Once the covariance has been proved for these same fields, one
explicit small source scale makes the normalized Reynolds matrix strictly
positive at every point. This does not assume the desired strict positivity. -/
theorem IsSubsolution.variableScaleNormalizedMoment_posDef_of_covariance
    (hd : 0 < d) {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (t : Ioi a) (slack : ℝ)
    (hslack0 : 0 < slack)
    (hslack : ∀ᵐ s ∂volume.restrict (Ioi a),
      (1 / 2 : ℝ) * (∑ i : Fin d, V s i i univ) ≤ E - slack)
    (hsmall : (h : ℝ) < min 1 (slack / (2 * E + (d : ℝ))))
    (w : Torus d → SpatialVector d)
    (hcov : ∀ x, Matrix.PosSemidef (variableScaleCorrectedMoment v V a h t x +
      (h : ℝ) ^ 2 • 1 - Matrix.vecMulVec (w x) (w x))) (x : Torus d) :
    Matrix.PosDef (variableScaleNormalizedMoment E v V a h t x - Matrix.vecMulVec (w x) (w x)) := by
  have hE : 0 ≤ E := (kineticEnergy_nonneg (u₀ : VelocityL2 d)).trans hV.initial_energy_le
  have hgap := scalar_gap_of_small_scale hd hE hslack0 h.property hsmall
    (hV.variableScaleCorrectedMoment_discrepancy_ge a ha h t slack hslack)
  exact normalizedMoment_reynolds_posDef E (variableScaleCorrectedMoment v V a h t) w
    (h : ℝ) x (hcov x) hgap

end AdmissibleEuler

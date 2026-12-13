module

public import AdmissibleEuler.SpatialVelocityCorrection
public import AdmissibleEuler.VariableScaleMoment
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# The actual time-averaged velocity correction

For `r = h (t-a) > 0`, average the existing spatial correction at source
time `t+rτ` against the same normalized time bump. The construction is an
actual Bochner integral in the Banach space of continuous torus matrix
fields. Weak continuity of the original solenoidal path and its energy
ceiling give continuity of the spatially regularized input in that space;
the compact time bump then gives genuine integrability and continuity of
the average throughout the post-activation cylinder.

The specified `max 0` extension is removed from the weighted formula when
`a ≥ 0`. Genuine product integrability justifies Fubini, and the zero
spatial integral of every original spatial correction gives zero spatial
integral for every averaged entry and for the literal matrix trace.

No additional factor `h` is included in this correction. The source
moment is assembled as `principal - h • correction` in a later module.
No joint pointwise representative of the unsmoothed velocity is chosen.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise

variable {d : ℕ}

-- Select the seminormed structure inherited from the existing elementwise
-- matrix norm, as in SmoothLinearWeakEquation, for the Bochner integrals.
local instance correctionMatrixSeminormedAddCommGroup (d : ℕ) :
    SeminormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ)).toSeminormedAddCommGroup

-- Matrix's independently bundled product topology is the same topology
-- used by its elementwise norm. Select the corresponding product instances
-- explicitly when that topology occurs as a parameter of another class.
local instance correctionMatrixContinuousENorm (d : ℕ) :
    ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (ContinuousENorm (Fin d → Fin d → ℝ))

local instance correctionMatrixPseudoMetrizableSpace (d : ℕ) :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

local instance correctionMapNormedAddCommGroup (d : ℕ) :
    NormedAddCommGroup C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (NormedAddCommGroup C(Torus d, Fin d → Fin d → ℝ))

local instance correctionMapContinuousENorm (d : ℕ) :
    ContinuousENorm C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (ContinuousENorm C(Torus d, Fin d → Fin d → ℝ))

local instance correctionMapNormedSpace (d : ℕ) :
    NormedSpace ℝ C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (NormedSpace ℝ C(Torus d, Fin d → Fin d → ℝ))

/-- The spatial correction at the same actual source time and radius as
the principal moment, bundled as a continuous matrix field. -/
def variableScaleVelocityCorrectionSpatialMap (v : ℝ → SolenoidalL2 d) (a : ℝ)
    (h : Ioi (0 : ℝ)) (t : Ioi a) (τ : ℝ) :
    C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
  spatialVelocityCorrectionMap (variableScaleMomentRadius a h t)
    (v (max 0 ((t : ℝ) + variableScaleMomentRadius a h t * τ)) : VelocityL2 d)

/-- The actual continuous-matrix-field-valued time integrand. -/
def variableScaleVelocityCorrectionIntegrand (v : ℝ → SolenoidalL2 d) (a : ℝ)
    (h : Ioi (0 : ℝ)) (t : Ioi a) (τ : ℝ) :
    C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
  smoothingTimeBump.normed volume τ • variableScaleVelocityCorrectionSpatialMap v a h t τ

/-- The actual continuous-map-valued time average. -/
def variableScaleVelocityCorrectionMap (v : ℝ → SolenoidalL2 d) (a : ℝ)
    (h : Ioi (0 : ℝ)) (t : Ioi a) : C(Torus d, Matrix (Fin d) (Fin d) ℝ) :=
  ∫ τ : ℝ, variableScaleVelocityCorrectionIntegrand v a h t τ

/-- The source velocity correction before the external multiplication by
`h` in the corrected moment. -/
def variableScaleVelocityCorrection (v : ℝ → SolenoidalL2 d) (a : ℝ)
    (h : Ioi (0 : ℝ)) (t : Ioi a) (x : Torus d) : Matrix (Fin d) (Fin d) ℝ :=
  variableScaleVelocityCorrectionMap v a h t x

private theorem correction_clamped_source_weak_continuous
    {X : Type*} [TopologicalSpace X] (v : ℝ → SolenoidalL2 d) {s : X → ℝ}
    (hv : ContinuousOn (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)) (Ici (0 : ℝ)))
    (hs : Continuous s) :
    Continuous (fun p => toWeakSpace ℝ (VelocityL2 d) (v (max 0 (s p)) : VelocityL2 d)) := by
  have hc : Continuous (fun p => (⟨max 0 (s p), le_max_left _ _⟩ : Ici (0 : ℝ))) :=
    (continuous_const.max hs).subtype_mk (fun p => le_max_left (0 : ℝ) (s p))
  exact (continuousOn_iff_continuous_restrict.mp
    (solenoidal_weak_continuousOn_inclusion hv)).comp hc

private theorem correction_clamped_source_norm_le
    (v : ℝ → SolenoidalL2 d) {E : ℝ}
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) (s : ℝ) :
    ‖(v (max 0 s) : VelocityL2 d)‖ ≤ Real.sqrt (2 * E) := by
  apply Real.le_sqrt_of_sq_le
  have hb := hE (max 0 s) (le_max_left _ _)
  change (1 / 2 : ℝ) * ‖(v (max 0 s) : VelocityL2 d)‖ ^ 2 ≤ E at hb
  linarith

/-- Actual weak continuity and the source energy ceiling give joint
continuity of the spatial correction in the uniform norm of continuous
matrix fields, despite no strong continuity assumption on the input. -/
theorem variableScaleVelocityCorrectionSpatialMap_joint_continuous
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Continuous (fun p : Ioi a × ℝ => variableScaleVelocityCorrectionSpatialMap v a h p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let time : ((Ioi a × ℝ) × Torus d) → ℝ := fun p =>
    (p.1.1 : ℝ) + variableScaleMomentRadius a h p.1.1 * p.1.2
  have hr : Continuous (fun p : (Ioi a × ℝ) × Torus d =>
      variableScaleMomentRadius a h p.1.1) :=
    (variableScaleMomentRadius_continuous a h).comp (continuous_fst.comp continuous_fst)
  have ht : Continuous time :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).add
      ((continuous_subtype_val.comp hr).mul (continuous_snd.comp continuous_fst))
  change Continuous (fun p : (Ioi a × ℝ) × Torus d =>
    spatialVelocityCorrection (v (max 0 (time p)) : VelocityL2 d)
      (variableScaleMomentRadius a h p.1.1) p.2)
  exact spatialVelocityCorrection_continuous_of_weak_bounded (d := d)
    (fun p : (Ioi a × ℝ) × Torus d => (v (max 0 (time p)) : VelocityL2 d))
    (fun p => variableScaleMomentRadius a h p.1.1) (fun p => p.2)
    (correction_clamped_source_weak_continuous v hv ht) hr continuous_snd
    (Real.sqrt (2 * E)) (fun p => correction_clamped_source_norm_le v hE (time p))

private theorem correction_time_bump_continuous :
    Continuous (smoothingTimeBump.normed (volume : Measure ℝ)) := by
  have hb : ContDiff ℝ ∞ (smoothingTimeBump.normed (volume : Measure ℝ)) :=
    smoothingTimeBump.contDiff_normed
  exact hb.continuous

private theorem correction_time_bump_nonzero_mem {τ : ℝ}
    (hτ : smoothingTimeBump.normed (volume : Measure ℝ) τ ≠ 0) :
    τ ∈ Ioo (0 : ℝ) 1 := by
  have ht := subset_tsupport (smoothingTimeBump.normed (volume : Measure ℝ)) hτ
  rw [smoothingTimeBump.tsupport_normed_eq] at ht
  change dist τ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) at ht
  rw [Real.dist_eq] at ht
  have hb := abs_le.mp ht
  constructor <;> linarith [hb.1, hb.2]

private theorem correction_integrand_joint_continuous
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Continuous (fun p : Ioi a × ℝ => variableScaleVelocityCorrectionIntegrand v a h p.1 p.2) := by
  unfold variableScaleVelocityCorrectionIntegrand
  exact (correction_time_bump_continuous.comp continuous_snd).smul
    (variableScaleVelocityCorrectionSpatialMap_joint_continuous v a h hv hE)

private theorem correctionIntegrand_eq_zero_of_bump
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) (τ : ℝ)
    (hzero : smoothingTimeBump.normed volume τ = 0) :
    variableScaleVelocityCorrectionIntegrand v a h t τ = 0 := by
  apply ContinuousMap.ext
  intro x
  change smoothingTimeBump.normed volume τ •
    variableScaleVelocityCorrectionSpatialMap v a h t τ x = 0
  rw [hzero]
  exact zero_smul ℝ _

/-- The continuous-map-valued source time integrand is genuinely Bochner
integrable, using the actual compact time bump. -/
theorem variableScaleVelocityCorrectionIntegrand_integrable
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) (t : Ioi a) :
    Integrable (variableScaleVelocityCorrectionIntegrand v a h t) (volume : Measure ℝ) := by
  have hp : Continuous (fun τ : ℝ => (t, τ)) := continuous_const.prodMk continuous_id
  have hc0 := (correction_integrand_joint_continuous v a h hv hE).comp hp
  have hc : Continuous (variableScaleVelocityCorrectionIntegrand v a h t) := by
    simpa only [Function.comp_def] using hc0
  have hs : HasCompactSupport (variableScaleVelocityCorrectionIntegrand v a h t) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
    intro τ hτ
    by_contra hn
    have hzero : smoothingTimeBump.normed volume τ = 0 := by
      by_contra hb
      have hm := correction_time_bump_nonzero_mem hb
      exact hn ⟨hm.1.le, hm.2.le⟩
    exact hτ (correctionIntegrand_eq_zero_of_bump v a h t τ hzero)
  exact hc.integrable_of_hasCompactSupport hs

/-- The actual correction average is continuous in the uniform norm on
the compact spatial torus for every post-activation time. -/
theorem variableScaleVelocityCorrectionMap_continuous
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Continuous (variableScaleVelocityCorrectionMap v a h) := by
  letI : LocallyCompactSpace (Ioi a) := isOpen_Ioi.locallyCompactSpace
  have hc : Continuous (fun t : Ioi a =>
      ∫ τ in Icc (0 : ℝ) 1, variableScaleVelocityCorrectionIntegrand v a h t τ) :=
    continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ))
      (correction_integrand_joint_continuous v a h hv hE)
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  have heq : variableScaleVelocityCorrectionMap v a h =
      (fun t : Ioi a => ∫ τ in Icc (0 : ℝ) 1, variableScaleVelocityCorrectionIntegrand v a h t τ) := by
    funext t
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro τ hτ
    have hzero : smoothingTimeBump.normed volume τ = 0 := by
      by_contra hn
      have hm := correction_time_bump_nonzero_mem hn
      exact hτ ⟨hm.1.le, hm.2.le⟩
    exact correctionIntegrand_eq_zero_of_bump v a h t τ hzero
  rw [heq]
  exact hc

/-- The actual correction matrix field is jointly continuous on the full
post-activation cylinder, as required in the source moment construction. -/
theorem variableScaleVelocityCorrection_joint_continuous
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Continuous (fun p : Ioi a × Torus d => variableScaleVelocityCorrection v a h p.1 p.2) := by
  have heval : Continuous
      (fun p : C(Torus d, Matrix (Fin d) (Fin d) ℝ) × Torus d => p.1 p.2) := continuous_eval
  have hp := ((variableScaleVelocityCorrectionMap_continuous v a h hv hE).comp
    continuous_fst).prodMk (continuous_snd : Continuous (fun p : Ioi a × Torus d => p.2))
  have hc := heval.comp hp
  simpa only [Function.comp_def, variableScaleVelocityCorrection] using hc

private def correctionEvalCLM (x : Torus d) :
    C(Torus d, Matrix (Fin d) (Fin d) ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ContinuousMap.evalCLM ℝ x

/-- Evaluation commutes with the genuine Banach-valued time average and
gives the explicit pointwise correction formula. -/
theorem variableScaleVelocityCorrection_eq_time_integral
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (t : Ioi a) (x : Torus d) :
    variableScaleVelocityCorrection v a h t x =
      ∫ τ : ℝ, smoothingTimeBump.normed volume τ •
        spatialVelocityCorrection
          (v (max 0 ((t : ℝ) + variableScaleMomentRadius a h t * τ)) : VelocityL2 d)
          (variableScaleMomentRadius a h t) x := by
  change (∫ τ : ℝ, variableScaleVelocityCorrectionIntegrand v a h t τ) x =
    ∫ τ : ℝ, variableScaleVelocityCorrectionIntegrand v a h t τ x
  exact ContinuousMap.integral_apply
    (variableScaleVelocityCorrectionIntegrand_integrable v a h hv hE t) x

/-- On the source parameter region the clamp disappears from the actual
weighted formula. The original interval `(0,1)` gives exactly the same
correction, with genuine integrability on the full real line. -/
theorem variableScaleVelocityCorrection_source_time_integral
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (t : Ioi a) (x : Torus d) :
    Integrable (fun τ : ℝ => smoothingTimeBump.normed volume τ •
      spatialVelocityCorrection
        (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
        (variableScaleMomentRadius a h t) x) volume ∧
    variableScaleVelocityCorrection v a h t x =
      ∫ τ in Ioo (0 : ℝ) 1, smoothingTimeBump.normed volume τ •
        spatialVelocityCorrection
          (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
          (variableScaleMomentRadius a h t) x := by
  let F : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ => smoothingTimeBump.normed volume τ •
    spatialVelocityCorrection (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
      (variableScaleMomentRadius a h t) x
  let G : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ =>
    variableScaleVelocityCorrectionIntegrand v a h t τ x
  have heq (τ : ℝ) : G τ = F τ := by
    change smoothingTimeBump.normed volume τ • spatialVelocityCorrection
        (v (max 0 ((t : ℝ) + variableScaleMomentRadius a h t * τ)) : VelocityL2 d)
        (variableScaleMomentRadius a h t) x =
      smoothingTimeBump.normed volume τ • spatialVelocityCorrection
        (v ((t : ℝ) + variableScaleMomentRadius a h t * τ) : VelocityL2 d)
        (variableScaleMomentRadius a h t) x
    by_cases hzero : smoothingTimeBump.normed volume τ = 0
    · simp only [hzero, zero_smul]
    · have hτ : 0 < τ := (correction_time_bump_nonzero_mem hzero).1
      have hs : 0 ≤ (t : ℝ) + variableScaleMomentRadius a h t * τ :=
        add_nonneg (ha.trans t.property.le)
          (mul_nonneg (variableScaleMomentRadius a h t).property.le hτ.le)
      simp only [max_eq_right hs]
  have hG : Integrable G (volume : Measure ℝ) := by
    change Integrable (fun τ : ℝ =>
      correctionEvalCLM x (variableScaleVelocityCorrectionIntegrand v a h t τ)) volume
    exact (correctionEvalCLM x).integrable_comp
      (variableScaleVelocityCorrectionIntegrand_integrable v a h hv hE t)
  refine ⟨hG.congr (Eventually.of_forall heq), ?_⟩
  calc
    variableScaleVelocityCorrection v a h t x = ∫ τ : ℝ, G τ :=
      ContinuousMap.integral_apply
        (variableScaleVelocityCorrectionIntegrand_integrable v a h hv hE t) x
    _ = ∫ τ : ℝ, F τ := integral_congr_ae (Eventually.of_forall heq)
    _ = ∫ τ in Ioo (0 : ℝ) 1, F τ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro τ hτ
      have hzero : smoothingTimeBump.normed volume τ = 0 := by
        by_contra hn
        exact hτ (correction_time_bump_nonzero_mem hn)
      simp only [F, hzero, zero_smul]

/-- Actual time/space product integrability precedes the Fubini step.
The norm of the continuous-map integrand supplies an integrable bound
uniformly over the compact torus. -/
theorem variableScaleVelocityCorrection_prod_integrable
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) (t : Ioi a) :
    Integrable (fun p : ℝ × Torus d => variableScaleVelocityCorrectionIntegrand v a h t p.1 p.2)
      ((volume : Measure ℝ).prod (torusVolume d)) := by
  have hparam : Continuous (fun τ : ℝ => (t, τ)) :=
    continuous_const.prodMk continuous_id
  have htime0 := (correction_integrand_joint_continuous v a h hv hE).comp
    hparam
  have htime : Continuous (variableScaleVelocityCorrectionIntegrand v a h t) := by
    simpa only [Function.comp_def] using htime0
  have heval : Continuous
      (fun p : C(Torus d, Matrix (Fin d) (Fin d) ℝ) × Torus d => p.1 p.2) := continuous_eval
  have hc0 := heval.comp ((htime.comp continuous_fst).prodMk
    (continuous_snd : Continuous (fun p : ℝ × Torus d => p.2)))
  have hc : Continuous
      (fun p : ℝ × Torus d => variableScaleVelocityCorrectionIntegrand v a h t p.1 p.2) := by
    simpa only [Function.comp_def] using hc0
  have hi := variableScaleVelocityCorrectionIntegrand_integrable v a h hv hE t
  exact (hi.norm.comp_fst (torusVolume d)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun p =>
      (variableScaleVelocityCorrectionIntegrand v a h t p.1).norm_coe_le_norm p.2)

private def correctionEntryCLM (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ))

private theorem correction_coordinate_time_integral
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (t : Ioi a) (x : Torus d) (i j : Fin d) :
    variableScaleVelocityCorrection v a h t x i j =
      ∫ τ : ℝ, variableScaleVelocityCorrectionIntegrand v a h t τ x i j := by
  have hi := variableScaleVelocityCorrectionIntegrand_integrable v a h hv hE t
  have heval := ContinuousMap.integral_apply hi x
  have hxi : Integrable
      (fun τ : ℝ => variableScaleVelocityCorrectionIntegrand v a h t τ x) volume := by
    change Integrable (fun τ : ℝ =>
      correctionEvalCLM x (variableScaleVelocityCorrectionIntegrand v a h t τ)) volume
    exact (correctionEvalCLM x).integrable_comp hi
  have hentry := (correctionEntryCLM i j).integral_comp_comm hxi
  calc
    _ = (∫ τ : ℝ, variableScaleVelocityCorrectionIntegrand v a h t τ x) i j :=
      congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) heval
    _ = _ := hentry.symm

/-- Symmetry of the actual spatial correction is preserved by the genuine
time average for every post-activation time and torus point. -/
theorem variableScaleVelocityCorrection_symmetric
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (t : Ioi a) (x : Torus d) :
    (variableScaleVelocityCorrection v a h t x).transpose =
      variableScaleVelocityCorrection v a h t x := by
  ext i j
  change variableScaleVelocityCorrection v a h t x j i =
    variableScaleVelocityCorrection v a h t x i j
  rw [correction_coordinate_time_integral v a h hv hE t x j i,
    correction_coordinate_time_integral v a h hv hE t x i j]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro τ
  have hs := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j)
    (spatialVelocityCorrection_symmetric
      (v (max 0 ((t : ℝ) + variableScaleMomentRadius a h t * τ)) : VelocityL2 d)
      (variableScaleMomentRadius a h t) x)
  change smoothingTimeBump.normed volume τ * spatialVelocityCorrection
      (v (max 0 ((t : ℝ) + variableScaleMomentRadius a h t * τ)) : VelocityL2 d)
      (variableScaleMomentRadius a h t) x j i =
    smoothingTimeBump.normed volume τ * spatialVelocityCorrection
      (v (max 0 ((t : ℝ) + variableScaleMomentRadius a h t * τ)) : VelocityL2 d)
      (variableScaleMomentRadius a h t) x i j
  exact congrArg (fun z : ℝ => smoothingTimeBump.normed volume τ * z) hs

private theorem correction_matrix_integrable (v : ℝ → SolenoidalL2 d) (a : ℝ)
    (h : Ioi (0 : ℝ)) (t : Ioi a) :
    Integrable (variableScaleVelocityCorrection v a h t) (torusVolume d) :=
  integrableOn_univ.mp
    ((variableScaleVelocityCorrectionMap v a h t).continuous.continuousOn.integrableOn_compact
      isCompact_univ)

private theorem spatialCorrection_matrix_integral_eq_zero (u : VelocityL2 d) (r : Ioi (0 : ℝ)) :
    (∫ x : Torus d, spatialVelocityCorrection u r x ∂torusVolume d) = 0 := by
  have hi : Integrable (spatialVelocityCorrection u r) (torusVolume d) :=
    integrableOn_univ.mp
      ((spatialVelocityCorrection_continuous u r).continuousOn.integrableOn_compact isCompact_univ)
  ext i j
  change (∫ x : Torus d, spatialVelocityCorrection u r x ∂torusVolume d) i j = (0 : ℝ)
  have heq := (correctionEntryCLM i j).integral_comp_comm hi
  calc
    _ = ∫ x : Torus d, spatialVelocityCorrection u r x i j ∂torusVolume d := heq.symm
    _ = 0 := spatialVelocityCorrection_coordinate_integral_eq_zero u r i j

private theorem correction_matrix_integral_eq_zero
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) (t : Ioi a) :
    (∫ x : Torus d, variableScaleVelocityCorrection v a h t x ∂torusVolume d) = 0 := by
  have hi := variableScaleVelocityCorrectionIntegrand_integrable v a h hv hE t
  have hprod := variableScaleVelocityCorrection_prod_integrable v a h hv hE t
  have hzero (τ : ℝ) :
      (∫ x : Torus d, variableScaleVelocityCorrectionIntegrand v a h t τ x ∂torusVolume d) = 0 := by
    change (∫ x : Torus d, smoothingTimeBump.normed volume τ • spatialVelocityCorrection
      (v (max 0 ((t : ℝ) + variableScaleMomentRadius a h t * τ)) : VelocityL2 d)
      (variableScaleMomentRadius a h t) x ∂torusVolume d) = 0
    rw [integral_smul, spatialCorrection_matrix_integral_eq_zero, smul_zero]
  change (∫ x : Torus d,
    (∫ τ : ℝ, variableScaleVelocityCorrectionIntegrand v a h t τ) x ∂torusVolume d) =
      (0 : Matrix (Fin d) (Fin d) ℝ)
  calc
    _ = ∫ x : Torus d, (∫ τ : ℝ, variableScaleVelocityCorrectionIntegrand v a h t τ x)
        ∂torusVolume d :=
      integral_congr_ae (Eventually.of_forall fun x => ContinuousMap.integral_apply hi x)
    _ = ∫ τ : ℝ, (∫ x : Torus d,
        variableScaleVelocityCorrectionIntegrand v a h t τ x ∂torusVolume d) :=
      (integral_integral_swap hprod).symm
    _ = 0 := by simp only [hzero, integral_zero]

/-- Every entry of the constructed correction is genuinely spatially
integrable, as an actual continuous function on the compact torus. -/
theorem variableScaleVelocityCorrection_coordinate_integrable
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ))
    (t : Ioi a) (i j : Fin d) :
    Integrable (fun x : Torus d => variableScaleVelocityCorrection v a h t x i j)
      (torusVolume d) :=
  (correctionEntryCLM i j).integrable_comp (correction_matrix_integrable v a h t)

/-- Genuine Fubini preserves the exact zero spatial mass of each actual
correction entry under the source time average. -/
theorem variableScaleVelocityCorrection_coordinate_integral_eq_zero
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (t : Ioi a) (i j : Fin d) :
    (∫ x : Torus d, variableScaleVelocityCorrection v a h t x i j ∂torusVolume d) = 0 := by
  have heq := (correctionEntryCLM i j).integral_comp_comm (correction_matrix_integrable v a h t)
  calc
    _ = correctionEntryCLM i j
        (∫ x : Torus d, variableScaleVelocityCorrection v a h t x ∂torusVolume d) := heq
    _ = 0 := by rw [correction_matrix_integral_eq_zero v a h hv hE t, map_zero]

/-- The literal matrix trace of the actual correction is integrable by
finite summation of its genuine continuous spatial entries. -/
theorem variableScaleVelocityCorrection_trace_integrable
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) :
    Integrable (fun x : Torus d => Matrix.trace (variableScaleVelocityCorrection v a h t x))
      (torusVolume d) := by
  change Integrable (fun x : Torus d => ∑ i : Fin d, variableScaleVelocityCorrection v a h t x i i)
    (torusVolume d)
  exact integrable_finsetSum Finset.univ
    (fun i _ => variableScaleVelocityCorrection_coordinate_integrable v a h t i i)

/-- The actual averaged velocity correction contributes exactly zero to
the spatially integrated trace used to normalize the source moment. -/
theorem variableScaleVelocityCorrection_trace_integral_eq_zero
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) (t : Ioi a) :
    (∫ x : Torus d, Matrix.trace (variableScaleVelocityCorrection v a h t x) ∂torusVolume d) = 0 := by
  change (∫ x : Torus d, ∑ i : Fin d, variableScaleVelocityCorrection v a h t x i i
    ∂torusVolume d) = 0
  rw [integral_finsetSum Finset.univ
    (fun i _ => variableScaleVelocityCorrection_coordinate_integrable v a h t i i)]
  exact Finset.sum_eq_zero (fun i _ =>
    variableScaleVelocityCorrection_coordinate_integral_eq_zero v a h hv hE t i i)

end AdmissibleEuler

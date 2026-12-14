module

public import AdmissibleEuler.SpatialKernelVelocity
public import AdmissibleEuler.VariableScaleVelocity
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# The continuous field representing the actual variable-scale velocity

For `h > 0` and `t > a`, spatial kernel smoothing is applied to the actual
`L²` class at source time `t + h(t-a)τ`, and the result is averaged against
the fixed time bump in the Banach space of continuous torus fields.

The source path is only weakly continuous on nonnegative time and satisfies
the existing every-time energy ceiling. Bounded weak continuity and the
strong continuity of the spatial kernel tests give joint continuity of the
spatially smoothed field. Compactness of the torus upgrades this to
continuity in the uniform norm. The time bump then gives genuine Bochner
integrability and continuity of the continuous-field-valued average.

The continuous-map-to-`L²` embedding commutes with this actual time integral.
The fixed-spatial smoothing identity and Fubini for the already integrable
solenoidal average identify the result with the original
`variableScaleVelocity`, with exactly the same path and parameters.

As in that original construction, a specified `max 0` extension is used
away from the relevant time support. On the source region `a ≥ 0`, it is
removed from the weighted formula. No jointly measurable pointwise
representative of the unsmoothed time path is assumed or chosen.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {d : ℕ}

/-- The source radius with its positivity supplied by the parameter types. -/
def variableScaleVelocityFieldRadius (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) : Ioi (0 : ℝ) :=
  ⟨(h : ℝ) * ((t : ℝ) - a), mul_pos h.property (sub_pos.mpr t.property)⟩

private theorem velocityFieldRadius_continuous (a : ℝ) (h : Ioi (0 : ℝ)) :
    Continuous (variableScaleVelocityFieldRadius a h) := by
  have hr : Continuous (fun t : Ioi a => (h : ℝ) * ((t : ℝ) - a)) :=
    continuous_const.mul (continuous_subtype_val.sub continuous_const)
  unfold variableScaleVelocityFieldRadius
  exact hr.subtype_mk _

/-- One actual spatially smoothed source-time class, bundled as a continuous
field. The negative-time extension agrees with the existing Bochner average. -/
def variableScaleVelocitySpatialMap (v : ℝ → SolenoidalL2 d) (a : ℝ)
    (h : Ioi (0 : ℝ)) (t : Ioi a) (τ : ℝ) : C(Torus d, SpatialVector d) :=
  spatialKernelVelocityMap (variableScaleVelocityFieldRadius a h t)
    (v (max 0 ((t : ℝ) + (h : ℝ) * ((t : ℝ) - a) * τ)) : VelocityL2 d)

/-- The actual continuous-field-valued time integrand. -/
def variableScaleVelocityFieldIntegrand (v : ℝ → SolenoidalL2 d) (a : ℝ)
    (h : Ioi (0 : ℝ)) (t : Ioi a) (τ : ℝ) : C(Torus d, SpatialVector d) :=
  smoothingTimeBump.normed volume τ • variableScaleVelocitySpatialMap v a h t τ

/-- The actual average in the Banach space of continuous spatial fields. -/
def variableScaleVelocityFieldMap (v : ℝ → SolenoidalL2 d) (a : ℝ)
    (h : Ioi (0 : ℝ)) (t : Ioi a) : C(Torus d, SpatialVector d) :=
  ∫ τ : ℝ, variableScaleVelocityFieldIntegrand v a h t τ

/-- The pointwise post-activation velocity field supplied by the actual
continuous-map average. -/
def variableScaleVelocityField (v : ℝ → SolenoidalL2 d) (a : ℝ)
    (h : Ioi (0 : ℝ)) (t : Ioi a) (x : Torus d) : SpatialVector d :=
  variableScaleVelocityFieldMap v a h t x

private theorem clamped_source_weak_continuous
    {X : Type*} [TopologicalSpace X] (v : ℝ → SolenoidalL2 d) {s : X → ℝ}
    (hv : ContinuousOn (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)) (Ici (0 : ℝ)))
    (hs : Continuous s) :
    Continuous (fun p => toWeakSpace ℝ (VelocityL2 d) (v (max 0 (s p)) : VelocityL2 d)) := by
  have hc : Continuous (fun p => (⟨max 0 (s p), le_max_left _ _⟩ : Ici (0 : ℝ))) :=
    (continuous_const.max hs).subtype_mk (fun p => le_max_left (0 : ℝ) (s p))
  exact (continuousOn_iff_continuous_restrict.mp
    (solenoidal_weak_continuousOn_inclusion hv)).comp hc

private theorem clamped_source_norm_le
    (v : ℝ → SolenoidalL2 d) {E : ℝ}
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) (s : ℝ) :
    ‖(v (max 0 s) : VelocityL2 d)‖ ≤ Real.sqrt (2 * E) := by
  apply Real.le_sqrt_of_sq_le
  have hb := hE (max 0 s) (le_max_left _ _)
  change (1 / 2 : ℝ) * ‖(v (max 0 s) : VelocityL2 d)‖ ^ 2 ≤ E at hb
  linarith

/-- Source weak continuity and the energy ceiling give joint continuity
of the actual spatial average in smoothing time and source-time parameter,
with values in the uniform norm on continuous torus fields. -/
theorem variableScaleVelocitySpatialMap_joint_continuous
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Continuous (fun p : Ioi a × ℝ => variableScaleVelocitySpatialMap v a h p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let time : ((Ioi a × ℝ) × Torus d) → ℝ := fun p =>
    (p.1.1 : ℝ) + (h : ℝ) * ((p.1.1 : ℝ) - a) * p.1.2
  have ht : Continuous time := by
    have hc : Continuous (fun p : (Ioi a × ℝ) × Torus d => (p.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    exact hc.add ((continuous_const.mul (hc.sub continuous_const)).mul
      (continuous_snd.comp continuous_fst))
  have hr : Continuous (fun p : (Ioi a × ℝ) × Torus d =>
      variableScaleVelocityFieldRadius a h p.1.1) :=
    (velocityFieldRadius_continuous a h).comp (continuous_fst.comp continuous_fst)
  have hc := spatialKernelVelocity_continuous_of_weak_bounded
    (fun p : (Ioi a × ℝ) × Torus d => (v (max 0 (time p)) : VelocityL2 d))
    (fun p => variableScaleVelocityFieldRadius a h p.1.1) (fun p => p.2)
    (clamped_source_weak_continuous v hv ht) hr continuous_snd
    (Real.sqrt (2 * E)) (fun p => clamped_source_norm_le v hE (time p))
  exact hc

private theorem time_bump_continuous :
    Continuous (smoothingTimeBump.normed (volume : Measure ℝ)) := by
  have h : ContDiff ℝ ∞ (smoothingTimeBump.normed (volume : Measure ℝ)) :=
    smoothingTimeBump.contDiff_normed
  exact h.continuous

private theorem time_bump_nonzero_mem {τ : ℝ}
    (hτ : smoothingTimeBump.normed (volume : Measure ℝ) τ ≠ 0) :
    τ ∈ Ioo (0 : ℝ) 1 := by
  have ht := subset_tsupport (smoothingTimeBump.normed (volume : Measure ℝ)) hτ
  rw [smoothingTimeBump.tsupport_normed_eq] at ht
  change dist τ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) at ht
  rw [Real.dist_eq] at ht
  have hb := abs_le.mp ht
  constructor <;> linarith [hb.1, hb.2]

private theorem variableScaleVelocityFieldIntegrand_joint_continuous
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Continuous (fun p : Ioi a × ℝ => variableScaleVelocityFieldIntegrand v a h p.1 p.2) := by
  unfold variableScaleVelocityFieldIntegrand
  exact (time_bump_continuous.comp continuous_snd).smul
    (variableScaleVelocitySpatialMap_joint_continuous v a h hv hE)

private theorem velocityFieldIntegrand_eq_zero_of_bump
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) (τ : ℝ)
    (hzero : smoothingTimeBump.normed volume τ = 0) :
    variableScaleVelocityFieldIntegrand v a h t τ = 0 := by
  apply ContinuousMap.ext
  intro x
  change smoothingTimeBump.normed volume τ • variableScaleVelocitySpatialMap v a h t τ x = 0
  rw [hzero]
  exact zero_smul ℝ _

/-- The actual continuous-field-valued time average is genuinely Bochner
integrable, from the source hypotheses alone. -/
theorem variableScaleVelocityFieldIntegrand_integrable
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) (t : Ioi a) :
    Integrable (variableScaleVelocityFieldIntegrand v a h t) (volume : Measure ℝ) := by
  have hp : Continuous (fun τ : ℝ => (t, τ)) := continuous_const.prodMk continuous_id
  have hc0 := (variableScaleVelocityFieldIntegrand_joint_continuous v a h hv hE).comp hp
  have hc : Continuous (variableScaleVelocityFieldIntegrand v a h t) := by
    simpa only [Function.comp_def] using hc0
  have hs : HasCompactSupport (variableScaleVelocityFieldIntegrand v a h t) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
    intro τ hτ
    by_contra hn
    have hzero : smoothingTimeBump.normed volume τ = 0 := by
      by_contra hb
      have hm := time_bump_nonzero_mem hb
      exact hn ⟨hm.1.le, hm.2.le⟩
    exact hτ (velocityFieldIntegrand_eq_zero_of_bump v a h t τ hzero)
  exact hc.integrable_of_hasCompactSupport hs

/-- The same average varies continuously in the uniform spatial norm
throughout the post-activation time interval. -/
theorem variableScaleVelocityFieldMap_continuous
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Continuous (variableScaleVelocityFieldMap v a h) := by
  letI : LocallyCompactSpace (Ioi a) := isOpen_Ioi.locallyCompactSpace
  have hc : Continuous (fun t : Ioi a =>
      ∫ τ in Icc (0 : ℝ) 1, variableScaleVelocityFieldIntegrand v a h t τ) :=
    continuous_parametric_integral_of_continuous
      (μ := (volume : Measure ℝ))
      (variableScaleVelocityFieldIntegrand_joint_continuous v a h hv hE)
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  have heq : variableScaleVelocityFieldMap v a h =
      (fun t : Ioi a => ∫ τ in Icc (0 : ℝ) 1, variableScaleVelocityFieldIntegrand v a h t τ) := by
    funext t
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro τ hτ
    have hzero : smoothingTimeBump.normed volume τ = 0 := by
      by_contra hn
      have hm := time_bump_nonzero_mem hn
      exact hτ ⟨hm.1.le, hm.2.le⟩
    exact velocityFieldIntegrand_eq_zero_of_bump v a h t τ hzero
  rw [heq]
  exact hc

/-- The constructed pointwise velocity is jointly continuous on the full
post-activation cylinder, the velocity part of source Lemma 3(b). -/
theorem variableScaleVelocityField_joint_continuous
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) :
    Continuous (fun p : Ioi a × Torus d => variableScaleVelocityField v a h p.1 p.2) := by
  have heval : Continuous (fun p : C(Torus d, SpatialVector d) × Torus d => p.1 p.2) :=
    continuous_eval
  exact heval.comp (((variableScaleVelocityFieldMap_continuous v a h hv hE).comp
    continuous_fst).prodMk continuous_snd)

/-- Evaluation commutes with the genuine continuous-map-valued time
integral, yielding the explicit pointwise kernel formula. -/
theorem variableScaleVelocityField_eq_time_integral
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (t : Ioi a) (x : Torus d) :
    variableScaleVelocityField v a h t x =
      ∫ τ : ℝ, smoothingTimeBump.normed volume τ •
        spatialKernelVelocity
          (v (max 0 ((t : ℝ) + (h : ℝ) * ((t : ℝ) - a) * τ)) : VelocityL2 d)
          (variableScaleVelocityFieldRadius a h t) x := by
  exact ContinuousMap.integral_apply
    (variableScaleVelocityFieldIntegrand_integrable v a h hv hE t) x

/-- The actual continuous representative has exactly the original
solenoidal Bochner average as its ambient `L²` class. Integrability precedes
both the continuous-linear-map interchange and the product Fubini step. -/
theorem continuousFieldL2_variableScaleVelocityField
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) (t : Ioi a) :
    continuousFieldL2 (variableScaleVelocityField v a h t)
        (variableScaleVelocityFieldMap v a h t).continuous =
      (variableScaleVelocity v a (h : ℝ) (t : ℝ) : VelocityL2 d) := by
  let L : SolenoidalL2 d →L[ℝ] VelocityL2 d := (solenoidalSubspace d).subtypeL
  let f : ℝ × SpatialVector d → SolenoidalL2 d :=
    variableScaleVelocityIntegrand v a (h : ℝ) (t : ℝ)
  have hi : Integrable f ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) :=
    variableScaleVelocityIntegrand_integrable v a (h : ℝ) (t : ℝ) hv hE
  have hLi : Integrable (fun p => L (f p))
      ((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) := L.integrable_comp hi
  have ht := variableScaleVelocityFieldIntegrand_integrable v a h hv hE t
  change ContinuousMap.toLp 2 (torusVolume d) ℝ
    (∫ τ : ℝ, variableScaleVelocityFieldIntegrand v a h t τ) = _
  calc
    _ = ∫ τ : ℝ, ContinuousMap.toLp 2 (torusVolume d) ℝ
        (variableScaleVelocityFieldIntegrand v a h t τ) :=
      ((ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).integral_comp_comm ht).symm
    _ = ∫ τ : ℝ, ∫ z : SpatialVector d, L (f (τ, z)) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro τ
      change ContinuousMap.toLp 2 (torusVolume d) ℝ
        (smoothingTimeBump.normed volume τ • variableScaleVelocitySpatialMap v a h t τ) =
          ∫ z : SpatialVector d, L (f (τ, z))
      rw [map_smul]
      change smoothingTimeBump.normed volume τ •
        spatialKernelVelocityL2 (variableScaleVelocityFieldRadius a h t)
          (v (max 0 ((t : ℝ) + (h : ℝ) * ((t : ℝ) - a) * τ)) : VelocityL2 d) = _
      rw [spatialKernelVelocityL2_eq_translationAverage]
      unfold spatialTranslationAverage
      rw [← integral_smul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      change smoothingTimeBump.normed volume τ •
        ((smoothingSpatialBump d).normed volume z •
          torusVelocityTranslation (torusProjection d (((h : ℝ) * ((t : ℝ) - a)) • z))
            (v (max 0 ((t : ℝ) + (h : ℝ) * ((t : ℝ) - a) * τ)) : VelocityL2 d)) =
        (smoothingTimeBump.normed volume τ * (smoothingSpatialBump d).normed volume z) •
          torusVelocityTranslation (torusProjection d (((h : ℝ) * ((t : ℝ) - a)) • z))
            (v (max 0 ((t : ℝ) + (h : ℝ) * ((t : ℝ) - a) * τ)) : VelocityL2 d)
      exact smul_smul _ _ _
    _ = ∫ p, L (f p)
        ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d))) :=
      (integral_prod (fun p => L (f p)) hLi).symm
    _ = L (∫ p, f p ∂((volume : Measure ℝ).prod (volume : Measure (SpatialVector d)))) :=
      L.integral_comp_comm hi
    _ = (variableScaleVelocity v a (h : ℝ) (t : ℝ) : VelocityL2 d) := rfl

/-- The same actual Bochner velocity admits the constructed jointly
continuous field as a spatial representative at every `t > a`. -/
theorem variableScaleVelocity_coeFn_eq_field_ae
    (v : ℝ → SolenoidalL2 d) (a : ℝ) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E) (t : Ioi a) :
    ((variableScaleVelocity v a (h : ℝ) (t : ℝ) : VelocityL2 d) : Torus d → SpatialVector d)
      =ᵐ[torusVolume d] variableScaleVelocityField v a h t := by
  rw [← continuousFieldL2_variableScaleVelocityField v a h hv hE t]
  exact continuousFieldL2_coeFn_ae (variableScaleVelocityField v a h t)
    (variableScaleVelocityFieldMap v a h t).continuous

/-- On the source parameter region, the clamp disappears from the actual
weighted formula. The original source-time parameter interval `(0,1)`
gives the same pointwise field, with genuine integrability established. -/
theorem variableScaleVelocityField_source_time_integral
    (v : ℝ → SolenoidalL2 d) {a : ℝ} (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) {E : ℝ}
    (hv : ContinuousOn (fun s => toWeakSpace ℝ (SolenoidalL2 d) (v s)) (Ici (0 : ℝ)))
    (hE : ∀ s : ℝ, 0 ≤ s → kineticEnergy (v s : VelocityL2 d) ≤ E)
    (t : Ioi a) (x : Torus d) :
    Integrable (fun τ : ℝ => smoothingTimeBump.normed volume τ •
      spatialKernelVelocity (v ((t : ℝ) + (h : ℝ) * ((t : ℝ) - a) * τ) : VelocityL2 d)
        (variableScaleVelocityFieldRadius a h t) x) volume ∧
    variableScaleVelocityField v a h t x =
      ∫ τ in Ioo (0 : ℝ) 1, smoothingTimeBump.normed volume τ •
        spatialKernelVelocity (v ((t : ℝ) + (h : ℝ) * ((t : ℝ) - a) * τ) : VelocityL2 d)
          (variableScaleVelocityFieldRadius a h t) x := by
  let F : ℝ → SpatialVector d := fun τ => smoothingTimeBump.normed volume τ •
    spatialKernelVelocity (v ((t : ℝ) + (h : ℝ) * ((t : ℝ) - a) * τ) : VelocityL2 d)
      (variableScaleVelocityFieldRadius a h t) x
  let G : ℝ → SpatialVector d := fun τ => smoothingTimeBump.normed volume τ •
    spatialKernelVelocity (v (max 0 ((t : ℝ) + (h : ℝ) * ((t : ℝ) - a) * τ)) : VelocityL2 d)
      (variableScaleVelocityFieldRadius a h t) x
  have heq (τ : ℝ) : G τ = F τ := by
    by_cases hzero : smoothingTimeBump.normed volume τ = 0
    · simp only [F, G, hzero, zero_smul]
    · have hτ : 0 < τ := (time_bump_nonzero_mem hzero).1
      have hs : 0 ≤ (t : ℝ) + (h : ℝ) * ((t : ℝ) - a) * τ :=
        add_nonneg (ha.trans t.property.le)
          (mul_nonneg (mul_nonneg h.property.le (sub_nonneg.mpr t.property.le)) hτ.le)
      simp only [F, G, max_eq_right hs]
  have hG : Integrable G (volume : Measure ℝ) :=
    (ContinuousMap.evalCLM ℝ x).integrable_comp
      (variableScaleVelocityFieldIntegrand_integrable v a h hv hE t)
  have hF : Integrable F (volume : Measure ℝ) := hG.congr (Eventually.of_forall heq)
  refine ⟨hF, ?_⟩
  calc
    variableScaleVelocityField v a h t x = ∫ τ : ℝ, G τ :=
      variableScaleVelocityField_eq_time_integral v a h hv hE t x
    _ = ∫ τ : ℝ, F τ := integral_congr_ae (Eventually.of_forall heq)
    _ = ∫ τ in Ioo (0 : ℝ) 1, F τ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro τ hτ
      have hzero : smoothingTimeBump.normed volume τ = 0 := by
        by_contra hn
        exact hτ (time_bump_nonzero_mem hn)
      simp only [F, hzero, zero_smul]

end AdmissibleEuler

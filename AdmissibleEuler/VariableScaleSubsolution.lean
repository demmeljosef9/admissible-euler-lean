module

public import AdmissibleEuler.VariableScaleCovariance
public import AdmissibleEuler.VariableScaleWeightedCross
public import AdmissibleEuler.SubsolutionRestart
public import AdmissibleEuler.MatrixDensityPositivity
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Tactic.Linarith

/-!
# The actual variable-scale subsolution splice

The velocity is the existing `variableScaleVelocitySplice`. The moment is
the original signed matrix measure through the activation time and the
actual density of `variableScaleNormalizedMoment` afterwards. Joint
continuity of the normalized field gives weak measurability on the open
tail; no continuity across the moment splice is asserted or needed.

The proved source covariance, the actual continuous velocity
representative, and the original small-scale condition give positivity of
the signed Reynolds defect. The tail has trace energy exactly `E`.

The final assembly has one explicit remaining analytic input: the actual
tail weak equation, including genuine integrability, for every original
divergence-free test. The original finite-prefix equation and the same
velocity trace at activation then prove the full source residual. A full
new subsolution, a density identity, or covariance is never assumed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter SmoothLinearWeakEquation MatrixDensityPositivity
open scoped BigOperators Topology

variable {d : ℕ}

/-- Keep the original signed moment through the activation time and use
the given continuous spatial density on the open tail. -/
def matrixDensitySplice (V : ℝ → MatrixSignedMeasure d) (a : ℝ)
    (A : Ioi a → Torus d → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : MatrixSignedMeasure d :=
  if ht : t ≤ a then V t else matrixDensity (A ⟨t, lt_of_not_ge ht⟩)

/-- The literal moment splice for the actual normalized smoothing field. -/
def variableScaleMomentSplice (E : ℝ) (v : ℝ → SolenoidalL2 d)
    (V : ℝ → MatrixSignedMeasure d) (a : ℝ) (h : Ioi (0 : ℝ)) :
    ℝ → MatrixSignedMeasure d :=
  matrixDensitySplice V a (variableScaleNormalizedMoment E v V a h)

/-- The one remaining analytic obligation for the constructed tail. It
uses every original divergence-free test, the actual unspliced Bochner
velocity average, the same actual moment density on `t>a`, and the
original velocity trace at activation. Genuine integrability is included. -/
def HasVariableScaleTailEquation (E : ℝ) (v : ℝ → SolenoidalL2 d)
    (V : ℝ → MatrixSignedMeasure d) (a : ℝ) (h : Ioi (0 : ℝ)) : Prop :=
  ∀ (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ),
    IntegrableOn
      (subsolutionTestIntegrand (variableScaleVelocity v a (h : ℝ))
        (variableScaleMomentSplice E v V a h) φ hφ.1) (Ioi a) ∧
    (∫ t in Ioi a,
      subsolutionTestIntegrand (variableScaleVelocity v a (h : ℝ))
        (variableScaleMomentSplice E v V a h) φ hφ.1 t) +
      subsolutionTestPairing v φ a = 0

/-- The original moment is retained pointwise, including the activation
instant; the moment is not replaced there by a tail density. -/
theorem variableScaleMomentSplice_eq_original (E : ℝ) (v : ℝ → SolenoidalL2 d)
    (V : ℝ → MatrixSignedMeasure d) (a : ℝ) (h : Ioi (0 : ℝ))
    (t : ℝ) (ht : t ≤ a) : variableScaleMomentSplice E v V a h t = V t := by
  simp only [variableScaleMomentSplice, matrixDensitySplice, dif_pos ht]

/-- On the open tail, the actual signed moment is exactly the density of
the same normalized field used in the covariance and trace theorems. -/
theorem variableScaleMomentSplice_eq_density (E : ℝ) (v : ℝ → SolenoidalL2 d)
    (V : ℝ → MatrixSignedMeasure d) (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) :
    variableScaleMomentSplice E v V a h (t : ℝ) =
      matrixDensity (variableScaleNormalizedMoment E v V a h t) := by
  simp only [variableScaleMomentSplice, matrixDensitySplice,
    dif_neg (not_le_of_gt t.property)]

private theorem density_tail_slice_continuous (a : ℝ)
    (A : Ioi a → Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : Continuous (fun p : Ioi a × Torus d => A p.1 p.2)) (t : Ioi a) :
    Continuous (A t) := by
  have hp : Continuous (fun x : Torus d => (t, x)) := continuous_const.prodMk continuous_id
  have hc := hA.comp hp
  simpa only [Function.comp_def] using hc

private theorem density_tail_pairing_continuous (a : ℝ)
    (A : Ioi a → Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : Continuous (fun p : Ioi a × Torus d => A p.1 p.2))
    (i j : Fin d) (f : C(Torus d, ℝ)) :
    Continuous (fun t : Ioi a => signedMeasurePairing (matrixDensity (A t) i j) f) := by
  letI : LocallyCompactSpace (Ioi a) := isOpen_Ioi.locallyCompactSpace
  have hentry (t : Ioi a) : Integrable (fun x : Torus d => A t x i j) (torusVolume d) :=
    continuous_torus_integrable _ ((continuous_apply j).comp
      ((continuous_apply i).comp (density_tail_slice_continuous a A hA t)))
  have hc : Continuous (fun p : Ioi a × Torus d => f p.2 * A p.1 p.2 i j) :=
    (f.continuous.comp continuous_snd).mul
      ((continuous_apply j).comp ((continuous_apply i).comp hA))
  have hi := continuous_parametric_integral_of_continuous (μ := torusVolume d)
    (f := fun t : Ioi a => fun x : Torus d => f x * A t x i j) hc
    (isCompact_univ : IsCompact (univ : Set (Torus d)))
  have heq : (fun t : Ioi a => signedMeasurePairing (matrixDensity (A t) i j) f) =
      (fun t : Ioi a => ∫ x : Torus d, f x * A t x i j ∂torusVolume d) := by
    funext t
    exact signedMeasurePairing_withDensity (hentry t) f
  rw [heq]
  simpa only [setIntegral_univ] using hi

private theorem matrixDensitySplice_weaklyMeasurable
    (V : ℝ → MatrixSignedMeasure d) (hV : IsWeaklyMeasurableMoment V) (a : ℝ)
    (A : Ioi a → Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : Continuous (fun p : Ioi a × Torus d => A p.1 p.2)) :
    IsWeaklyMeasurableMoment (matrixDensitySplice V a A) := by
  intro i j f
  have hpost : Measurable
      (fun t : Ioi a => signedMeasurePairing (matrixDensity (A t) i j) f) :=
    (density_tail_pairing_continuous a A hA i j f).measurable
  have hemb : MeasurableEmbedding ((↑) : Ioi a → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  obtain ⟨g, hg, hgeq⟩ := hemb.exists_measurable_extend hpost (fun _ : ℝ => inferInstance)
  rcases hV i j f with ⟨gV, hgV, heqV⟩
  refine ⟨(Iic a).piecewise gV g, hgV.piecewise measurableSet_Iic hg, ?_⟩
  filter_upwards [heqV] with t ht
  by_cases hta : t ≤ a
  · simp only [matrixDensitySplice, dif_pos hta, piecewise, mem_Iic, if_pos hta]
    exact ht
  · simp only [matrixDensitySplice, dif_neg hta, piecewise, mem_Iic, if_neg hta]
    have he := congr_fun hgeq (⟨t, lt_of_not_ge hta⟩ : Ioi a)
    exact he.symm

private theorem normalized_tail_slice_continuous
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) :
    Continuous (variableScaleNormalizedMoment E v V a h t) :=
  density_tail_slice_continuous a _ (hV.variableScaleNormalizedMoment_continuous a h) t

/-- Pointwise symmetry of the original measures and the actual normalized
tail density gives symmetry of the same spliced signed measures. -/
theorem IsSubsolution.variableScaleMomentSplice_symmetric
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) :
    ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin d,
      variableScaleMomentSplice E v V a h t i j = variableScaleMomentSplice E v V a h t j i := by
  intro t ht i j
  by_cases hta : t ≤ a
  · simpa only [variableScaleMomentSplice_eq_original E v V a h t hta] using
      hV.symmetric t ht i j
  · let tt : Ioi a := ⟨t, lt_of_not_ge hta⟩
    change variableScaleMomentSplice E v V a h (tt : ℝ) i j =
      variableScaleMomentSplice E v V a h (tt : ℝ) j i
    rw [variableScaleMomentSplice_eq_density E v V a h tt]
    exact matrixDensity_symmetric _ (normalized_tail_slice_continuous hV a h tt)
      (hV.variableScaleNormalizedMoment_symmetric a h tt) i j

/-- The original weakly measurable singular prefix and the continuous
normalized tail combine into an actually weakly measurable moment family.
No moment continuity at the activation time is needed. -/
theorem IsSubsolution.variableScaleMomentSplice_weaklyMeasurable
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) :
    IsWeaklyMeasurableMoment (variableScaleMomentSplice E v V a h) :=
  matrixDensitySplice_weaklyMeasurable V hV.weakly_measurable a _
    (hV.variableScaleNormalizedMoment_continuous a h)

/-- Every post-activation signed trace mass has energy exactly `E`, by
the actual matrix-density identity and the proved isotropic normalization. -/
theorem IsSubsolution.variableScaleMomentSplice_tail_half_trace
    (hd : 0 < d) {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) (t : Ioi a) :
    (1 / 2 : ℝ) * (∑ i : Fin d, variableScaleMomentSplice E v V a h (t : ℝ) i i univ) = E := by
  rw [variableScaleMomentSplice_eq_density,
    matrixDensity_trace_apply _ (normalized_tail_slice_continuous hV a h t) MeasurableSet.univ,
    setIntegral_univ]
  exact hV.variableScaleNormalizedMoment_half_trace hd a h t

/-- The original a.e. trace ceiling remains true for the whole spliced
family, with equality at every time strictly after activation. -/
theorem IsSubsolution.variableScaleMomentSplice_trace_bound
    (hd : 0 < d) {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (h : Ioi (0 : ℝ)) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      (1 / 2 : ℝ) * (∑ i : Fin d, variableScaleMomentSplice E v V a h t i i univ) ≤ E := by
  filter_upwards [hV.trace_bound] with t ht
  by_cases hta : t ≤ a
  · simpa only [variableScaleMomentSplice_eq_original E v V a h t hta] using ht
  · exact (hV.variableScaleMomentSplice_tail_half_trace hd a h ⟨t, lt_of_not_ge hta⟩).le

/-- The proved actual covariance and continuous representative give
positive semidefiniteness of the actual signed defect on the new tail.
The old a.e. positive defect is retained on the entire original prefix. -/
theorem IsSubsolution.variableScaleMomentSplice_positive_defect
    (hd : 0 < d) {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (slack : ℝ)
    (hslack0 : 0 < slack)
    (hslack : ∀ᵐ s ∂volume.restrict (Ioi a),
      (1 / 2 : ℝ) * (∑ i : Fin d, V s i i univ) ≤ E - slack)
    (hsmall : (h : ℝ) < min 1 (slack / (2 * E + (d : ℝ)))) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      IsPosSemidefMeasure (variableScaleMomentSplice E v V a h t -
        velocityMoment (variableScaleVelocitySplice v a (h : ℝ) t : VelocityL2 d)) := by
  filter_upwards [hV.positive_defect] with t ht
  by_cases hta : t ≤ a
  · simpa only [variableScaleMomentSplice_eq_original E v V a h t hta,
      variableScaleVelocitySplice, if_pos hta] using ht
  · let tt : Ioi a := ⟨t, lt_of_not_ge hta⟩
    have hrep := variableScaleVelocity_coeFn_eq_field_ae v a h hV.weakly_continuous
      hV.kineticEnergy_le tt
    have hp : IsPosSemidefMeasure
        (matrixDensity (variableScaleNormalizedMoment E v V a h tt) -
          velocityMoment (variableScaleVelocity v a (h : ℝ) (tt : ℝ) : VelocityL2 d)) := by
      apply reynolds_defect_isPosSemidefMeasure
        (variableScaleVelocity v a (h : ℝ) (tt : ℝ) : VelocityL2 d)
        (variableScaleVelocityField v a h tt) (variableScaleVelocityFieldMap v a h tt).continuous
        hrep (variableScaleNormalizedMoment E v V a h tt)
        (normalized_tail_slice_continuous hV a h tt)
      intro x
      exact (hV.variableScaleNormalizedMoment_posDef hd a ha h tt slack
        hslack0 hslack hsmall x).posSemidef
    simpa only [variableScaleMomentSplice, matrixDensitySplice, dif_neg hta,
      variableScaleVelocitySplice, if_neg hta, tt] using hp

/-- The existing velocity splice retains the literal original initial
datum, using the original trace rather than an a.e. representative. -/
theorem IsSubsolution.variableScaleVelocitySplice_initial_eq
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) :
    variableScaleVelocitySplice v a (h : ℝ) 0 = u₀ := by
  simp only [variableScaleVelocitySplice, if_pos ha, hV.initial_eq]

/-- The original prefix equation and the same actual tail equation glue
at the original velocity trace. The full source integrand is genuinely
integrable before its residual is evaluated. Tests may be nonzero at time
zero; their initial contribution is retained explicitly. -/
theorem IsSubsolution.variableScaleSplice_test_equation
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ))
    (htail : HasVariableScaleTailEquation E v V a h)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ) :
    IntegrableOn
      (subsolutionTestIntegrand (variableScaleVelocitySplice v a (h : ℝ))
        (variableScaleMomentSplice E v V a h) φ hφ.1) (Ici (0 : ℝ)) ∧
    subsolutionResidual u₀ (variableScaleVelocitySplice v a (h : ℝ))
      (variableScaleMomentSplice E v V a h) φ hφ.1 = 0 := by
  let F : ℝ → ℝ := subsolutionTestIntegrand (variableScaleVelocitySplice v a (h : ℝ))
    (variableScaleMomentSplice E v V a h) φ hφ.1
  let G : ℝ → ℝ := subsolutionTestIntegrand v V φ hφ.1
  let H : ℝ → ℝ := subsolutionTestIntegrand (variableScaleVelocity v a (h : ℝ))
    (variableScaleMomentSplice E v V a h) φ hφ.1
  have hprefix_val (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) : F t = G t := by
    simp only [F, G, subsolutionTestIntegrand, variableScaleVelocitySplice, if_pos ht.2,
      variableScaleMomentSplice_eq_original E v V a h t ht.2]
  have htail_val (t : ℝ) (ht : t ∈ Ioi a) : F t = H t := by
    simp only [F, H, subsolutionTestIntegrand, variableScaleVelocitySplice,
      if_neg (not_le_of_gt ht)]
  have hpre : IntegrableOn F (Icc (0 : ℝ) a) :=
    ((hV.weakForm_time_integrable φ hφ.1).mono_set (fun _ ht => ht.1)).congr_fun
      (fun t ht => (hprefix_val t ht).symm) measurableSet_Icc
  have hraw : IntegrableOn H (Ioi a) ∧
      (∫ t in Ioi a, H t) + subsolutionTestPairing v φ a = 0 := htail φ hφ
  have hpost : IntegrableOn F (Ioi a) :=
    hraw.1.congr_fun (fun t ht => (htail_val t ht).symm) measurableSet_Ioi
  have hunion : Icc (0 : ℝ) a ∪ Ioi a = Ici (0 : ℝ) := by
    ext t
    constructor
    · rintro (ht | ht)
      · exact ht.1
      · exact ha.trans ht.le
    · intro ht
      by_cases hta : t ≤ a
      · exact Or.inl ⟨ht, hta⟩
      · exact Or.inr (lt_of_not_ge hta)
  have hdis : Disjoint (Icc (0 : ℝ) a) (Ioi a) := by
    apply Set.disjoint_left.mpr
    intro t ht hta
    exact (not_lt_of_ge ht.2) hta
  have hfull : IntegrableOn F (Ici (0 : ℝ)) := by
    rw [← hunion]
    exact hpre.union hpost
  have hsplit : (∫ t in Ici (0 : ℝ), F t) =
      (∫ t in (0 : ℝ)..a, G t) + ∫ t in Ioi a, H t := by
    calc
      _ = (∫ t in Icc (0 : ℝ) a, F t) + ∫ t in Ioi a, F t := by
        rw [← hunion]
        exact setIntegral_union hdis measurableSet_Ioi hpre hpost
      _ = (∫ t in Icc (0 : ℝ) a, G t) + ∫ t in Ioi a, H t := by
        congr 1
        · exact setIntegral_congr_fun measurableSet_Icc hprefix_val
        · exact setIntegral_congr_fun measurableSet_Ioi htail_val
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ha]
  have hprefix : (∫ t in (0 : ℝ)..a, G t) =
      subsolutionTestPairing v φ a - subsolutionTestPairing v φ 0 :=
    hV.prefix_equation φ hφ ha
  have hinit : subsolutionTestPairing v φ 0 =
      ∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d := by
    simp only [subsolutionTestPairing, hV.initial_eq]
  refine ⟨hfull, ?_⟩
  change (∫ t in Ici (0 : ℝ), F t) +
    (∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d) = 0
  rw [hsplit, hprefix, ← hinit]
  linarith [hraw.2]

/-- The actual variable-scale velocity and normalized signed-density
moment form a source subsolution as soon as their actual tail weak
equation has been proved. Every other source field is derived here from
the existing subsolution, the original trace slack, and the original
small-scale condition. In particular no new subsolution or covariance
hypothesis is supplied as an input. -/
theorem IsSubsolution.variableScaleSplice
    (hd : 0 < d) {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (a : ℝ) (ha : 0 ≤ a) (h : Ioi (0 : ℝ)) (slack : ℝ)
    (hslack0 : 0 < slack)
    (hslack : ∀ᵐ s ∂volume.restrict (Ioi a),
      (1 / 2 : ℝ) * (∑ i : Fin d, V s i i univ) ≤ E - slack)
    (hsmall : (h : ℝ) < min 1 (slack / (2 * E + (d : ℝ))))
    (htail : HasVariableScaleTailEquation E v V a h) :
    IsSubsolution u₀ E (variableScaleVelocitySplice v a (h : ℝ))
      (variableScaleMomentSplice E v V a h) := by
  exact
    { initial_energy_le := hV.initial_energy_le
      weakly_continuous := variableScaleVelocitySplice_weak_continuousOn v ha (h : ℝ)
        hV.weakly_continuous hV.kineticEnergy_le
      initial_eq := hV.variableScaleVelocitySplice_initial_eq a ha h
      symmetric := hV.variableScaleMomentSplice_symmetric a h
      weakly_measurable := hV.variableScaleMomentSplice_weaklyMeasurable a h
      equation := fun φ hφ => (hV.variableScaleSplice_test_equation a ha h htail φ hφ).2
      positive_defect := hV.variableScaleMomentSplice_positive_defect hd a ha h slack
        hslack0 hslack hsmall
      trace_bound := hV.variableScaleMomentSplice_trace_bound hd a h }

end AdmissibleEuler

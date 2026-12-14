module

public import AdmissibleEuler.MeasurePositivity
public import AdmissibleEuler.Subsolution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Time integrability of the measure-valued moment term

The weak measurability in Definition 2 tests the moment against fixed
continuous spatial fields. Strong measurability of a varying test extends
this to time-dependent tests: approximate the test by simple functions,
and use continuity of each actual signed-measure pairing to pass to the
pointwise limit. No separability assumption on the dual space of measures
is needed.

The genuine coordinate total variations are bounded by the positive trace
measure. Together with the source trace bound and compactness of the test
path on a finite interval, this proves integrability. The test's time
cutoff makes the remaining tail zero. These analytic facts follow from
the existing subsolution hypotheses and are not extra fields in its
definition. Singular moments remain permitted throughout.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ContinuousLinearMap Filter
open scoped BigOperators

/-- A weakly measurable family of actual continuous linear functionals
can be evaluated measurably on any strongly measurable vector field.
Only the field, not the dual-valued family, needs strong measurability. -/
theorem aemeasurable_clm_apply_of_stronglyMeasurable
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} (L : X → E →L[ℝ] ℝ)
    (hL : ∀ e : E, AEMeasurable (fun x => L x e) μ)
    {f : X → E} (hf : StronglyMeasurable f) :
    AEMeasurable (fun x => L x (f x)) μ := by
  classical
  induction f, hf using StronglyMeasurable.induction' with
  | const c => exact hL c
  | @pcw f g s hf hg hs ihf ihg =>
    rcases ihf with ⟨f', hf', hff'⟩
    rcases ihg with ⟨g', hg', hgg'⟩
    refine ⟨s.piecewise f' g', hf'.piecewise hs hg', ?_⟩
    filter_upwards [hff', hgg'] with x hfx hgx
    by_cases hx : x ∈ s <;> simp [Set.piecewise, hx, hfx, hgx]
  | @lim f g hf hg ih hlim =>
    apply aemeasurable_of_tendsto_metrizable_ae atTop ih
    exact Eventually.of_forall fun x =>
      ((L x).continuous.tendsto (g x)).comp (hlim x)

/-- Componentwise weak moment measurability extends to strongly measurable
paths of continuous matrix tests, by a finite sum of scalar pairings. -/
theorem IsWeaklyMeasurableMoment.matrixMeasurePairing_time {d : ℕ}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsWeaklyMeasurableMoment V)
    (A : ℝ → MatrixTestField d)
    (hA : ∀ i j : Fin d, StronglyMeasurable (fun t => A t i j)) :
    AEMeasurable (fun t => AdmissibleEuler.matrixMeasurePairing (V t) (A t))
      (volume.restrict (Set.Ici (0 : ℝ))) := by
  unfold AdmissibleEuler.matrixMeasurePairing
  apply Finset.aemeasurable_fun_sum
  intro i _
  apply Finset.aemeasurable_fun_sum
  intro j _
  exact aemeasurable_clm_apply_of_stronglyMeasurable
    (fun t => signedMeasurePairing (V t i j)) (fun f => hV i j f) (hA i j)

/-- The actual signed-measure integral is bounded by the uniform norm of
the test times the total variation mass. -/
theorem signedMeasurePairing_norm_le {d : ℕ} (ν : SignedMeasure (Torus d))
    (f : C(Torus d, ℝ)) :
    ‖signedMeasurePairing ν f‖ ≤ ‖f‖ * ν.variation.real Set.univ := by
  change ‖∫ᵛ x, f x ∂•ν‖ ≤ _
  simpa only [ContinuousLinearMap.opNorm_lsmul, mul_one] using
    (VectorMeasure.norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun x => f.norm_coe_le_norm x) :
      ‖∫ᵛ x, f x ∂•ν‖ ≤
        ‖f‖ * ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * ν.variation.real Set.univ)

/-- A continuous matrix test path pairs integrably with a weakly measurable
positive moment on every finite time interval under the source trace bound.
The uniform test bounds are derived from compactness. -/
theorem matrixMeasurePairing_time_integrableOn_Icc {d : ℕ}
    (V : ℝ → MatrixSignedMeasure d) (A : ℝ → MatrixTestField d)
    (hV : IsWeaklyMeasurableMoment V)
    (hA : ∀ i j : Fin d, Continuous (fun t => A t i j)) (T E : ℝ)
    (hpos : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), IsPosSemidefMeasure (V t))
    (htrace : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      (1 / 2 : ℝ) * (∑ k : Fin d, V t k k Set.univ) ≤ E) :
    IntegrableOn (fun t => matrixMeasurePairing (V t) (A t))
      (Set.Icc (0 : ℝ) T) := by
  have hrestrict : (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) T) ≤
      volume.restrict (Set.Ici (0 : ℝ)) :=
    Measure.restrict_mono (fun _ ht => ht.1) le_rfl
  have hposI : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      IsPosSemidefMeasure (V t) := hpos.filter_mono (ae_mono hrestrict)
  have htraceI : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      (1 / 2 : ℝ) * (∑ k : Fin d, V t k k Set.univ) ≤ E :=
    htrace.filter_mono (ae_mono hrestrict)
  unfold matrixMeasurePairing
  apply integrable_finsetSum Finset.univ
  intro i _
  apply integrable_finsetSum Finset.univ
  intro j _
  obtain ⟨D, hD⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).exists_bound_of_continuousOn
      (hA i j).continuousOn
  have hmeas : AEMeasurable (fun t => signedMeasurePairing (V t i j) (A t i j))
      (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    (aemeasurable_clm_apply_of_stronglyMeasurable
      (fun t => signedMeasurePairing (V t i j)) (fun f => hV i j f)
      (hA i j).stronglyMeasurable).mono_measure hrestrict
  have hconst : IntegrableOn (fun _ : ℝ => max D 0 * max (2 * E) 0)
      (Set.Icc (0 : ℝ) T) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  refine Integrable.mono' hconst hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hposI, htraceI] with t ht hp htr
  have hvar : (V t i j).variation.real Set.univ ≤ max (2 * E) 0 := by
    calc
      (V t i j).variation.real Set.univ ≤ ∑ k : Fin d, V t k k Set.univ :=
        posSemidefMeasure_entry_variation_real_le_trace hp i j MeasurableSet.univ
      _ ≤ 2 * E := by linarith
      _ ≤ max (2 * E) 0 := le_max_left _ _
  calc
    ‖signedMeasurePairing (V t i j) (A t i j)‖ ≤
        ‖A t i j‖ * (V t i j).variation.real Set.univ :=
      signedMeasurePairing_norm_le _ _
    _ ≤ max D 0 * max (2 * E) 0 :=
      mul_le_mul ((hD t ht).trans (le_max_left D 0)) hvar
        measureReal_nonneg (le_max_right D 0)

/-- If the continuous matrix test vanishes after a finite time, the moment
pairing is integrable over the whole source half-line. -/
theorem matrixMeasurePairing_time_integrableOn_Ici {d : ℕ}
    (V : ℝ → MatrixSignedMeasure d) (A : ℝ → MatrixTestField d)
    (hV : IsWeaklyMeasurableMoment V)
    (hA : ∀ i j : Fin d, Continuous (fun t => A t i j)) (T E : ℝ)
    (hpos : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), IsPosSemidefMeasure (V t))
    (htrace : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      (1 / 2 : ℝ) * (∑ k : Fin d, V t k k Set.univ) ≤ E)
    (hzero : ∀ t : ℝ, T ≤ t → A t = 0) :
    IntegrableOn (fun t => matrixMeasurePairing (V t) (A t))
      (Set.Ici (0 : ℝ)) := by
  let f : ℝ → ℝ := fun t => matrixMeasurePairing (V t) (A t)
  have hfinite : IntegrableOn f (Set.Icc (0 : ℝ) T) :=
    matrixMeasurePairing_time_integrableOn_Icc V A hV hA T E hpos htrace
  have htail : IntegrableOn f (Set.Ioi T) := by
    refine IntegrableOn.congr_fun (f := fun _ : ℝ => (0 : ℝ))
      integrableOn_zero ?_ measurableSet_Ioi
    intro t ht
    simp [f, matrixMeasurePairing, hzero t (le_of_lt ht)]
  apply (hfinite.union htail).mono_set
  intro t ht
  by_cases htT : t ≤ T
  · exact Or.inl ⟨ht, htT⟩
  · exact Or.inr (lt_of_not_ge htT)

/-- Joint continuity of the descended spatial derivative gives continuity
of every scalar derivative-entry path in the uniform-norm test space. -/
theorem spatialDerivative_testField_time_continuous {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ)
    (i j : Fin d) :
    Continuous (fun t => operatorTestField (spatialDerivative (φ t))
      (spatialDerivative_continuous (φ t) (hφ.contDiff_space t)) i j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × Torus d =>
    inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (spatialDerivative (φ p.1) p.2 (EuclideanSpace.single j (1 : ℝ))))
  exact continuous_const.inner
    ((spatialDerivative_joint_continuous φ hφ).clm_apply continuous_const)

/-- The source moment contraction with a smooth time-dependent test is
a.e. measurable. Weak measurability against fixed continuous tests alone
is enough; the dual-valued path is not assumed strongly measurable. -/
theorem moment_spatialDerivative_time_aemeasurable {d : ℕ}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsWeaklyMeasurableMoment V)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) :
    AEMeasurable (fun t => matrixMeasurePairing (V t)
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.contDiff_space t))))
      (volume.restrict (Set.Ici (0 : ℝ))) := by
  exact hV.matrixMeasurePairing_time _ fun i j =>
    (spatialDerivative_testField_time_continuous φ hφ i j).stronglyMeasurable

/-- Positivity and the source trace bound imply time integrability of the
actual moment term for each smooth compact-time test. The support and
uniform spatial-test bounds are derived from the test conditions. -/
theorem moment_spatialDerivative_time_integrable {d : ℕ}
    (V : ℝ → MatrixSignedMeasure d) (φ : ℝ → Torus d → SpatialVector d)
    (hV : IsWeaklyMeasurableMoment V) (hφ : IsSmoothVectorTest φ) (E : ℝ)
    (hpos : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), IsPosSemidefMeasure (V t))
    (htrace : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      (1 / 2 : ℝ) * (∑ k : Fin d, V t k k Set.univ) ≤ E) :
    IntegrableOn (fun t => matrixMeasurePairing (V t)
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))))
      (Set.Ici (0 : ℝ)) := by
  obtain ⟨T, _hT, hzero⟩ := hφ.2.spatialDerivative
  refine matrixMeasurePairing_time_integrableOn_Ici V _ hV
    (fun i j => spatialDerivative_testField_time_continuous φ hφ.1 i j)
    T E hpos htrace ?_
  intro t ht
  funext i j
  apply ContinuousMap.ext
  intro x
  have hzeroAt : spatialDerivative (φ t) x =
      (0 : SpatialVector d →L[ℝ] SpatialVector d) := hzero t ht x
  rw [operatorTestField_apply, hzeroAt]
  simp

/-- The exact positive-defect and trace assumptions of Definition 2 imply
the moment term is time-integrable. Neither the velocity PDE nor weak
velocity continuity is needed for this particular implication. -/
theorem moment_time_integrable_of_posSemidef_defect {d : ℕ}
    (u : ℝ → VelocityL2 d) (V : ℝ → MatrixSignedMeasure d)
    (φ : ℝ → Torus d → SpatialVector d)
    (hV : IsWeaklyMeasurableMoment V) (hφ : IsSmoothVectorTest φ) (E : ℝ)
    (hdefect : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      IsPosSemidefMeasure (V t - velocityMoment (u t)))
    (htrace : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      (1 / 2 : ℝ) * (∑ k : Fin d, V t k k Set.univ) ≤ E) :
    IntegrableOn (fun t => matrixMeasurePairing (V t)
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))))
      (Set.Ici (0 : ℝ)) := by
  apply moment_spatialDerivative_time_integrable V φ hV hφ E ?_ htrace
  filter_upwards [hdefect] with t ht
  exact isPosSemidefMeasure_of_defect (u t) (V t) ht

/-- Every actual subsolution has a genuinely time-integrable moment term
for each source smooth test. No integrability field is added to the
subsolution definition. -/
theorem IsSubsolution.moment_time_integrable {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    IntegrableOn (fun t => matrixMeasurePairing (V t)
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))))
      (Set.Ici (0 : ℝ)) := by
  exact moment_time_integrable_of_posSemidef_defect
    (fun t => (v t : VelocityL2 d)) V φ h.weakly_measurable hφ E
    h.positive_defect h.trace_bound

/-- Both terms in the actual subsolution weak-form time integral are
integrable from the source hypotheses. The initial spatial term is covered
separately by `euler_initial_integrable`. -/
theorem IsSubsolution.weakForm_time_integrable {d : ℕ}
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (h : IsSubsolution u₀ E v V)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    IntegrableOn (fun t =>
      (∫ x : Torus d, inner ℝ ((v t : VelocityL2 d) x)
        (timeDerivative φ t x) ∂torusVolume d) +
      matrixMeasurePairing (V t)
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))))
      (Set.Ici (0 : ℝ)) := by
  exact (euler_linear_time_integrable (fun t => (v t : VelocityL2 d)) φ
    (solenoidal_weak_continuousOn_inclusion h.weakly_continuous) hφ).add
    (h.moment_time_integrable φ hφ)

end AdmissibleEuler

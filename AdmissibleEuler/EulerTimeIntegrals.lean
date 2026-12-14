module

public import AdmissibleEuler.QuadraticForm
public import AdmissibleEuler.SmoothTests
public import AdmissibleEuler.SolenoidalTopology
public import AdmissibleEuler.WeakPath

/-!
# Time integrability of the Euler weak-form terms

For an actual weakly continuous torus `L²` path and a smooth test with an
upper time cutoff, both spatial-integral terms in Definition 1 are
integrable over nonnegative time. The velocity's local norm bounds and
strong measurability are derived from weak continuity. No integrability
or norm-continuity assumption is added to the final statements.

The linear term is a Hilbert pairing against the continuous `L²` path
obtained by currying the test's jointly continuous time derivative. For
the quadratic term, `QuadraticForm` supplies the actual spatial integral
and its norm-topology continuity. Smoothness gives continuity of the
descended spatial derivative, and the test cutoffs make both tails zero.

The initial spatial pairing is also genuinely integrable. These theorems
establish well-definedness of the integrals; they do not assert that the
Euler weak equation holds. Solenoidality of either the velocity or test
is not needed for this analytical step.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter

/-- Joint continuity gives a continuous path in the uniform-norm space of
continuous spatial vector fields. -/
def timeVectorField {d : ℕ} (b : ℝ → Torus d → SpatialVector d)
    (hb : Continuous (fun p : ℝ × Torus d => b p.1 p.2)) :
    C(ℝ, C(Torus d, SpatialVector d)) :=
  (⟨fun p : ℝ × Torus d => b p.1 p.2, hb⟩ :
    C(ℝ × Torus d, SpatialVector d)).curry

/-- The linear spatial integral is time-integrable on a compact interval
for a locally measurable and norm-bounded velocity. The continuous test
field is embedded into actual `L²`, with its bound derived by compactness.
-/
theorem velocity_inner_continuous_time_integrableOn_Icc {d : ℕ}
    (b : ℝ → Torus d → SpatialVector d) (u : ℝ → VelocityL2 d)
    (hb : Continuous (fun p : ℝ × Torus d => b p.1 p.2)) (T C : ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t‖ ≤ C) :
    IntegrableOn
      (fun t => ∫ x : Torus d, inner ℝ (u t x) (b t x) ∂torusVolume d)
      (Set.Icc (0 : ℝ) T) := by
  let v : ℝ → VelocityL2 d := fun t =>
    ContinuousMap.toLp 2 (torusVolume d) ℝ (timeVectorField b hb t)
  have hv : Continuous v :=
    (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
      (timeVectorField b hb).continuous
  have heq : ∀ t : ℝ,
      (∫ x : Torus d, inner ℝ (u t x) (b t x) ∂torusVolume d) =
        inner ℝ (u t) (v t) := by
    intro t
    exact (inner_continuousFieldL2_eq_integral (u t) (timeVectorField b hb t)
      (timeVectorField b hb t).continuous).symm
  obtain ⟨D, hD⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).exists_bound_of_continuousOn
      hv.continuousOn
  have hconst : IntegrableOn (fun _ : ℝ => max C 0 * max D 0)
      (Set.Icc (0 : ℝ) T) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hinner : IntegrableOn (fun t => inner ℝ (u t) (v t))
      (Set.Icc (0 : ℝ) T) := by
    refine Integrable.mono' hconst (hu.inner hv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    calc
      ‖inner ℝ (u t) (v t)‖ ≤ ‖u t‖ * ‖v t‖ := norm_inner_le_norm _ _
      _ ≤ max C 0 * max D 0 :=
        mul_le_mul ((hC t ht).trans (le_max_left C 0))
          ((hD t ht).trans (le_max_left D 0)) (norm_nonneg _) (le_max_right C 0)
  exact hinner.congr_fun (fun t _ht => (heq t).symm) measurableSet_Icc

/-- An upper time cutoff extends the linear spatial-integral result to the
whole nonnegative half-line. Only the finite interval needs velocity bounds
and measurability, since the later integrand is zero. -/
theorem velocity_inner_continuous_time_integrableOn_Ici {d : ℕ}
    (b : ℝ → Torus d → SpatialVector d) (u : ℝ → VelocityL2 d)
    (hb : Continuous (fun p : ℝ × Torus d => b p.1 p.2)) (T C : ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t‖ ≤ C)
    (hzero : ∀ t, T ≤ t → ∀ x : Torus d, b t x = 0) :
    IntegrableOn
      (fun t => ∫ x : Torus d, inner ℝ (u t x) (b t x) ∂torusVolume d)
      (Set.Ici (0 : ℝ)) := by
  let f : ℝ → ℝ := fun t =>
    ∫ x : Torus d, inner ℝ (u t x) (b t x) ∂torusVolume d
  have hfinite : IntegrableOn f (Set.Icc (0 : ℝ) T) :=
    velocity_inner_continuous_time_integrableOn_Icc b u hb T C hu hC
  have htail : IntegrableOn f (Set.Ioi T) := by
    refine IntegrableOn.congr_fun (f := fun _ : ℝ => (0 : ℝ))
      integrableOn_zero ?_ measurableSet_Ioi
    intro t ht
    simp [f, hzero t (le_of_lt ht)]
  apply (hfinite.union htail).mono_set
  intro t ht
  by_cases htT : t ≤ T
  · exact Or.inl ⟨ht, htT⟩
  · exact Or.inr (lt_of_not_ge htT)

/-- Weak continuity of the actual velocity path and the smooth test
conditions suffice for time integrability of the linear Euler term. The
time-derivative cutoff is derived from the test's cutoff. -/
theorem euler_linear_time_integrable {d : ℕ} (u : ℝ → VelocityL2 d)
    (φ : ℝ → Torus d → SpatialVector d)
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t))
      (Set.Ici (0 : ℝ)))
    (hφ : IsSmoothVectorTest φ) :
    IntegrableOn
      (fun t => ∫ x : Torus d, inner ℝ (u t x) (timeDerivative φ t x) ∂torusVolume d)
      (Set.Ici (0 : ℝ)) := by
  obtain ⟨T, _hT, hzero⟩ := hφ.2.timeDerivative
  have huIcc : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t))
      (Set.Icc (0 : ℝ) T) :=
    hu.mono (fun _ ht => ht.1)
  obtain ⟨C, _hC, hbound⟩ :=
    WeakPath.norm_bounded_on_Icc_of_weak_continuousOn huIcc
  exact velocity_inner_continuous_time_integrableOn_Ici (timeDerivative φ) u
    (timeDerivative_joint_continuous φ hφ.1) T C
    (WeakPath.aestronglyMeasurable_restrict_of_weak_continuousOn measurableSet_Icc huIcc)
    hbound hzero

/-- Weak continuity and smooth test conditions also suffice for time
integrability of the quadratic Euler term, with all local analytic inputs
derived rather than added as assumptions. -/
theorem euler_quadratic_time_integrable {d : ℕ} (u : ℝ → VelocityL2 d)
    (φ : ℝ → Torus d → SpatialVector d)
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t))
      (Set.Ici (0 : ℝ)))
    (hφ : IsSmoothVectorTest φ) :
    IntegrableOn
      (fun t => ∫ x : Torus d,
        inner ℝ (u t x) (spatialDerivative (φ t) x (u t x)) ∂torusVolume d)
      (Set.Ici (0 : ℝ)) := by
  obtain ⟨T, _hT, hzero⟩ := hφ.2.spatialDerivative
  have huIcc : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t))
      (Set.Icc (0 : ℝ) T) :=
    hu.mono (fun _ ht => ht.1)
  obtain ⟨C, hC, hbound⟩ :=
    WeakPath.norm_bounded_on_Icc_of_weak_continuousOn huIcc
  refine velocity_inner_operator_time_integrableOn_Ici
    (fun t => spatialDerivative (φ t)) u
    (spatialDerivative_joint_continuous φ hφ.1) T (C ^ 2)
    (WeakPath.aestronglyMeasurable_restrict_of_weak_continuousOn measurableSet_Icc huIcc)
    ?_ hzero
  intro t ht
  exact (sq_le_sq₀ (norm_nonneg (u t)) hC).mpr (hbound t ht)

/-- The source's single spatial integral of the sum is time-integrable.
Exchanging its finite sum and spatial integral is justified by the already
proved spatial integrability of each term. -/
theorem euler_weakForm_time_integrable {d : ℕ} (u : ℝ → VelocityL2 d)
    (φ : ℝ → Torus d → SpatialVector d)
    (hu : ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t))
      (Set.Ici (0 : ℝ)))
    (hφ : IsSmoothVectorTest φ) :
    IntegrableOn
      (fun t => ∫ x : Torus d,
        inner ℝ (u t x) (timeDerivative φ t x) +
          inner ℝ (u t x) (spatialDerivative (φ t) x (u t x)) ∂torusVolume d)
      (Set.Ici (0 : ℝ)) := by
  refine ((euler_linear_time_integrable u φ hu hφ).add
    (euler_quadratic_time_integrable u φ hu hφ)).congr_fun ?_ measurableSet_Ici
  intro t _ht
  have htime : Continuous (timeDerivative φ t) :=
    (timeDerivative_joint_continuous φ hφ.1).comp
      ((continuous_const : Continuous (fun _ : Torus d => t)).prodMk continuous_id)
  exact (integral_add
    (velocity_inner_continuous_integrable (u t) (timeDerivative φ t) htime)
    (velocity_inner_operator_integrable (u t) (spatialDerivative (φ t))
      (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))).symm

/-- The initial-data term in the weak equation is an actual integrable
spatial pairing for every `L²` datum and every smooth test. -/
theorem euler_initial_integrable {d : ℕ} (u₀ : VelocityL2 d)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    Integrable (fun x : Torus d => inner ℝ (u₀ x) (φ 0 x)) (torusVolume d) := by
  exact velocity_inner_continuous_integrable u₀ (φ 0)
    (continuous_of_contDiff_torusLift (φ 0) (hφ.1.contDiff_space 0))

end AdmissibleEuler

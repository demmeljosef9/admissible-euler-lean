module

public import AdmissibleEuler.SpatialIntegrals
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Ring

/-!
# Continuity of the quadratic spatial integral on the velocity space

A continuous field of spatial operators acts on the actual torus `L²` space
by pointwise application. The construction below uses the continuous
Hölder map `L∞ × L² → L²`; hence it supplies a genuine bounded operator and
the required almost-everywhere representative identity.

The spatial quadratic integral is the Hilbert pairing of a velocity with
this operator applied to the same velocity. It is jointly continuous in
the uniform norm of the operator field and the norm of the velocity, and
its absolute size is bounded by the operator-field norm times `‖u‖².

The final theorems use this actual continuity to prove integrability of
the time-dependent quadratic spatial integral on a compact time interval,
and on the nonnegative half-line when the operator field has a time cutoff.
It takes a.e. strong measurability and a local squared-norm bound for the
velocity as explicit inputs. Deriving these from weak continuity is a
separate functional-analysis step; weak continuity of the quadratic
functional itself is neither needed nor asserted.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped ENNReal Topology

-- Select the seminormed structures by projection from the existing normed
-- structures. This keeps the ordinary operator and uniform norms, while
-- avoiding a nested instance-search diamond for operator-valued maps.
local instance spatialOperatorSeminormedAddCommGroup (d : ℕ) :
    SeminormedAddCommGroup (SpatialVector d →L[ℝ] SpatialVector d) :=
  (inferInstance : NormedAddCommGroup
    (SpatialVector d →L[ℝ] SpatialVector d)).toSeminormedAddCommGroup

/-- Continuous operator fields with the uniform norm on the compact torus.
-/
abbrev ContinuousOperatorField (d : ℕ) :=
  C(Torus d, SpatialVector d →L[ℝ] SpatialVector d)

local instance continuousOperatorFieldSeminormedAddCommGroup (d : ℕ) :
    SeminormedAddCommGroup (ContinuousOperatorField d) :=
  (inferInstance : NormedAddCommGroup
    (ContinuousOperatorField d)).toSeminormedAddCommGroup

/-- Pointwise application of a continuous operator field, bundled as a
continuous bilinear map into the actual velocity `L²` space. -/
def operatorFieldL2 (d : ℕ) :
    ContinuousOperatorField d →L[ℝ] VelocityL2 d →L[ℝ] VelocityL2 d :=
  ((ContinuousLinearMap.id ℝ (SpatialVector d →L[ℝ] SpatialVector d)).holderL
    (torusVolume d) ⊤ 2 2).comp
      (ContinuousMap.toLp ⊤ (torusVolume d) ℝ)

/-- The bundled multiplication map has bilinear operator norm at most one.
-/
theorem operatorFieldL2_norm_le (d : ℕ) : ‖operatorFieldL2 d‖ ≤ 1 := by
  let B := ContinuousLinearMap.id ℝ (SpatialVector d →L[ℝ] SpatialVector d)
  let I : ContinuousOperatorField d →L[ℝ]
      Lp (SpatialVector d →L[ℝ] SpatialVector d) ⊤ (torusVolume d) :=
    ContinuousMap.toLp ⊤ (torusVolume d) ℝ
  have hB : ‖B.holderL (torusVolume d) ⊤ 2 2‖ ≤ 1 :=
    (B.norm_holderL_le (μ := torusVolume d) (p := ⊤) (q := 2) (r := 2)).trans
      ContinuousLinearMap.norm_id_le
  have hI : ‖I‖ ≤ 1 := by
    simpa [I] using
      (ContinuousMap.toLp_norm_le (E := SpatialVector d →L[ℝ] SpatialVector d)
        (p := ⊤) (𝕜 := ℝ) (torusVolume d))
  change ‖(B.holderL (torusVolume d) ⊤ 2 2).comp I‖ ≤ 1
  calc
    ‖(B.holderL (torusVolume d) ⊤ 2 2).comp I‖ ≤
        ‖B.holderL (torusVolume d) ⊤ 2 2‖ * ‖I‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul hB hI (norm_nonneg I) zero_le_one
    _ = 1 := one_mul 1

/-- The `L²` action is bounded by the uniform operator-field norm. -/
theorem operatorFieldL2_apply_norm_le {d : ℕ} (A : ContinuousOperatorField d)
    (u : VelocityL2 d) : ‖operatorFieldL2 d A u‖ ≤ ‖A‖ * ‖u‖ := by
  calc
    ‖operatorFieldL2 d A u‖ ≤ ‖operatorFieldL2 d‖ * ‖A‖ * ‖u‖ :=
      (operatorFieldL2 d).le_opNorm₂ A u
    _ ≤ 1 * ‖A‖ * ‖u‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (operatorFieldL2_norm_le d) (norm_nonneg A))
        (norm_nonneg u)
    _ = ‖A‖ * ‖u‖ := by rw [one_mul]

/-- The bundled action agrees almost everywhere with the actual pointwise
operator application. -/
theorem operatorFieldL2_coeFn_ae {d : ℕ} (A : ContinuousOperatorField d)
    (u : VelocityL2 d) :
    (operatorFieldL2 d A u : Torus d → SpatialVector d) =ᵐ[torusVolume d]
      fun x ↦ A x (u x) := by
  let B := ContinuousLinearMap.id ℝ (SpatialVector d →L[ℝ] SpatialVector d)
  let aInf : Lp (SpatialVector d →L[ℝ] SpatialVector d) ⊤ (torusVolume d) :=
    ContinuousMap.toLp ⊤ (torusVolume d) ℝ A
  change (B.holder 2 aInf u : Torus d → SpatialVector d) =ᵐ[torusVolume d]
    fun x ↦ A x (u x)
  filter_upwards [B.coeFn_holder (r := 2) aInf u,
    ContinuousMap.coeFn_toLp (p := ⊤) (μ := torusVolume d) (𝕜 := ℝ) A]
    with x hx hAx
  simpa only [B, aInf, ContinuousLinearMap.id_apply, hAx] using hx

/-- The actual quadratic spatial integral in the Euler weak formulation.
Its integrand's integrability is supplied by `SpatialIntegrals`. -/
def quadraticIntegral {d : ℕ} (A : ContinuousOperatorField d)
    (u : VelocityL2 d) : ℝ :=
  ∫ x : Torus d, inner ℝ (u x) (A x (u x)) ∂torusVolume d

/-- The actual spatial integral equals a Hilbert pairing of genuine `L²`
classes. -/
theorem quadraticIntegral_eq_inner {d : ℕ} (A : ContinuousOperatorField d)
    (u : VelocityL2 d) :
    quadraticIntegral A u = inner ℝ u (operatorFieldL2 d A u) := by
  rw [quadraticIntegral, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [operatorFieldL2_coeFn_ae A u] with x hx
  rw [hx]

/-- Joint norm-topology continuity of the quadratic integral, including
variation of the test operator field in the uniform norm. -/
theorem quadraticIntegral_continuous (d : ℕ) :
    Continuous (fun p : ContinuousOperatorField d × VelocityL2 d ↦
      quadraticIntegral p.1 p.2) := by
  simp_rw [quadraticIntegral_eq_inner]
  exact continuous_snd.inner
    (((operatorFieldL2 d).continuous.comp continuous_fst).clm_apply continuous_snd)

/-- The spatial quadratic integral is bounded by the uniform operator norm
times the squared velocity norm, without a positivity assumption on `A`. -/
theorem quadraticIntegral_norm_le {d : ℕ} (A : ContinuousOperatorField d)
    (u : VelocityL2 d) :
    ‖quadraticIntegral A u‖ ≤ ‖A‖ * ‖u‖ ^ 2 := by
  rw [quadraticIntegral_eq_inner]
  calc
    ‖inner ℝ u (operatorFieldL2 d A u)‖ ≤ ‖u‖ * ‖operatorFieldL2 d A u‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖A‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (operatorFieldL2_apply_norm_le A u) (norm_nonneg u)
    _ = ‖A‖ * ‖u‖ ^ 2 := by ring

set_option diagnostics true in
set_option trace.profiler true in
set_option trace.profiler.threshold 100 in
/-- A continuous operator-field path and an a.e. strongly measurable
velocity path give an a.e. strongly measurable quadratic integral. -/
theorem quadraticIntegral_aestronglyMeasurable {d : ℕ} {μ : Measure ℝ}
    (A : ℝ → ContinuousOperatorField d) (u : ℝ → VelocityL2 d)
    (hA : Continuous A) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t ↦ quadraticIntegral (A t) (u t)) μ := by
  -- Put the continuous operator path inside the scalar function. The
  -- measurable input then consists only of time and the given L² path.
  have harg : Continuous (fun p : ℝ × VelocityL2 d ↦ (A p.1, p.2)) :=
    (hA.comp continuous_fst).prodMk continuous_snd
  have hF : Continuous (fun p : ℝ × VelocityL2 d ↦
      quadraticIntegral (A p.1) p.2) :=
    (quadraticIntegral_continuous d).comp harg
  have hid : AEStronglyMeasurable (fun t : ℝ ↦ t) μ :=
    continuous_id.aestronglyMeasurable
  have hpair : AEStronglyMeasurable (fun t ↦ (t, u t)) μ := hid.prodMk hu
  exact hF.comp_aestronglyMeasurable hpair

/-- The quadratic integral is time-integrable on a compact interval when
the velocity has a measurable `L²` path and a squared-norm bound there.
The operator-field bound is derived from continuity and compactness. -/
theorem quadraticIntegral_integrableOn_Icc {d : ℕ}
    (A : ℝ → ContinuousOperatorField d) (u : ℝ → VelocityL2 d)
    (hA : Continuous A) (T B : ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t‖ ^ 2 ≤ B) :
    IntegrableOn (fun t ↦ quadraticIntegral (A t) (u t)) (Set.Icc (0 : ℝ) T) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).exists_bound_of_continuousOn
      hA.continuousOn
  have hconst : IntegrableOn (fun _ : ℝ ↦ max C 0 * B) (Set.Icc (0 : ℝ) T) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  refine Integrable.mono' hconst (quadraticIntegral_aestronglyMeasurable A u hA hu) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  calc
    ‖quadraticIntegral (A t) (u t)‖ ≤ ‖A t‖ * ‖u t‖ ^ 2 :=
      quadraticIntegral_norm_le (A t) (u t)
    _ ≤ max C 0 * ‖u t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((hC t ht).trans (le_max_left C 0)) (sq_nonneg _)
    _ ≤ max C 0 * B :=
      mul_le_mul_of_nonneg_left (hB t ht) (le_max_right C 0)

/-- A jointly continuous actual field yields a continuous path in the
uniform-norm space of spatial operator fields. -/
def timeOperatorField {d : ℕ}
    (A : ℝ → Torus d → SpatialVector d →L[ℝ] SpatialVector d)
    (hA : Continuous (fun p : ℝ × Torus d ↦ A p.1 p.2)) :
    C(ℝ, ContinuousOperatorField d) :=
  (⟨fun p : ℝ × Torus d ↦ A p.1 p.2, hA⟩ :
    C(ℝ × Torus d, SpatialVector d →L[ℝ] SpatialVector d)).curry

/-- Time integrability of the actual quadratic spatial integral for a
jointly continuous operator field. The uniform-norm path continuity used
above is derived by currying, not imposed as an extra assumption. -/
theorem velocity_inner_operator_time_integrableOn_Icc {d : ℕ}
    (A : ℝ → Torus d → SpatialVector d →L[ℝ] SpatialVector d)
    (u : ℝ → VelocityL2 d)
    (hA : Continuous (fun p : ℝ × Torus d ↦ A p.1 p.2)) (T B : ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t‖ ^ 2 ≤ B) :
    IntegrableOn
      (fun t ↦ ∫ x : Torus d, inner ℝ (u t x) (A t x (u t x)) ∂torusVolume d)
      (Set.Icc (0 : ℝ) T) := by
  exact quadraticIntegral_integrableOn_Icc (timeOperatorField A hA) u
    (timeOperatorField A hA).continuous T B hu hB

/-- An upper time cutoff extends the quadratic-integral result to the
entire nonnegative time axis. Only the velocity on `[0, T]` needs the
measurability and squared-norm bounds, because the later integrand is zero.
-/
theorem velocity_inner_operator_time_integrableOn_Ici {d : ℕ}
    (A : ℝ → Torus d → SpatialVector d →L[ℝ] SpatialVector d)
    (u : ℝ → VelocityL2 d)
    (hA : Continuous (fun p : ℝ × Torus d ↦ A p.1 p.2)) (T B : ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t‖ ^ 2 ≤ B)
    (hzero : ∀ t, T ≤ t → ∀ x : Torus d, A t x = 0) :
    IntegrableOn
      (fun t ↦ ∫ x : Torus d, inner ℝ (u t x) (A t x (u t x)) ∂torusVolume d)
      (Set.Ici (0 : ℝ)) := by
  let f : ℝ → ℝ := fun t ↦
    ∫ x : Torus d, inner ℝ (u t x) (A t x (u t x)) ∂torusVolume d
  have hfinite : IntegrableOn f (Set.Icc (0 : ℝ) T) :=
    velocity_inner_operator_time_integrableOn_Icc A u hA T B hu hB
  have htail : IntegrableOn f (Set.Ioi T) := by
    refine IntegrableOn.congr_fun (f := fun _ : ℝ ↦ (0 : ℝ))
      integrableOn_zero ?_ measurableSet_Ioi
    intro t ht
    simp [f, hzero t (le_of_lt ht)]
  apply (hfinite.union htail).mono_set
  intro t ht
  by_cases htT : t ≤ T
  · exact Or.inl ⟨ht, htT⟩
  · exact Or.inr (lt_of_not_ge htT)

end AdmissibleEuler

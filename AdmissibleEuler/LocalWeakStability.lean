module

public import AdmissibleEuler.WeightedLocal
public import AdmissibleEuler.LpOperator
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Strong weighted convergence and the actual weak Euler integrals

On each finite time interval the continuous spatial test fields give actual
bounded operators on spatial L². The corresponding linear and quadratic
integrals are continuous on ordinary local L², and hence on the weighted
space through its proved continuous restriction map. The source time cutoff
then gives continuity of the complete distributional Euler residual.

The residual is defined for ambient velocity paths here, because a weighted
limit does not yet have a chosen weakly continuous solenoidal representative.
The equation and initial term are exactly the ones in Definition 1; an explicit
bridge identifies the two residuals for solenoidal paths. No continuity of the
limit path or Euler equation is assumed in the stability theorems.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Continuity supplies an actual essential bound on every finite interval.
The bound is derived from compactness, including the empty-interval case. -/
theorem continuous_memLp_top_Icc {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (hf : Continuous f) (T : ℝ) :
    MemLp f ⊤ (volume.restrict (Icc (0 : ℝ) T)) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn hf.continuousOn
  apply memLp_top_of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hC t ht

/-- A continuous spatial vector test gives an integrable linear test term
for every actual local L² path. -/
theorem local_linear_test_integrable {d : ℕ}
    (b : ℝ → Torus d → SpatialVector d)
    (hb : Continuous (fun p : ℝ × Torus d => b p.1 p.2)) (T : ℝ)
    (u : LocalVelocityL2 d T) :
    IntegrableOn
      (fun t => ∫ x : Torus d, inner ℝ (u t x) (b t x) ∂torusVolume d)
      (Icc (0 : ℝ) T) := by
  let B : ℝ → VelocityL2 d := fun t =>
    ContinuousMap.toLp 2 (torusVolume d) ℝ (timeVectorField b hb t)
  have hB : Continuous B :=
    (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
      (timeVectorField b hb).continuous
  have hmem : MemLp B 2 (volume.restrict (Icc (0 : ℝ) T)) :=
    (continuous_memLp_top_Icc B hB T).mono_exponent le_top
  apply (LpOperator.linear_integrable B hmem u).congr
  filter_upwards with t
  exact inner_continuousFieldL2_eq_integral (u t) (timeVectorField b hb t)
    (timeVectorField b hb t).continuous

/-- A continuous spatial operator test gives an integrable quadratic test
term for every actual local L² path, without a pointwise velocity bound. -/
theorem local_quadratic_test_integrable {d : ℕ}
    (A : ℝ → Torus d → SpatialVector d →L[ℝ] SpatialVector d)
    (hA : Continuous (fun p : ℝ × Torus d => A p.1 p.2)) (T : ℝ)
    (u : LocalVelocityL2 d T) :
    IntegrableOn
      (fun t => ∫ x : Torus d, inner ℝ (u t x) (A t x (u t x)) ∂torusVolume d)
      (Icc (0 : ℝ) T) := by
  let B : ℝ → VelocityL2 d →L[ℝ] VelocityL2 d := fun t =>
    operatorFieldL2 d (timeOperatorField A hA t)
  have hB : Continuous B :=
    (operatorFieldL2 d).continuous.comp (timeOperatorField A hA).continuous
  apply (LpOperator.quadratic_integrable B (continuous_memLp_top_Icc B hB T) u).congr
  filter_upwards with t
  exact (quadraticIntegral_eq_inner (timeOperatorField A hA t) (u t)).symm

/-- Strong local L² continuity of the actual double linear test integral. -/
theorem local_linear_test_continuous {d : ℕ}
    (b : ℝ → Torus d → SpatialVector d)
    (hb : Continuous (fun p : ℝ × Torus d => b p.1 p.2)) (T : ℝ) :
    Continuous (fun u : LocalVelocityL2 d T =>
      ∫ t in Icc (0 : ℝ) T, ∫ x : Torus d,
        inner ℝ (u t x) (b t x) ∂torusVolume d) := by
  let B : ℝ → VelocityL2 d := fun t =>
    ContinuousMap.toLp 2 (torusVolume d) ℝ (timeVectorField b hb t)
  have hB : Continuous B :=
    (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
      (timeVectorField b hb).continuous
  have hmem : MemLp B 2 (volume.restrict (Icc (0 : ℝ) T)) :=
    (continuous_memLp_top_Icc B hB T).mono_exponent le_top
  have heq : (fun u : LocalVelocityL2 d T =>
      ∫ t in Icc (0 : ℝ) T, ∫ x : Torus d,
        inner ℝ (u t x) (b t x) ∂torusVolume d) =
      (fun u : LocalVelocityL2 d T => ∫ t in Icc (0 : ℝ) T, inner ℝ (u t) (B t)) := by
    funext u
    apply integral_congr_ae
    filter_upwards with t
    exact (inner_continuousFieldL2_eq_integral (u t) (timeVectorField b hb t)
      (timeVectorField b hb t).continuous).symm
  rw [heq]
  exact LpOperator.linear_integral_continuous B hmem

/-- Strong local L² continuity of the actual double quadratic Euler test
integral. The operator bound is derived from the given joint continuity. -/
theorem local_quadratic_test_continuous {d : ℕ}
    (A : ℝ → Torus d → SpatialVector d →L[ℝ] SpatialVector d)
    (hA : Continuous (fun p : ℝ × Torus d => A p.1 p.2)) (T : ℝ) :
    Continuous (fun u : LocalVelocityL2 d T =>
      ∫ t in Icc (0 : ℝ) T, ∫ x : Torus d,
        inner ℝ (u t x) (A t x (u t x)) ∂torusVolume d) := by
  let B : ℝ → VelocityL2 d →L[ℝ] VelocityL2 d := fun t =>
    operatorFieldL2 d (timeOperatorField A hA t)
  have hB : Continuous B :=
    (operatorFieldL2 d).continuous.comp (timeOperatorField A hA).continuous
  have heq : (fun u : LocalVelocityL2 d T =>
      ∫ t in Icc (0 : ℝ) T, ∫ x : Torus d,
        inner ℝ (u t x) (A t x (u t x)) ∂torusVolume d) =
      (fun u : LocalVelocityL2 d T => ∫ t in Icc (0 : ℝ) T,
        inner ℝ (u t) (B t (u t))) := by
    funext u
    apply integral_congr_ae
    filter_upwards with t
    exact quadraticIntegral_eq_inner (timeOperatorField A hA t) (u t)
  rw [heq]
  exact LpOperator.quadratic_integral_continuous B (continuous_memLp_top_Icc B hB T)

/-- The actual weighted representative has an integrable local linear term.
-/
theorem weighted_linear_test_integrableOn_Icc {d : ℕ}
    (b : ℝ → Torus d → SpatialVector d)
    (hb : Continuous (fun p : ℝ × Torus d => b p.1 p.2)) (T : ℝ)
    (u : WeightedVelocityL2 d) :
    IntegrableOn
      (fun t => ∫ x : Torus d, inner ℝ (u t x) (b t x) ∂torusVolume d)
      (Icc (0 : ℝ) T) := by
  apply (local_linear_test_integrable b hb T (weightedToLocalL2 d T u)).congr
  filter_upwards [weightedToLocalL2_coeFn_ae T u] with t ht
  rw [ht]

/-- The actual weighted representative has an integrable local quadratic term.
-/
theorem weighted_quadratic_test_integrableOn_Icc {d : ℕ}
    (A : ℝ → Torus d → SpatialVector d →L[ℝ] SpatialVector d)
    (hA : Continuous (fun p : ℝ × Torus d => A p.1 p.2)) (T : ℝ)
    (u : WeightedVelocityL2 d) :
    IntegrableOn
      (fun t => ∫ x : Torus d, inner ℝ (u t x) (A t x (u t x)) ∂torusVolume d)
      (Icc (0 : ℝ) T) := by
  apply (local_quadratic_test_integrable A hA T (weightedToLocalL2 d T u)).congr
  filter_upwards [weightedToLocalL2_coeFn_ae T u] with t ht
  rw [ht]

/-- Strong weighted L² continuity of a finite-time linear test integral. -/
theorem weighted_linear_test_continuous_Icc {d : ℕ}
    (b : ℝ → Torus d → SpatialVector d)
    (hb : Continuous (fun p : ℝ × Torus d => b p.1 p.2)) (T : ℝ) :
    Continuous (fun u : WeightedVelocityL2 d =>
      ∫ t in Icc (0 : ℝ) T, ∫ x : Torus d,
        inner ℝ (u t x) (b t x) ∂torusVolume d) := by
  have heq : (fun u : WeightedVelocityL2 d =>
      ∫ t in Icc (0 : ℝ) T, ∫ x : Torus d,
        inner ℝ (u t x) (b t x) ∂torusVolume d) =
      (fun u : WeightedVelocityL2 d =>
        ∫ t in Icc (0 : ℝ) T, ∫ x : Torus d,
          inner ℝ (weightedToLocalL2 d T u t x) (b t x) ∂torusVolume d) := by
    funext u
    apply integral_congr_ae
    filter_upwards [weightedToLocalL2_coeFn_ae T u] with t ht
    rw [ht]
  rw [heq]
  exact (local_linear_test_continuous b hb T).comp (weightedToLocalL2 d T).continuous

/-- Strong weighted L² continuity of a finite-time quadratic test integral.
-/
theorem weighted_quadratic_test_continuous_Icc {d : ℕ}
    (A : ℝ → Torus d → SpatialVector d →L[ℝ] SpatialVector d)
    (hA : Continuous (fun p : ℝ × Torus d => A p.1 p.2)) (T : ℝ) :
    Continuous (fun u : WeightedVelocityL2 d =>
      ∫ t in Icc (0 : ℝ) T, ∫ x : Torus d,
        inner ℝ (u t x) (A t x (u t x)) ∂torusVolume d) := by
  have heq : (fun u : WeightedVelocityL2 d =>
      ∫ t in Icc (0 : ℝ) T, ∫ x : Torus d,
        inner ℝ (u t x) (A t x (u t x)) ∂torusVolume d) =
      (fun u : WeightedVelocityL2 d =>
        ∫ t in Icc (0 : ℝ) T, ∫ x : Torus d,
          inner ℝ (weightedToLocalL2 d T u t x)
            (A t x (weightedToLocalL2 d T u t x)) ∂torusVolume d) := by
    funext u
    apply integral_congr_ae
    filter_upwards [weightedToLocalL2_coeFn_ae T u] with t ht
    rw [ht]
  rw [heq]
  exact (local_quadratic_test_continuous A hA T).comp (weightedToLocalL2 d T).continuous

/-- An upper time cutoff reduces the exact half-line integral to its finite
interval, with the time-zero endpoint retained. -/
theorem integral_Ici_eq_Icc_of_upper_cutoff (f : ℝ → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (hzero : ∀ t : ℝ, T ≤ t → f t = 0) :
    (∫ t in Ici (0 : ℝ), f t) = ∫ t in Icc (0 : ℝ) T, f t := by
  have hsets : Icc (0 : ℝ) T ∪ Ioi T = Ici (0 : ℝ) := by
    ext t
    constructor
    · intro ht
      rcases ht with ht | ht
      · exact ht.1
      · exact hT.trans (le_of_lt ht)
    · intro ht
      by_cases h : t ≤ T
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
  rw [← hsets]
  exact integral_union_eq_left_of_forall measurableSet_Ioi
    (fun t ht => hzero t (le_of_lt ht))

/-- The actual distributional Euler residual for an ambient velocity path.
It is useful before a weakly continuous solenoidal representative is chosen.
-/
def ambientEulerResidual {d : ℕ} (u₀ : VelocityL2 d)
    (u : ℝ → VelocityL2 d) (φ : ℝ → Torus d → SpatialVector d) : ℝ :=
  (∫ t in Ici (0 : ℝ), ∫ x : Torus d,
    inner ℝ (u t x) (timeDerivative φ t x) +
      inner ℝ (u t x) (spatialDerivative (φ t) x (u t x)) ∂torusVolume d) +
    ∫ x : Torus d, inner ℝ (u₀ x) (φ 0 x) ∂torusVolume d

/-- The source weak residual and the ambient residual use the same actual
equation, including its initial datum. -/
theorem weakEulerResidual_eq_ambient {d : ℕ} (u₀ : SolenoidalL2 d)
    (u : ℝ → SolenoidalL2 d) (φ : ℝ → Torus d → SpatialVector d) :
    weakEulerResidual u₀ u φ =
      ambientEulerResidual (u₀ : VelocityL2 d) (fun t => (u t : VelocityL2 d)) φ := rfl

/-- A.e. equality of ambient paths on nonnegative time preserves the
entire weak Euler residual, with the initial datum kept fixed. -/
theorem ambientEulerResidual_congr_ae {d : ℕ} (u₀ : VelocityL2 d)
    {u v : ℝ → VelocityL2 d}
    (huv : u =ᵐ[volume.restrict (Ici (0 : ℝ))] v)
    (φ : ℝ → Torus d → SpatialVector d) :
    ambientEulerResidual u₀ u φ = ambientEulerResidual u₀ v φ := by
  unfold ambientEulerResidual
  congr 1
  apply integral_congr_ae
  filter_upwards [huv] with t ht
  rw [ht]

/-- The full source test residual is continuous in the actual weighted L²
space. Its time cutoff and all local test bounds come from smoothness and
compact time support; no pointwise energy bound is needed here. -/
theorem ambientEulerResidual_weighted_continuous {d : ℕ} (u₀ : VelocityL2 d)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    Continuous (fun u : WeightedVelocityL2 d =>
      ambientEulerResidual u₀ (u : ℝ → VelocityL2 d) φ) := by
  obtain ⟨Tt, hTt, hzeroT⟩ := hφ.2.timeDerivative
  obtain ⟨Tx, _hTx, hzeroX⟩ := hφ.2.spatialDerivative
  let T : ℝ := max Tt Tx
  have hT : 0 ≤ T := hTt.le.trans (le_max_left Tt Tx)
  have htcont := timeDerivative_joint_continuous φ hφ.1
  have hxcont := spatialDerivative_joint_continuous φ hφ.1
  let F : WeightedVelocityL2 d → ℝ := fun u =>
    (∫ t in Icc (0 : ℝ) T, ∫ x : Torus d,
      inner ℝ (u t x) (timeDerivative φ t x) ∂torusVolume d) +
    (∫ t in Icc (0 : ℝ) T, ∫ x : Torus d,
      inner ℝ (u t x) (spatialDerivative (φ t) x (u t x)) ∂torusVolume d) +
    ∫ x : Torus d, inner ℝ (u₀ x) (φ 0 x) ∂torusVolume d
  have hF : Continuous F :=
    ((weighted_linear_test_continuous_Icc (timeDerivative φ) htcont T).add
      (weighted_quadratic_test_continuous_Icc
        (fun t => spatialDerivative (φ t)) hxcont T)).add continuous_const
  have heq : (fun u : WeightedVelocityL2 d =>
      ambientEulerResidual u₀ (u : ℝ → VelocityL2 d) φ) = F := by
    funext u
    unfold ambientEulerResidual F
    rw [integral_Ici_eq_Icc_of_upper_cutoff _ hT (fun t ht => by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      have hxzero : spatialDerivative (φ t) x =
          (0 : SpatialVector d →L[ℝ] SpatialVector d) :=
        hzeroX t ((le_max_right Tt Tx).trans ht) x
      rw [hzeroT t ((le_max_left Tt Tx).trans ht) x, hxzero]
      simp)]
    congr 1
    rw [← integral_add
      (weighted_linear_test_integrableOn_Icc (timeDerivative φ) htcont T u)
      (weighted_quadratic_test_integrableOn_Icc
        (fun t => spatialDerivative (φ t)) hxcont T u)]
    apply integral_congr_ae
    filter_upwards with t
    have hb : Continuous (timeDerivative φ t) := htcont.comp
      ((continuous_const : Continuous (fun _ : Torus d => t)).prodMk continuous_id)
    exact integral_add
      (velocity_inner_continuous_integrable (u t) (timeDerivative φ t) hb)
      (velocity_inner_operator_integrable (u t) (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))
  rw [heq]
  exact hF

end AdmissibleEuler

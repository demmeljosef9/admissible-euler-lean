module

public import AdmissibleEuler.GalerkinTestFunctions
public import AdmissibleEuler.MeasureDensityPairing
public import AdmissibleEuler.Subsolution
public import AdmissibleEuler.PeriodizedWave
public import AdmissibleEuler.LocalWeakStability
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The distributional equation of an actual smooth linear perturbation

The velocity is represented by its actual smooth-field L² class in the
existing solenoidal subspace. The matrix field defines genuine signed
density measures. Their continuous-test pairings are ordinary integrals,
with integrability proved from continuity on the compact torus.

Coordinate integration by parts identifies the actual matrix divergence
with the signed moment contraction. Differentiating the actual L² pairing
and applying the fundamental theorem of calculus then gives the original
half-line residual with zero initial datum. Tests may be nonzero at time
zero. No positive-semidefiniteness of the perturbation moment is claimed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.SmoothLinearWeakEquation

open MeasureTheory Filter Set Function
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

variable {d : ℕ}

-- Use the same existing matrix norm structure as the actual matrix
-- divergence, avoiding the nested-Pi seminormed instance diamond.
local instance matrixSeminormedAddCommGroup (d : ℕ) :
    SeminormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ)).toSeminormedAddCommGroup

private def matrixEntry (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ))

private theorem component_integrable
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A) (i j : Fin d) :
    Integrable (fun x => A x i j) (torusVolume d) :=
  continuous_torus_integrable _ ((matrixEntry i j).continuous.comp hA)

/-- The actual matrix field, interpreted entrywise as finite signed
density measures for the existing torus volume. -/
def matrixDensity (A : Torus d → Matrix (Fin d) (Fin d) ℝ) : MatrixSignedMeasure d :=
  fun i j => (torusVolume d).withDensityᵥ (fun x => A x i j)

/-- Every continuous matrix density acts on measurable sets by its
ordinary integral; actual component integrability precedes evaluation. -/
theorem matrixDensity_apply
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A)
    (i j : Fin d) {s : Set (Torus d)} (hs : MeasurableSet s) :
    matrixDensity A i j s = ∫ x in s, A x i j ∂torusVolume d :=
  withDensityᵥ_apply (component_integrable A hA i j) hs

/-- Continuous matrix tests pair with the same signed density by the
actual finite contraction integral. All summands are integrable. -/
theorem matrixDensity_pairing
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A)
    (F : MatrixTestField d) :
    matrixMeasurePairing (matrixDensity A) F =
      ∫ x : Torus d, ∑ i : Fin d, ∑ j : Fin d, F i j x * A x i j ∂torusVolume d := by
  have hi (i j : Fin d) : Integrable (fun x => F i j x * A x i j) (torusVolume d) :=
    continuousTest_mul_density_integrable (component_integrable A hA i j) (F i j)
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d,
        ∫ x : Torus d, F i j x * A x i j ∂torusVolume d := by
      unfold matrixMeasurePairing matrixDensity
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact signedMeasurePairing_withDensity (component_integrable A hA i j) (F i j)
    _ = _ := by
      symm
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hi i j)

private theorem continuous_spatial_integral (f : ℝ × Torus d → ℝ) (hf : Continuous f) :
    Continuous (fun t => ∫ y : Torus d, f (t, y) ∂torusVolume d) := by
  have h := continuous_parametric_integral_of_continuous
    (μ := torusVolume d) (f := fun t : ℝ => fun y : Torus d => f (t, y)) hf
    (isCompact_univ : IsCompact (univ : Set (Torus d)))
  simpa only [setIntegral_univ] using h

/-- Every fixed continuous scalar test sees a continuous moment path,
which gives the source weak measurability for the actual signed densities. -/
theorem matrixDensity_weaklyMeasurable
    (Z : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hZ : Continuous (fun p : ℝ × Torus d => Z p.1 p.2)) :
    IsWeaklyMeasurableMoment (fun t => matrixDensity (Z t)) := by
  intro i j f
  have hZi (t : ℝ) : Integrable (fun x => Z t x i j) (torusVolume d) :=
    component_integrable (Z t) (hZ.comp (continuous_const.prodMk continuous_id)) i j
  have hc : Continuous (fun p : ℝ × Torus d => f p.2 * Z p.1 p.2 i j) :=
    (f.continuous.comp continuous_snd).mul ((matrixEntry i j).continuous.comp hZ)
  have heq : (fun t => signedMeasurePairing (matrixDensity (Z t) i j) f) =
      (fun t => ∫ x : Torus d, f x * Z t x i j ∂torusVolume d) := by
    funext t
    exact signedMeasurePairing_withDensity (hZi t) f
  rw [heq]
  exact (continuous_spatial_integral _ hc).aemeasurable

/-- The actual matrix divergence satisfies periodic integration by parts
in the existing column convention, without any symmetry hypothesis. -/
theorem integral_matrix_contraction_eq_neg_divergence
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : ContDiff ℝ ∞ (fun x : SpatialVector d => A (torusProjection d x)))
    (φ : Torus d → SpatialVector d)
    (hφ : ContDiff ℝ ∞ (fun x : SpatialVector d => φ (torusProjection d x))) :
    (∫ x : Torus d, ∑ i : Fin d, ∑ j : Fin d,
      (spatialDerivative φ x (EuclideanSpace.single j (1 : ℝ))) i * A x i j
        ∂torusVolume d) =
      -(∫ x : Torus d, inner ℝ (PeriodizedWave.matrixDivergence A x) (φ x)
        ∂torusVolume d) := by
  have hAc (i j : Fin d) :
      ContDiff ℝ ∞ (fun x : SpatialVector d => A (torusProjection d x) i j) :=
    (matrixEntry i j).contDiff.comp hA
  have hφc (i : Fin d) :
      ContDiff ℝ ∞ (fun x : SpatialVector d => φ (torusProjection d x) i) :=
    (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).contDiff.comp hφ
  have hAd (i j : Fin d) (x : Torus d) (v : SpatialVector d) :
      spatialDerivative (fun y => A y i j) x v = (spatialDerivative A x v) i j :=
    spatialDerivative_comp_continuousLinearMap (matrixEntry i j) A hA x v
  have hleft (i j : Fin d) : Integrable (fun x : Torus d =>
      (spatialDerivative φ x (EuclideanSpace.single j (1 : ℝ))) i * A x i j)
      (torusVolume d) := by
    apply continuous_torus_integrable
    exact ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous.comp
      ((spatialDerivative_continuous φ hφ).clm_apply continuous_const)).mul
      (continuous_of_contDiff_torusLift _ (hAc i j))
  have hright (i j : Fin d) : Integrable (fun x : Torus d =>
      φ x i * (spatialDerivative A x (EuclideanSpace.single j (1 : ℝ))) i j)
      (torusVolume d) := by
    apply continuous_torus_integrable
    exact (continuous_of_contDiff_torusLift _ (hφc i)).mul
      ((matrixEntry i j).continuous.comp
        ((spatialDerivative_continuous A hA).clm_apply continuous_const))
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d, ∫ x : Torus d,
        (spatialDerivative φ x (EuclideanSpace.single j (1 : ℝ))) i * A x i j
          ∂torusVolume d := by
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hleft i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hleft i j)
    _ = ∑ i : Fin d, ∑ j : Fin d, -(∫ x : Torus d,
        φ x i * (spatialDerivative A x (EuclideanSpace.single j (1 : ℝ))) i j
          ∂torusVolume d) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simpa only [spatialDerivative_component_apply φ hφ, hAd, mul_comm] using
        spatial_integral_integrationByParts (fun x => A x i j) (fun x => φ x i)
          (hAc i j) (hφc i) (EuclideanSpace.single j (1 : ℝ))
    _ = -(∫ x : Torus d, ∑ i : Fin d, ∑ j : Fin d,
        φ x i * (spatialDerivative A x (EuclideanSpace.single j (1 : ℝ))) i j
          ∂torusVolume d) := by
      simp only [Finset.sum_neg_distrib]
      congr 1
      symm
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hright i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hright i j)
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        PeriodizedWave.matrixDivergence, WithLp.ofLp_toLp, Finset.mul_sum]

/-- The signed density contraction is exactly the negative integral of
the actual matrix divergence against the smooth vector test. -/
theorem matrixDensity_spatialDerivative_eq_neg_divergence
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hA : ContDiff ℝ ∞ (fun x : SpatialVector d => A (torusProjection d x)))
    (φ : Torus d → SpatialVector d)
    (hφ : ContDiff ℝ ∞ (fun x : SpatialVector d => φ (torusProjection d x))) :
    matrixMeasurePairing (matrixDensity A)
      (operatorTestField (spatialDerivative φ) (spatialDerivative_continuous φ hφ)) =
      -(∫ x : Torus d, inner ℝ (PeriodizedWave.matrixDivergence A x) (φ x)
        ∂torusVolume d) := by
  rw [matrixDensity_pairing A (continuous_of_contDiff_torusLift A hA)]
  simp only [operatorTestField_apply]
  exact integral_matrix_contraction_eq_neg_divergence A hA φ hφ

private theorem field_zero_of_notMem_time {F : Type*} [Zero F]
    (f : ℝ → Torus d → F) (I : Set ℝ)
    (hI : tsupport (fun p : ℝ × Torus d => f p.1 p.2) ⊆ Prod.fst ⁻¹' I)
    (t : ℝ) (ht : t ∉ I) (y : Torus d) : f t y = 0 := by
  by_contra hne
  have hm : (t, y) ∈ Function.support (fun p : ℝ × Torus d => f p.1 p.2) := hne
  exact ht (hI (subset_tsupport _ hm))

private theorem integrable_of_time_support
    (f : ℝ → ℝ) (hf : Continuous f) (a c : ℝ)
    (hzero : ∀ t, t ∉ Ioo a c → f t = 0) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc a c))
  intro t ht
  have hm : t ∈ Ioo a c := by
    by_contra hn
    exact ht (hzero t hn)
  exact ⟨hm.1.le, hm.2.le⟩

private theorem smoothTestL2_zero_of_notMem_time
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (I : Set ℝ)
    (hI : tsupport (fun p : ℝ × Torus d => z p.1 p.2) ⊆ Prod.fst ⁻¹' I)
    (t : ℝ) (ht : t ∉ I) : smoothTestL2 z hz t = 0 := by
  have hzero : timeVectorField z hz.continuous t = 0 := by
    apply ContinuousMap.ext
    intro y
    exact field_zero_of_notMem_time z I hI t ht y
  change ContinuousMap.toLp 2 (torusVolume d) ℝ (timeVectorField z hz.continuous t) = 0
  rw [hzero, map_zero]

/-- The actual smooth velocity path in the existing distributionally
solenoidal L² subspace. Membership follows from periodic integration by parts. -/
def velocityPath (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (hdiv : ∀ t y, spatialDivergence (z t) y = 0) (t : ℝ) : SolenoidalL2 d :=
  ⟨smoothTestL2 z hz t,
    smooth_divergenceFree_mem_solenoidal (z t) (hz.contDiff_space t) (hdiv t)⟩

/-- The same actual solenoidal path is norm continuous, hence also weakly
continuous whenever that topology is required by the source subsolution. -/
theorem velocityPath_continuous
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (hdiv : ∀ t y, spatialDivergence (z t) y = 0) :
    Continuous (velocityPath z hz hdiv) :=
  (smoothTestL2_continuous z hz).subtype_mk
    (fun t => smooth_divergenceFree_mem_solenoidal (z t) (hz.contDiff_space t) (hdiv t))

/-- Time support of the actual field gives exact zero of the solenoidal
L² class off that set, including the initial time for source perturbations. -/
theorem velocityPath_zero_of_notMem_time
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (hdiv : ∀ t y, spatialDivergence (z t) y = 0) (I : Set ℝ)
    (hI : tsupport (fun p : ℝ × Torus d => z p.1 p.2) ⊆ Prod.fst ⁻¹' I)
    (t : ℝ) (ht : t ∉ I) : velocityPath z hz hdiv t = 0 := by
  apply Subtype.ext
  exact smoothTestL2_zero_of_notMem_time z hz I hI t ht

private theorem inner_smoothTestDerivative_eq_linearTerm
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) (t : ℝ) :
    inner ℝ (smoothTestL2 z hz t) (smoothTestDerivativeL2 φ hφ t) =
      ∫ x : Torus d, inner ℝ ((smoothTestL2 z hz t : Torus d → SpatialVector d) x)
        (timeDerivative φ t x) ∂torusVolume d :=
  inner_continuousFieldL2_eq_integral (smoothTestL2 z hz t)
    (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous φ hφ) t)
    (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous φ hφ) t).continuous

private theorem inner_derivative_smoothTest_eq_integral
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) (t : ℝ) :
    inner ℝ (smoothTestDerivativeL2 z hz t) (smoothTestL2 φ hφ t) =
      ∫ x : Torus d, inner ℝ (timeDerivative z t x) (φ t x) ∂torusVolume d := by
  have hzrep : (smoothTestDerivativeL2 z hz t : Torus d → SpatialVector d) =ᵐ[torusVolume d]
      timeDerivative z t :=
    continuousFieldL2_coeFn_ae (timeDerivative z t)
      (timeVectorField (timeDerivative z) (timeDerivative_joint_continuous z hz) t).continuous
  have hφrep : (smoothTestL2 φ hφ t : Torus d → SpatialVector d) =ᵐ[torusVolume d] φ t :=
    continuousFieldL2_coeFn_ae (φ t) (timeVectorField φ hφ.continuous t).continuous
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hzrep, hφrep] with x hx hφx
  rw [hx, hφx]

/-- The genuine linear momentum equation identifies the derivative of
the actual Hilbert-space test pairing with the signed-density weak form. -/
theorem testPairing_hasDerivAt
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (Z : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ) (hZ : IsSmoothSpaceTime Z)
    (heq : ∀ t y, timeDerivative z t y + PeriodizedWave.matrixDivergence (Z t) y = 0)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) (t : ℝ) :
    HasDerivAt (fun s => inner ℝ (smoothTestL2 z hz s) (smoothTestL2 φ hφ s))
      ((∫ x : Torus d, inner ℝ ((smoothTestL2 z hz t : Torus d → SpatialVector d) x)
        (timeDerivative φ t x) ∂torusVolume d) +
        matrixMeasurePairing (matrixDensity (Z t))
          (operatorTestField (spatialDerivative (φ t))
            (spatialDerivative_continuous (φ t) (hφ.contDiff_space t)))) t := by
  have hpair := (smoothTestL2_hasDerivAt z hz t).inner ℝ
    (smoothTestL2_hasDerivAt φ hφ t)
  have hmoment : inner ℝ (smoothTestDerivativeL2 z hz t) (smoothTestL2 φ hφ t) =
      matrixMeasurePairing (matrixDensity (Z t))
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.contDiff_space t))) := by
    rw [inner_derivative_smoothTest_eq_integral,
      matrixDensity_spatialDerivative_eq_neg_divergence (Z t) (hZ.contDiff_space t)
        (φ t) (hφ.contDiff_space t)]
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    have hdz : timeDerivative z t x = -PeriodizedWave.matrixDivergence (Z t) x := by
      calc
        _ = (timeDerivative z t x + PeriodizedWave.matrixDivergence (Z t) x) -
            PeriodizedWave.matrixDivergence (Z t) x := (add_sub_cancel_right _ _).symm
        _ = _ := by rw [heq t x, zero_sub]
    rw [hdz, inner_neg_left]
  rw [inner_smoothTestDerivative_eq_linearTerm, hmoment] at hpair
  exact hpair

private theorem linearTerm_continuous
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) :
    Continuous (fun t => ∫ x : Torus d,
      inner ℝ ((smoothTestL2 z hz t : Torus d → SpatialVector d) x)
        (timeDerivative φ t x) ∂torusVolume d) := by
  have hc : Continuous (fun t : ℝ =>
      inner ℝ (smoothTestL2 z hz t) (smoothTestDerivativeL2 φ hφ t)) :=
    (smoothTestL2_continuous z hz).inner (smoothTestDerivativeL2_continuous φ hφ)
  have heq : (fun t => inner ℝ (smoothTestL2 z hz t) (smoothTestDerivativeL2 φ hφ t)) =
      (fun t => ∫ x : Torus d,
        inner ℝ ((smoothTestL2 z hz t : Torus d → SpatialVector d) x)
          (timeDerivative φ t x) ∂torusVolume d) :=
    funext (inner_smoothTestDerivative_eq_linearTerm z hz φ hφ)
  rwa [heq] at hc

private theorem momentTerm_continuous
    (Z : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ) (hZ : IsSmoothSpaceTime Z)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) :
    Continuous (fun t => matrixMeasurePairing (matrixDensity (Z t))
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.contDiff_space t)))) := by
  let F (p : ℝ × Torus d) := ∑ i : Fin d, ∑ j : Fin d,
    (spatialDerivative (φ p.1) p.2 (EuclideanSpace.single j (1 : ℝ))) i * Z p.1 p.2 i j
  have hF : Continuous F := by
    apply continuous_finset_sum Finset.univ
    intro i _
    apply continuous_finset_sum Finset.univ
    intro j _
    exact ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous.comp
      ((spatialDerivative_joint_continuous φ hφ).clm_apply continuous_const)).mul
      ((matrixEntry i j).continuous.comp hZ.continuous)
  have heq : (fun t => matrixMeasurePairing (matrixDensity (Z t))
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.contDiff_space t)))) =
      (fun t => ∫ x : Torus d, F (t, x) ∂torusVolume d) := by
    funext t
    simpa only [F, operatorTestField_apply] using
      matrixDensity_pairing (Z t)
        (hZ.continuous.comp (continuous_const.prodMk continuous_id))
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.contDiff_space t)))
  rw [heq]
  exact continuous_spatial_integral F hF

private theorem linearTerm_zero_of_notMem_time
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (I : Set ℝ)
    (hI : tsupport (fun p : ℝ × Torus d => z p.1 p.2) ⊆ Prod.fst ⁻¹' I)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ)
    (t : ℝ) (ht : t ∉ I) :
    (∫ x : Torus d, inner ℝ ((smoothTestL2 z hz t : Torus d → SpatialVector d) x)
      (timeDerivative φ t x) ∂torusVolume d) = 0 := by
  rw [← inner_smoothTestDerivative_eq_linearTerm z hz φ hφ t,
    smoothTestL2_zero_of_notMem_time z hz I hI t ht, inner_zero_left]

private theorem momentTerm_zero_of_notMem_time
    (Z : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ) (hZ : IsSmoothSpaceTime Z)
    (I : Set ℝ)
    (hI : tsupport (fun p : ℝ × Torus d => Z p.1 p.2) ⊆ Prod.fst ⁻¹' I)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ)
    (t : ℝ) (ht : t ∉ I) :
    matrixMeasurePairing (matrixDensity (Z t))
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.contDiff_space t))) = 0 := by
  rw [matrixDensity_pairing (Z t)
    (hZ.continuous.comp (continuous_const.prodMk continuous_id))]
  have hz := field_zero_of_notMem_time Z I hI t ht
  simp [hz]

/-- Both separate terms of the original weak form are genuinely
integrable on the source half-line, from the actual support and smoothness. -/
theorem weakForm_terms_integrable
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (Z : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ) (hZ : IsSmoothSpaceTime Z)
    (a c : ℝ)
    (hzt : tsupport (fun p : ℝ × Torus d => z p.1 p.2) ⊆ Prod.fst ⁻¹' Ioo a c)
    (hZt : tsupport (fun p : ℝ × Torus d => Z p.1 p.2) ⊆ Prod.fst ⁻¹' Ioo a c)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) :
    IntegrableOn (fun t => ∫ x : Torus d,
      inner ℝ ((smoothTestL2 z hz t : Torus d → SpatialVector d) x)
        (timeDerivative φ t x) ∂torusVolume d) (Ici (0 : ℝ)) ∧
      IntegrableOn (fun t => matrixMeasurePairing (matrixDensity (Z t))
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.contDiff_space t)))) (Ici (0 : ℝ)) := by
  constructor
  · exact (integrable_of_time_support _ (linearTerm_continuous z hz φ hφ) a c
      (linearTerm_zero_of_notMem_time z hz (Ioo a c) hzt φ hφ)).integrableOn
  · exact (integrable_of_time_support _ (momentTerm_continuous Z hZ φ hφ) a c
      (momentTerm_zero_of_notMem_time Z hZ (Ioo a c) hZt φ hφ)).integrableOn

/-- A smooth compactly time-localized actual solution of the linear
perturbation equations satisfies the original signed-measure residual with
exact zero initial datum. The test may have any value at time zero. -/
theorem subsolutionResidual_zero_initial_eq_zero
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (Z : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ) (hZ : IsSmoothSpaceTime Z)
    (a c : ℝ) (ha : 0 < a) (hac : a < c)
    (hzt : tsupport (fun p : ℝ × Torus d => z p.1 p.2) ⊆ Prod.fst ⁻¹' Ioo a c)
    (hZt : tsupport (fun p : ℝ × Torus d => Z p.1 p.2) ⊆ Prod.fst ⁻¹' Ioo a c)
    (hdiv : ∀ t y, spatialDivergence (z t) y = 0)
    (heq : ∀ t y, timeDerivative z t y + PeriodizedWave.matrixDivergence (Z t) y = 0)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    subsolutionResidual (0 : SolenoidalL2 d) (velocityPath z hz hdiv)
      (fun t => matrixDensity (Z t)) φ hφ = 0 := by
  let P (t : ℝ) := inner ℝ (smoothTestL2 z hz t) (smoothTestL2 φ hφ.1 t)
  let Q (t : ℝ) :=
    (∫ x : Torus d, inner ℝ ((smoothTestL2 z hz t : Torus d → SpatialVector d) x)
      (timeDerivative φ t x) ∂torusVolume d) +
    matrixMeasurePairing (matrixDensity (Z t))
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))
  obtain ⟨hlin, hmom⟩ := weakForm_terms_integrable z hz Z hZ a c hzt hZt φ hφ.1
  have hQ : IntegrableOn Q (Ici (0 : ℝ)) := hlin.add hmom
  have hc : 0 ≤ c := (ha.trans hac).le
  have hQzero (t : ℝ) (ht : c ≤ t) : Q t = 0 := by
    have hout : t ∉ Ioo a c := fun ht' => (not_lt_of_ge ht) ht'.2
    change (∫ x : Torus d,
      inner ℝ ((smoothTestL2 z hz t : Torus d → SpatialVector d) x)
        (timeDerivative φ t x) ∂torusVolume d) +
      matrixMeasurePairing (matrixDensity (Z t))
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))) = 0
    rw [linearTerm_zero_of_notMem_time z hz (Ioo a c) hzt φ hφ.1 t hout,
      momentTerm_zero_of_notMem_time Z hZ (Ioo a c) hZt φ hφ.1 t hout, add_zero]
  have hP0 : P 0 = 0 := by
    have hout : (0 : ℝ) ∉ Ioo a c := fun ht => (not_lt_of_ge ha.le) ht.1
    change inner ℝ (smoothTestL2 z hz 0) (smoothTestL2 φ hφ.1 0) = 0
    rw [smoothTestL2_zero_of_notMem_time z hz (Ioo a c) hzt 0 hout, inner_zero_left]
  have hPc : P c = 0 := by
    have hout : c ∉ Ioo a c := fun ht => (lt_irrefl c) ht.2
    change inner ℝ (smoothTestL2 z hz c) (smoothTestL2 φ hφ.1 c) = 0
    rw [smoothTestL2_zero_of_notMem_time z hz (Ioo a c) hzt c hout, inner_zero_left]
  have hQcc : IntegrableOn Q (Icc (0 : ℝ) c) := hQ.mono_set (fun _ ht => ht.1)
  have hQinterval : IntervalIntegrable Q volume (0 : ℝ) c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc).mpr hQcc
  have hder : ∀ t ∈ uIcc (0 : ℝ) c, HasDerivAt P (Q t) t :=
    fun t _ => testPairing_hasDerivAt z hz Z hZ heq φ hφ.1 t
  have hFTC : (∫ t in (0 : ℝ)..c, Q t) = P c - P 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hQinterval
  have hInitial : (∫ x : Torus d, inner ℝ ((0 : VelocityL2 d) x) (φ 0 x)
      ∂torusVolume d) = 0 := by
    rw [← inner_continuousFieldL2_eq_integral (0 : VelocityL2 d) (φ 0)
      (timeVectorField φ hφ.1.continuous 0).continuous, inner_zero_left]
  change (∫ t in Ici (0 : ℝ), Q t) +
    (∫ x : Torus d, inner ℝ ((0 : VelocityL2 d) x) (φ 0 x) ∂torusVolume d) = 0
  rw [hInitial, add_zero, integral_Ici_eq_Icc_of_upper_cutoff Q hc hQzero,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc,
    hFTC, hPc, hP0, sub_self]

end AdmissibleEuler.SmoothLinearWeakEquation

module

public import AdmissibleEuler.MovingAffineTests
public import AdmissibleEuler.SubsolutionRestart
public import AdmissibleEuler.MeasureDensityPairing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The actual weak equation under a fixed moving affine transformation

The velocity sample is the genuine solenoidal L² translation of
`v (a + c * (t-a))` by `torusProjection ((t-a) • b)`. Singular moments
are retained by evaluating their actual continuous tests under the inverse
spatial translation. The correction is the genuine signed density
`b ⊗ U + U ⊗ b`, defined from the actual L² class.

The extra symmetric contraction vanishes by the existing distributional
solenoidal condition, applied to the smooth scalar test `b · φ`. The
moving-test chain rule and the exact affine Jacobian then transform the
original subsolution equation. Genuine spatial and time integrability is
proved before the corresponding integral identities are used.

The full tail identity retains the exact trace at activation. Its
interior-tail specialization has zero boundary term for tests vanishing
through activation. This is the fixed-parameter input to the corrected
equation in source Lemma 3; averaging over the smoothing parameters is a
subsequent step.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.MovingSubsolutionEquation

open MeasureTheory Filter Set MovingAffineTests
open scoped BigOperators ContDiff

variable {d : ℕ}

private theorem velocity_component_integrable (u : VelocityL2 d) (i : Fin d) :
    Integrable (fun x : Torus d => u x i) (torusVolume d) := by
  simpa [EuclideanSpace.inner_single_right] using
    velocity_inner_continuous_integrable u
      (fun _ : Torus d => EuclideanSpace.single i (1 : ℝ)) continuous_const

/-- The actual symmetric drift tensor, as finite signed density measures.
Only the existing L² representative enters, through genuinely integrable
linear coordinate densities. -/
def symmetricDriftDensity (b : SpatialVector d) (u : VelocityL2 d) : MatrixSignedMeasure d :=
  fun i j => (torusVolume d).withDensityᵥ (fun x => b i * u x j + u x i * b j)

private theorem symmetricDriftDensity_integrable (b : SpatialVector d) (u : VelocityL2 d)
    (i j : Fin d) :
    Integrable (fun x : Torus d => b i * u x j + u x i * b j) (torusVolume d) :=
  ((velocity_component_integrable u j).const_mul (b i)).add
    ((velocity_component_integrable u i).mul_const (b j))

private theorem inner_operator_bilinear
    (A : SpatialVector d →L[ℝ] SpatialVector d) (v w : SpatialVector d) :
    inner ℝ v (A w) = ∑ i : Fin d, ∑ j : Fin d,
      v i * w j * (A (EuclideanSpace.single j (1 : ℝ))) i := by
  have hexp : w = ∑ j : Fin d, w j • EuclideanSpace.single j (1 : ℝ) := by
    simpa only [PiLp.basisFun_repr, PiLp.basisFun_apply] using
      ((PiLp.basisFun 2 ℝ (Fin d)).sum_repr w).symm
  calc
    _ = inner ℝ v (∑ j : Fin d, w j • A (EuclideanSpace.single j (1 : ℝ))) := by
      conv_lhs => rw [hexp]
      simp only [map_sum, map_smul]
    _ = ∑ j : Fin d, ∑ i : Fin d,
        w j * ((A (EuclideanSpace.single j (1 : ℝ))) i * v i) := by
      simp only [inner_sum, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Pi.star_apply, star_trivial, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The actual signed drift density has precisely the two symmetric
operator contractions, with every coordinate product integrable. -/
theorem symmetricDriftDensity_pairing (b : SpatialVector d) (u : VelocityL2 d)
    (A : Torus d → SpatialVector d →L[ℝ] SpatialVector d) (hA : Continuous A) :
    matrixMeasurePairing (symmetricDriftDensity b u) (operatorTestField A hA) =
      ∫ x : Torus d, inner ℝ b (A x (u x)) + inner ℝ (u x) (A x b) ∂torusVolume d := by
  have hterm (i j : Fin d) : Integrable (fun x : Torus d =>
      operatorTestField A hA i j x * (b i * u x j + u x i * b j)) (torusVolume d) :=
    continuousTest_mul_density_integrable (symmetricDriftDensity_integrable b u i j)
      (operatorTestField A hA i j)
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d, ∫ x : Torus d,
        operatorTestField A hA i j x * (b i * u x j + u x i * b j) ∂torusVolume d := by
      unfold matrixMeasurePairing
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact signedMeasurePairing_withDensity (symmetricDriftDensity_integrable b u i j)
        (operatorTestField A hA i j)
    _ = ∫ x : Torus d, ∑ i : Fin d, ∑ j : Fin d,
        operatorTestField A hA i j x * (b i * u x j + u x i * b j) ∂torusVolume d := by
      symm
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hterm i j)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [inner_operator_bilinear (A x) b (u x),
        inner_operator_bilinear (A x) (u x) b, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [operatorTestField_apply]
      ring

private theorem spatialDerivative_const_inner
    (b : SpatialVector d) (φ : Torus d → SpatialVector d)
    (hφ : ContDiff ℝ ∞ (fun x : SpatialVector d => φ (torusProjection d x)))
    (y : Torus d) (w : SpatialVector d) :
    spatialDerivative (fun x => inner ℝ b (φ x)) y w =
      inner ℝ b (spatialDerivative φ y w) := by
  simpa only [spatialDerivative_const, ContinuousLinearMap.zero_apply,
    inner_zero_right, add_zero] using
    spatialDerivative_inner_apply (fun _ : Torus d => b) φ contDiff_const hφ y w

/-- Solenoidality cancels the extra symmetric contraction against the
gradient of `b · φ`. The remaining contraction is exactly the drift term
in the actual moving-test chain rule. -/
theorem symmetricDriftDensity_pairing_solenoidal
    (b : SpatialVector d) (u : SolenoidalL2 d) (φ : Torus d → SpatialVector d)
    (hφ : ContDiff ℝ ∞ (fun x : SpatialVector d => φ (torusProjection d x))) :
    matrixMeasurePairing (symmetricDriftDensity b (u : VelocityL2 d))
      (operatorTestField (spatialDerivative φ) (spatialDerivative_continuous φ hφ)) =
      ∫ x : Torus d, inner ℝ ((u : VelocityL2 d) x)
        (spatialDerivative φ x b) ∂torusVolume d := by
  let ψ : Torus d → ℝ := fun x => inner ℝ b (φ x)
  have hψ : ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x)) :=
    contDiff_const.inner ℝ hφ
  have hi₁ : Integrable (fun x : Torus d => inner ℝ b
      (spatialDerivative φ x ((u : VelocityL2 d) x))) (torusVolume d) := by
    refine (divergenceTest_integrable (u : VelocityL2 d) ψ hψ).congr ?_
    filter_upwards with x
    exact spatialDerivative_const_inner b φ hφ x ((u : VelocityL2 d) x)
  have hi₂ : Integrable (fun x : Torus d => inner ℝ ((u : VelocityL2 d) x)
      (spatialDerivative φ x b)) (torusVolume d) :=
    velocity_inner_continuous_integrable (u : VelocityL2 d) _
      ((spatialDerivative_continuous φ hφ).clm_apply continuous_const)
  have hzero : (∫ x : Torus d, inner ℝ b
      (spatialDerivative φ x ((u : VelocityL2 d) x)) ∂torusVolume d) = 0 := by
    calc
      _ = ∫ x : Torus d, spatialDerivative ψ x ((u : VelocityL2 d) x) ∂torusVolume d := by
        apply integral_congr_ae
        filter_upwards with x
        exact (spatialDerivative_const_inner b φ hφ x ((u : VelocityL2 d) x)).symm
      _ = 0 := (mem_solenoidalSubspace_iff (u : VelocityL2 d)).mp u.property ψ hψ
  rw [symmetricDriftDensity_pairing, integral_add hi₁ hi₂, hzero, zero_add]

/-- The inverse translation acts on the actual continuous matrix tests,
so the original moment may retain any singular part. -/
def translatedMatrixTest (q : Torus d) (A : MatrixTestField d) : MatrixTestField d :=
  fun i j => (A i j).comp
    ⟨fun y : Torus d => y - q, continuous_id.sub continuous_const⟩

/-- The actual fixed-parameter moving velocity sample in the existing
solenoidal Hilbert space. -/
def movingVelocity (v : ℝ → SolenoidalL2 d) (a c : ℝ) (b : SpatialVector d)
    (t : ℝ) : SolenoidalL2 d :=
  torusSolenoidalTranslation (torusProjection d ((t - a) • b))
    (v (affineTimeChange a c t))

/-- Spatial translation moves to the inverse translation of the actual
continuous test. Its integrability follows from the original L² class. -/
theorem linearSpatialPairing_translate (q : Torus d) (u : VelocityL2 d)
    (g : Torus d → SpatialVector d) (hg : Continuous g) :
    (∫ x : Torus d, inner ℝ ((torusVelocityTranslation q u : Torus d → SpatialVector d) x)
      (g x) ∂torusVolume d) =
      ∫ y : Torus d, inner ℝ (u y) (g (y - q)) ∂torusVolume d := by
  let F : Torus d → ℝ := fun y => inner ℝ (u y) (g (y - q))
  have hi : Integrable F (torusVolume d) :=
    velocity_inner_continuous_integrable u (fun y => g (y - q))
      (hg.comp (continuous_id.sub continuous_const))
  have hmp := measurePreserving_torusTranslate q
  have hm : AEStronglyMeasurable F
      (Measure.map (fun x : Torus d => q + x) (torusVolume d)) := by
    rw [hmp.map_eq]
    exact hi.aestronglyMeasurable
  calc
    _ = ∫ x : Torus d, F (q + x) ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards [torusVelocityTranslation_coeFn_ae q u] with x hx
      have hcancel : (q + x) - q = x := by abel
      simp only [F, hcancel, hx]
    _ = ∫ y : Torus d, F y
        ∂Measure.map (fun x : Torus d => q + x) (torusVolume d) :=
      (integral_map hmp.measurable.aemeasurable hm).symm
    _ = _ := by rw [hmp.map_eq]

/-- The literal corrected weak integrand, retaining singular source
moments through translated continuous tests and the genuine signed
symmetric drift density. -/
def movingWeakIntegrand (v : ℝ → SolenoidalL2 d) (V : ℝ → MatrixSignedMeasure d)
    (a c : ℝ) (b : SpatialVector d) (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsSmoothVectorTest φ) (t : ℝ) : ℝ :=
  (∫ x : Torus d, inner ℝ ((movingVelocity v a c b t : VelocityL2 d) x)
    (timeDerivative φ t x) ∂torusVolume d) +
  c * matrixMeasurePairing (V (affineTimeChange a c t))
    (translatedMatrixTest (torusProjection d ((t - a) • b))
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))) -
  matrixMeasurePairing (symmetricDriftDensity b (movingVelocity v a c b t : VelocityL2 d))
    (operatorTestField (spatialDerivative (φ t))
      (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))

/-- The exact chain-rule identity relates the displayed corrected
integrand to the original subsolution integrand evaluated on the genuine
moving test. No equation or regularity of the rough path is assumed here. -/
theorem movingWeakIntegrand_eq_scaled_pullback
    (v : ℝ → SolenoidalL2 d) (V : ℝ → MatrixSignedMeasure d)
    (a : ℝ) {c : ℝ} (hc : 0 < c) (b : SpatialVector d)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) (t : ℝ) :
    movingWeakIntegrand v V a c b φ hφ t =
      c * subsolutionTestIntegrand v V (movingAffineTest φ a c b)
        (movingAffineTest_isSmoothVectorTest φ hφ a hc b) (affineTimeChange a c t) := by
  let ψ := movingAffineTest φ a c b
  let hψ : IsSmoothVectorTest ψ := movingAffineTest_isSmoothVectorTest φ hφ a hc b
  let q : Torus d := torusProjection d ((t - a) • b)
  let s : ℝ := affineTimeChange a c t
  let U : SolenoidalL2 d := movingVelocity v a c b t
  have hinv : affineTimeChange a c⁻¹ s = t := by
    simpa only [s, inv_inv] using affineTimeChange_inv a (inv_ne_zero hc.ne') t
  have hmatrix : operatorTestField (spatialDerivative (ψ s))
      (spatialDerivative_continuous (ψ s) (hψ.1.contDiff_space s)) =
      translatedMatrixTest q (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))) := by
    funext i j
    apply ContinuousMap.ext
    intro y
    change operatorTestField (spatialDerivative (ψ s))
        (spatialDerivative_continuous (ψ s) (hψ.1.contDiff_space s)) i j y =
      operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)) i j (y - q)
    rw [operatorTestField_apply, operatorTestField_apply]
    dsimp only [ψ]
    rw [spatialDerivative_movingAffineTest, hinv]
    rfl
  have htcont : Continuous (timeDerivative φ t) :=
    (timeDerivative_joint_continuous φ hφ.1).comp (continuous_const.prodMk continuous_id)
  have hbcont : Continuous (fun x : Torus d => spatialDerivative (φ t) x b) :=
    (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)).clm_apply continuous_const
  have hi₁ := velocity_inner_continuous_integrable (U : VelocityL2 d) (timeDerivative φ t) htcont
  have hi₂ := velocity_inner_continuous_integrable (U : VelocityL2 d)
    (fun x => spatialDerivative (φ t) x b) hbcont
  have hlinear :
      (∫ y : Torus d, inner ℝ ((v s : VelocityL2 d) y)
        (timeDerivative ψ s y) ∂torusVolume d) =
      c⁻¹ * ((∫ x : Torus d, inner ℝ ((U : VelocityL2 d) x)
          (timeDerivative φ t x) ∂torusVolume d) -
        ∫ x : Torus d, inner ℝ ((U : VelocityL2 d) x)
          (spatialDerivative (φ t) x b) ∂torusVolume d) := by
    calc
      _ = ∫ y : Torus d, inner ℝ ((v s : VelocityL2 d) y)
          (c⁻¹ • (timeDerivative φ t (y - q) -
            spatialDerivative (φ t) (y - q) b)) ∂torusVolume d := by
        apply integral_congr_ae
        filter_upwards with y
        dsimp only [ψ]
        rw [timeDerivative_movingAffineTest φ hφ.1, hinv]
        rfl
      _ = c⁻¹ * ∫ y : Torus d, inner ℝ ((v s : VelocityL2 d) y)
          (timeDerivative φ t (y - q) - spatialDerivative (φ t) (y - q) b)
          ∂torusVolume d := by
        simp_rw [real_inner_smul_right]
        exact integral_const_mul _ _
      _ = c⁻¹ * ∫ x : Torus d, inner ℝ ((U : VelocityL2 d) x)
          (timeDerivative φ t x - spatialDerivative (φ t) x b) ∂torusVolume d := by
        congr 1
        exact (linearSpatialPairing_translate q (v s : VelocityL2 d)
          (fun x => timeDerivative φ t x - spatialDerivative (φ t) x b)
          (htcont.sub hbcont)).symm
      _ = _ := by
        congr 1
        simp_rw [inner_sub_right]
        exact integral_sub hi₁ hi₂
  change (∫ x : Torus d, inner ℝ ((U : VelocityL2 d) x)
      (timeDerivative φ t x) ∂torusVolume d) +
      c * matrixMeasurePairing (V s)
        (translatedMatrixTest q (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))) -
      matrixMeasurePairing (symmetricDriftDensity b (U : VelocityL2 d))
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))) =
    c * ((∫ y : Torus d, inner ℝ ((v s : VelocityL2 d) y)
      (timeDerivative ψ s y) ∂torusVolume d) +
      matrixMeasurePairing (V s) (operatorTestField (spatialDerivative (ψ s))
        (spatialDerivative_continuous (ψ s) (hψ.1.contDiff_space s))))
  rw [symmetricDriftDensity_pairing_solenoidal b U (φ t) (hφ.1.contDiff_space t),
    hlinear, hmatrix, mul_add, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  ring

private theorem integral_Ici_split_at (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hf : IntegrableOn f (Ici (0 : ℝ))) :
    (∫ t in Ici (0 : ℝ), f t) =
      (∫ t in (0 : ℝ)..a, f t) + ∫ t in Ici a, f t := by
  have hpre : IntegrableOn f (Icc (0 : ℝ) a) := hf.mono_set (fun _ ht => ht.1)
  have htail : IntegrableOn f (Ioi a) := hf.mono_set (fun _ ht => ha.trans ht.le)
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
  calc
    _ = (∫ t in Icc (0 : ℝ) a, f t) + ∫ t in Ioi a, f t := by
      rw [← hunion]
      exact setIntegral_union hdis measurableSet_Ioi hpre htail
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ha,
        integral_Ici_eq_integral_Ioi]

private theorem subsolution_tail_equation
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ)
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Ici a, subsolutionTestIntegrand v V φ hφ.1 t) +
      subsolutionTestPairing v φ a = 0 := by
  have hwhole := hsub.equation φ hφ
  have hprefix := hsub.prefix_equation φ hφ ha
  have hsplit := integral_Ici_split_at
    (subsolutionTestIntegrand v V φ hφ.1) ha (hsub.weakForm_time_integrable φ hφ.1)
  have hinitial : (∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x)
      ∂torusVolume d) = subsolutionTestPairing v φ 0 := by
    unfold subsolutionTestPairing
    rw [hsub.initial_eq]
  change (∫ t in Ici (0 : ℝ), subsolutionTestIntegrand v V φ hφ.1 t) +
    (∫ x : Torus d, inner ℝ ((u₀ : VelocityL2 d) x) (φ 0 x) ∂torusVolume d) = 0 at hwhole
  rw [hsplit, hprefix, hinitial] at hwhole
  linarith

/-- An actual subsolution obeys the fixed-parameter corrected weak
equation on the whole activation tail. The actual activation trace is
retained, and the transformed integrand is genuinely time-integrable.
No density assumption is made on the original moment. -/
theorem movingWeakEquation
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ c) (b : SpatialVector d)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ) :
    IntegrableOn (movingWeakIntegrand v V a c b φ hφ.1) (Ici a) ∧
      (∫ t in Ici a, movingWeakIntegrand v V a c b φ hφ.1 t) +
        subsolutionTestPairing v φ a = 0 := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  let ψ := movingAffineTest φ a c b
  have hψ : IsDivergenceFreeTest ψ := movingAffineTest_isDivergenceFreeTest φ hφ ha hc b
  let P : ℝ → ℝ := subsolutionTestIntegrand v V ψ hψ.1
  have hP : IntegrableOn P (Ici a) :=
    (hsub.weakForm_time_integrable ψ hψ.1).mono_set (fun _ ht => ha.trans ht)
  have hPt : IntegrableOn (fun t => P (affineTimeChange a c t)) (Ici a) :=
    (integrableOn_Ici_affineTimeChange_iff P a hc0).mpr hP
  have hQ (t : ℝ) : movingWeakIntegrand v V a c b φ hφ.1 t =
      c * P (affineTimeChange a c t) :=
    movingWeakIntegrand_eq_scaled_pullback v V a hc0 b φ hφ.1 t
  have hQint : IntegrableOn (movingWeakIntegrand v V a c b φ hφ.1) (Ici a) :=
    (hPt.const_mul c).congr_fun (fun t _ => (hQ t).symm) measurableSet_Ici
  have hIntegral : (∫ t in Ici a, movingWeakIntegrand v V a c b φ hφ.1 t) =
      ∫ s in Ici a, P s := by
    calc
      _ = ∫ t in Ici a, c * P (affineTimeChange a c t) :=
        integral_congr_ae (Eventually.of_forall hQ)
      _ = c * (c⁻¹ * ∫ s in Ici a, P s) := by
        rw [integral_const_mul, integral_Ici_affineTimeChange P a hc0 hP, smul_eq_mul]
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  have hpair : subsolutionTestPairing v ψ a = subsolutionTestPairing v φ a := by
    apply integral_congr_ae
    filter_upwards with y
    simp only [ψ, movingAffineTest, affineTimeChange, sub_self, mul_zero, add_zero,
      zero_smul, map_zero, sub_zero]
  refine ⟨hQint, ?_⟩
  rw [hIntegral]
  have htail := subsolution_tail_equation hsub ψ hψ ha
  rw [hpair] at htail
  exact htail

/-- For the original interior-tail tests, the same actual corrected
integrand has zero integral. Vanishing through activation removes the
proved trace term; it is not an assumed transformed weak equation. -/
theorem movingWeakEquation_zero_of_vanishing
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hsub : IsSubsolution u₀ E v V)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ c) (b : SpatialVector d)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ)
    (hzero : ∀ t : ℝ, t ≤ a → ∀ y : Torus d, φ t y = 0) :
    IntegrableOn (movingWeakIntegrand v V a c b φ hφ.1) (Ici a) ∧
      (∫ t in Ici a, movingWeakIntegrand v V a c b φ hφ.1 t) = 0 := by
  obtain ⟨hi, heq⟩ := movingWeakEquation hsub ha hc b φ hφ
  have hpair : subsolutionTestPairing v φ a = 0 := by
    unfold subsolutionTestPairing
    simp only [hzero a le_rfl, inner_zero_right, integral_zero]
  exact ⟨hi, by simpa only [hpair, add_zero] using heq⟩

end AdmissibleEuler.MovingSubsolutionEquation

module

public import AdmissibleEuler.FourierTorus
public import AdmissibleEuler.TorusIntegrationByParts
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier approximation inside the actual solenoidal space

The derivative of each torus Fourier mode is computed from its actual
periodic exponential lift. Applying the existing real gradient-kernel
condition to the real and imaginary parts of the negative-frequency mode
then shows that the velocity coefficient is perpendicular to its frequency.
Both component integrals are genuinely integrable before they are combined
into a complex integral.

Every finite real Fourier polynomial of a solenoidal velocity consequently
has pointwise zero divergence. The previously proved periodic integration
by parts places its actual L² class in the same gradient-kernel subspace.
The zero frequency is retained; no mean-zero or dimension assumption is
introduced. Together with FourierTorus this supplies actual approximations
inside H, without an evolution equation or a PDE existence assumption.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped BigOperators ContDiff ENNReal Topology

private def fourierFrequencyLinear {d : ℕ} (k : TorusFrequency d) :
    SpatialVector d →L[ℝ] ℂ :=
  ∑ i : Fin d, (k i : ℂ) •
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ))

private theorem fourierFrequencyLinear_apply {d : ℕ} (k : TorusFrequency d)
    (v : SpatialVector d) :
    fourierFrequencyLinear k v = ∑ i : Fin d, (k i : ℂ) * (v i : ℂ) := by
  simp [fourierFrequencyLinear, ContinuousLinearMap.comp_apply, smul_eq_mul]

/-- The product Fourier mode has the displayed exponential lift in the
actual Euclidean coordinates. -/
theorem torusFourierMode_lift_eq_exp {d : ℕ} (k : TorusFrequency d)
    (x : SpatialVector d) :
    UnitAddTorus.mFourier k (torusProjection d x) =
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
        ∑ i : Fin d, (k i : ℂ) * (x i : ℂ)) := by
  change (∏ i : Fin d, fourier (k i) (x i : AddCircle (1 : ℝ))) = _
  simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _hi
  congr 1
  ring

/-- The genuine descended derivative of a Fourier mode, in an arbitrary
Euclidean direction. The factor `2πi` is fixed by the unit-period convention.
-/
theorem spatialDerivative_torusFourierMode_apply {d : ℕ} (k : TorusFrequency d)
    (y : Torus d) (v : SpatialVector d) :
    spatialDerivative (UnitAddTorus.mFourier k) y v =
      (2 * (Real.pi : ℂ) * Complex.I) * UnitAddTorus.mFourier k y *
        ∑ i : Fin d, (k i : ℂ) * (v i : ℂ) := by
  let L : SpatialVector d →L[ℝ] ℂ :=
    (2 * (Real.pi : ℂ) * Complex.I) • fourierFrequencyLinear k
  have hlift : (fun x : SpatialVector d =>
      UnitAddTorus.mFourier k (torusProjection d x)) =
        fun x => Complex.exp (L x) := by
    funext x
    rw [torusFourierMode_lift_eq_exp]
    congr 1
    change (2 * (Real.pi : ℂ) * Complex.I) *
      (∑ i : Fin d, (k i : ℂ) * (x i : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * fourierFrequencyLinear k x
    rw [fourierFrequencyLinear_apply]
  have hderiv : HasFDerivAt (fun x : SpatialVector d => Complex.exp (L x))
      (Complex.exp (L (torusRepresentative y)) • L) (torusRepresentative y) :=
    L.hasFDerivAt.cexp
  have hvalue : Complex.exp (L (torusRepresentative y)) = UnitAddTorus.mFourier k y := by
    simpa only [torusProjection_representative] using
      (congrFun hlift (torusRepresentative y)).symm
  change (fderiv ℝ (fun x : SpatialVector d =>
    UnitAddTorus.mFourier k (torusProjection d x)) (torusRepresentative y)) v = _
  rw [hlift, hderiv.fderiv]
  change Complex.exp (L (torusRepresentative y)) *
    ((2 * (Real.pi : ℂ) * Complex.I) * fourierFrequencyLinear k v) = _
  rw [hvalue, fourierFrequencyLinear_apply]
  ring

/-- The Fourier derivative in one standard Euclidean basis direction. -/
theorem spatialDerivative_torusFourierMode_single {d : ℕ} (k : TorusFrequency d)
    (y : Torus d) (i : Fin d) :
    spatialDerivative (UnitAddTorus.mFourier k) y (EuclideanSpace.single i (1 : ℝ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * UnitAddTorus.mFourier k y * (k i : ℂ) := by
  classical
  rw [spatialDerivative_torusFourierMode_apply]
  have hsum : (∑ j : Fin d, (k j : ℂ) *
      ((EuclideanSpace.single i (1 : ℝ)) j : ℂ)) = (k i : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [PiLp.single_apply]
    · intro j _hj hji
      simp [PiLp.single_apply, hji]
    · simp
  rw [hsum]

/-- Applying a continuous real-linear map commutes with the derivative of
an actual smooth torus lift. This also covers real and imaginary parts. -/
theorem spatialDerivative_comp_continuousLinearMap {d : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (f : Torus d → F)
    (hf : ContDiff ℝ ∞ (fun x : SpatialVector d => f (torusProjection d x)))
    (y : Torus d) (v : SpatialVector d) :
    spatialDerivative (fun x => L (f x)) y v = L (spatialDerivative f y v) := by
  have hf' : HasFDerivAt (fun x : SpatialVector d => f (torusProjection d x))
      (spatialDerivative f y) (torusRepresentative y) := by
    simpa only [torusProjection_representative] using
      spatialDerivative_hasFDerivAt f hf (torusRepresentative y)
  have hcomp : HasFDerivAt (fun x : SpatialVector d => L (f (torusProjection d x)))
      (L.comp (spatialDerivative f y)) (torusRepresentative y) :=
    L.hasFDerivAt.comp (torusRepresentative y) hf'
  change (fderiv ℝ (fun x : SpatialVector d => L (f (torusProjection d x)))
    (torusRepresentative y)) v = _
  rw [hcomp.fderiv]
  rfl

/-- The real scalar-test definition of H implies the corresponding complex
test identity. Integrability is derived separately for real and imaginary
parts before the complex integral is used. -/
theorem integral_spatialDerivative_complex_eq_zero_of_solenoidal {d : ℕ}
    (u : VelocityL2 d) (hu : u ∈ solenoidalSubspace d) (f : Torus d → ℂ)
    (hf : ContDiff ℝ ∞ (fun x : SpatialVector d => f (torusProjection d x))) :
    (∫ y : Torus d, spatialDerivative f y (u y) ∂torusVolume d) = 0 := by
  have hre : ContDiff ℝ ∞ (fun x : SpatialVector d => (f (torusProjection d x)).re) :=
    Complex.reCLM.contDiff.comp hf
  have him : ContDiff ℝ ∞ (fun x : SpatialVector d => (f (torusProjection d x)).im) :=
    Complex.imCLM.contDiff.comp hf
  have hRe (y : Torus d) :
      spatialDerivative (fun x => (f x).re) y (u y) = (spatialDerivative f y (u y)).re :=
    spatialDerivative_comp_continuousLinearMap Complex.reCLM f hf y (u y)
  have hIm (y : Torus d) :
      spatialDerivative (fun x => (f x).im) y (u y) = (spatialDerivative f y (u y)).im :=
    spatialDerivative_comp_continuousLinearMap Complex.imCLM f hf y (u y)
  have hire : Integrable (fun y : Torus d => (spatialDerivative f y (u y)).re)
      (torusVolume d) :=
    (divergenceTest_integrable u (fun x => (f x).re) hre).congr
      (Eventually.of_forall hRe)
  have hiim : Integrable (fun y : Torus d => (spatialDerivative f y (u y)).im)
      (torusVolume d) :=
    (divergenceTest_integrable u (fun x => (f x).im) him).congr
      (Eventually.of_forall hIm)
  have hint : Integrable (fun y : Torus d => spatialDerivative f y (u y)) (torusVolume d) :=
    (Integrable.re_im_iff (f := fun y : Torus d => spatialDerivative f y (u y))).mp
      ⟨hire, hiim⟩
  have htests := (mem_solenoidalSubspace_iff u).mp hu
  apply Complex.ext
  · change (∫ y : Torus d, spatialDerivative f y (u y) ∂torusVolume d).re = 0
    calc
      _ = ∫ y : Torus d, (spatialDerivative f y (u y)).re ∂torusVolume d := by
        simpa only [RCLike.re_eq_complex_re] using (integral_re hint).symm
      _ = ∫ y : Torus d, spatialDerivative (fun x => (f x).re) y (u y)
          ∂torusVolume d :=
        integral_congr_ae (Eventually.of_forall fun y => (hRe y).symm)
      _ = 0 := htests _ hre
  · change (∫ y : Torus d, spatialDerivative f y (u y) ∂torusVolume d).im = 0
    calc
      _ = ∫ y : Torus d, (spatialDerivative f y (u y)).im ∂torusVolume d := by
        simpa only [RCLike.im_eq_complex_im] using (integral_im hint).symm
      _ = ∫ y : Torus d, spatialDerivative (fun x => (f x).im) y (u y)
          ∂torusVolume d :=
        integral_congr_ae (Eventually.of_forall fun y => (hIm y).symm)
      _ = 0 := htests _ him

/-- The displayed coordinate-coefficient formula has an integrable
integrand for every actual velocity class. -/
theorem velocityFourierCoefficient_integrable {d : ℕ} (u : VelocityL2 d)
    (i : Fin d) (k : TorusFrequency d) :
    Integrable (fun y : Torus d => UnitAddTorus.mFourier (-k) y * (u y i : ℂ))
      (torusVolume d) := by
  apply (torusFourierCoefficient_integrable (velocityComplexCoordinate i u) k).congr
  filter_upwards [velocityComplexCoordinate_coeFn_ae i u] with y hy
  simp only [hy, smul_eq_mul]

/-- Each Fourier coefficient of an actual solenoidal velocity is transverse
to its frequency. The identity includes frequency zero and imposes no mean
condition. -/
theorem solenoidal_velocityFourierCoefficient_transverse {d : ℕ}
    (u : VelocityL2 d) (hu : u ∈ solenoidalSubspace d) (k : TorusFrequency d) :
    (∑ i : Fin d, (k i : ℂ) * velocityFourierCoefficient u i k) = 0 := by
  have hzero := integral_spatialDerivative_complex_eq_zero_of_solenoidal u hu
    (UnitAddTorus.mFourier (-k)) (torusFourierMode_contDiff_lift (-k))
  have hcoord (i : Fin d) : Integrable (fun y : Torus d => (k i : ℂ) *
      (UnitAddTorus.mFourier (-k) y * (u y i : ℂ))) (torusVolume d) :=
    (velocityFourierCoefficient_integrable u i k).const_mul (k i : ℂ)
  have hpoint (y : Torus d) :
      spatialDerivative (UnitAddTorus.mFourier (-k)) y (u y) =
        -(2 * (Real.pi : ℂ) * Complex.I) *
          ∑ i : Fin d, (k i : ℂ) * (UnitAddTorus.mFourier (-k) y * (u y i : ℂ)) := by
    rw [spatialDerivative_torusFourierMode_apply]
    simp only [Pi.neg_apply, Int.cast_neg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  have hexpand :
      (∫ y : Torus d, spatialDerivative (UnitAddTorus.mFourier (-k)) y (u y)
        ∂torusVolume d) =
      -(2 * (Real.pi : ℂ) * Complex.I) *
        ∑ i : Fin d, (k i : ℂ) * velocityFourierCoefficient u i k := by
    calc
      _ = ∫ y : Torus d, -(2 * (Real.pi : ℂ) * Complex.I) *
          ∑ i : Fin d, (k i : ℂ) * (UnitAddTorus.mFourier (-k) y * (u y i : ℂ))
            ∂torusVolume d := integral_congr_ae (Eventually.of_forall hpoint)
      _ = -(2 * (Real.pi : ℂ) * Complex.I) *
          ∑ i : Fin d, ∫ y : Torus d, (k i : ℂ) *
            (UnitAddTorus.mFourier (-k) y * (u y i : ℂ)) ∂torusVolume d := by
        rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _hi => hcoord i)]
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        rw [integral_const_mul, ← velocityFourierCoefficient_eq_integral]
  have hfactor : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact (mul_eq_zero.mp (hexpand.symm.trans hzero)).resolve_left hfactor

/-- A finite sum commutes with the descended derivative when every
summand has its actual smooth Euclidean lift. -/
theorem spatialDerivative_finsetSum_apply {d : ℕ} {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → Torus d → F)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (fun x : SpatialVector d => f i (torusProjection d x)))
    (y : Torus d) (v : SpatialVector d) :
    spatialDerivative (fun x => ∑ i ∈ s, f i x) y v =
      ∑ i ∈ s, spatialDerivative (f i) y v := by
  have hderiv (i : ι) (hi : i ∈ s) :
      HasFDerivAt (fun x : SpatialVector d => f i (torusProjection d x))
        (spatialDerivative (f i) y) (torusRepresentative y) := by
    simpa only [torusProjection_representative] using
      spatialDerivative_hasFDerivAt (f i) (hf i hi) (torusRepresentative y)
  have hsum : HasFDerivAt (fun x : SpatialVector d => ∑ i ∈ s, f i (torusProjection d x))
      (∑ i ∈ s, spatialDerivative (f i) y) (torusRepresentative y) :=
    HasFDerivAt.fun_sum hderiv
  change (fderiv ℝ (fun x : SpatialVector d => ∑ i ∈ s, f i (torusProjection d x))
    (torusRepresentative y)) v = _
  rw [hsum.fderiv, ContinuousLinearMap.sum_apply]

/-- The derivative of the finite scalar Fourier polynomial is the actual
finite sum of the coefficient-weighted mode derivatives. -/
theorem spatialDerivative_torusFourierPolynomial_apply {d : ℕ}
    (s : Finset (TorusFrequency d)) (c : TorusFrequency d → ℂ)
    (y : Torus d) (v : SpatialVector d) :
    spatialDerivative (torusFourierPolynomial s c) y v =
      ∑ k ∈ s, c k * spatialDerivative (UnitAddTorus.mFourier k) y v := by
  have heq : (torusFourierPolynomial s c : Torus d → ℂ) =
      fun x => ∑ k ∈ s, c k * UnitAddTorus.mFourier k x := by
    funext x
    exact torusFourierPolynomial_apply s c x
  rw [heq, spatialDerivative_finsetSum_apply s
    (fun k x => c k * UnitAddTorus.mFourier k x)
    (fun k _hk => contDiff_const.mul (torusFourierMode_contDiff_lift k))]
  apply Finset.sum_congr rfl
  intro k _hk
  exact spatialDerivative_comp_continuousLinearMap
    (ContinuousLinearMap.mul ℝ ℂ (c k)) (UnitAddTorus.mFourier k)
    (torusFourierMode_contDiff_lift k) y v

/-- Each component of the real vector polynomial is the real part of its
corresponding scalar Fourier polynomial. -/
theorem velocityFourierPolynomial_component {d : ℕ} (s : Finset (TorusFrequency d))
    (c : Fin d → TorusFrequency d → ℂ) (y : Torus d) (i : Fin d) :
    velocityFourierPolynomial s c y i = (torusFourierPolynomial s (c i) y).re := by
  classical
  change (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ)
    (∑ j : Fin d, realFourierCoordinate j (torusFourierPolynomial s (c j) y)) = _
  simp [map_sum, realFourierCoordinate_apply, PiLp.single_apply]

/-- A finite real Fourier polynomial with transverse complex coefficients
has pointwise zero divergence. No conjugacy or frequency-symmetry premise
is needed, because the actual field is formed by taking real parts. -/
theorem velocityFourierPolynomial_divergence_free_of_transverse {d : ℕ}
    (s : Finset (TorusFrequency d)) (c : Fin d → TorusFrequency d → ℂ)
    (hc : ∀ k ∈ s, (∑ i : Fin d, (k i : ℂ) * c i k) = 0)
    (y : Torus d) :
    spatialDivergence (velocityFourierPolynomial s c) y = 0 := by
  have hcomponent (i : Fin d) :
      (spatialDerivative (velocityFourierPolynomial s c) y
        (EuclideanSpace.single i (1 : ℝ))) i =
      (∑ k ∈ s, c i k *
        ((2 * (Real.pi : ℂ) * Complex.I) * UnitAddTorus.mFourier k y * (k i : ℂ))).re := by
    rw [← spatialDerivative_component_apply _
      (velocityFourierPolynomial_contDiff_lift s c) i]
    have heq : (fun x : Torus d => velocityFourierPolynomial s
        c x i) = fun x => (torusFourierPolynomial s (c i) x).re := by
      funext x
      exact velocityFourierPolynomial_component s c x i
    rw [heq]
    have hreal : spatialDerivative (fun x : Torus d =>
        (torusFourierPolynomial s (c i) x).re) y (EuclideanSpace.single i (1 : ℝ)) =
        (spatialDerivative (torusFourierPolynomial s (c i)) y
          (EuclideanSpace.single i (1 : ℝ))).re :=
      spatialDerivative_comp_continuousLinearMap Complex.reCLM
        (torusFourierPolynomial s (c i))
        (torusFourierPolynomial_contDiff_lift s (c i)) y (EuclideanSpace.single i (1 : ℝ))
    rw [hreal]
    rw [spatialDerivative_torusFourierPolynomial_apply]
    simp only [spatialDerivative_torusFourierMode_single]
  have hcomplex :
      (∑ i : Fin d, ∑ k ∈ s, c i k *
        ((2 * (Real.pi : ℂ) * Complex.I) * UnitAddTorus.mFourier k y * (k i : ℂ))) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    calc
      _ = ((2 * (Real.pi : ℂ) * Complex.I) * UnitAddTorus.mFourier k y) *
          ∑ i : Fin d, (k i : ℂ) * c i k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = 0 := by rw [hc k hk, mul_zero]
  have hre := congrArg Complex.re hcomplex
  change ∑ i : Fin d, (spatialDerivative
    (velocityFourierPolynomial s c) y
      (EuclideanSpace.single i (1 : ℝ))) i = 0
  simp only [hcomponent]
  simpa only [Complex.re_sum, Complex.zero_re] using hre

/-- Every finite Fourier approximation of a solenoidal velocity is an
actual smooth field with pointwise zero spatial divergence. -/
theorem velocityFourierPolynomial_divergence_free {d : ℕ}
    (u : VelocityL2 d) (hu : u ∈ solenoidalSubspace d)
    (s : Finset (TorusFrequency d)) (y : Torus d) :
    spatialDivergence (velocityFourierPolynomial s (velocityFourierCoefficient u)) y = 0 :=
  velocityFourierPolynomial_divergence_free_of_transverse s (velocityFourierCoefficient u)
    (fun k _hk => solenoidal_velocityFourierCoefficient_transverse u hu k) y

/-- The actual L² class of every finite Fourier approximation stays inside
the previously defined gradient-kernel solenoidal subspace. -/
theorem velocityFourierApproximation_mem_solenoidal {d : ℕ}
    (u : VelocityL2 d) (hu : u ∈ solenoidalSubspace d)
    (s : Finset (TorusFrequency d)) :
    velocityFourierApproximation u s ∈ solenoidalSubspace d := by
  exact smooth_divergenceFree_mem_solenoidal
    (velocityFourierPolynomial s (velocityFourierCoefficient u))
    (velocityFourierPolynomial_contDiff_lift s (velocityFourierCoefficient u))
    (velocityFourierPolynomial_divergence_free u hu s)

end AdmissibleEuler

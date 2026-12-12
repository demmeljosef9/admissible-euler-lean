module

public import AdmissibleEuler.SpatialIntegrals
public import AdmissibleEuler.TorusDerivative
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite Fourier approximation in the actual velocity space

Mathlib's multivariate Fourier theorem uses normalized Haar measure on each
circle. The first two lemmas identify that measure with the unit-period
product volume used throughout this project. The scalar Fourier theorem is
then transported to that exact measure.

A real Euclidean-valued velocity is complexified coordinate by coordinate.
Its scalar Fourier polynomials are mapped back by real coordinate
inclusions and added. The resulting fields are genuine finite sums of
Fourier modes, their Euclidean lifts are smooth, and their actual
`VelocityL2` classes converge to the original velocity. All coefficient
integrals are integrable, and all identifications of L² representatives are
almost-everywhere equalities.

The frequency zero is retained, and no zero-mean condition or dimension
bound is imposed. This supplies finite-mode approximation in the ambient
velocity space. It does not yet prove preservation of the solenoidal
subspace, the Fourier characterization of that subspace, a Galerkin
evolution equation, or the paper's existence theorem.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped BigOperators ENNReal ContDiff Topology

/-- At period one, ordinary circle volume and normalized Haar measure agree.
-/
theorem unitCircle_volume_eq_haar :
    (volume : Measure (AddCircle (1 : ℝ))) =
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) := by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))

/-- Exact normalization of the product measure used by the multivariate
Fourier basis. This is an equality of genuine measures. -/
theorem torusVolume_eq_fourierProduct (d : ℕ) :
    torusVolume d = Measure.pi (fun _ : Fin d =>
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))) := by
  simp only [torusVolume, unitCircle_volume_eq_haar]

/-- All integer frequencies, including the constant mode. -/
abbrev TorusFrequency (d : ℕ) := Fin d → ℤ

/-- Scalar complex L² for the same torus and measure as `VelocityL2`. -/
abbrev ScalarTorusL2 (d : ℕ) := Lp ℂ 2 (torusVolume d)

/-- A Fourier monomial in the actual scalar L² space. -/
def torusFourierLp {d : ℕ} (k : TorusFrequency d) : ScalarTorusL2 d :=
  ContinuousMap.toLp 2 (torusVolume d) ℂ (UnitAddTorus.mFourier k)

theorem torusFourierLp_coeFn_ae {d : ℕ} (k : TorusFrequency d) :
    (torusFourierLp k : Torus d → ℂ) =ᵐ[torusVolume d] UnitAddTorus.mFourier k :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℂ)
    (UnitAddTorus.mFourier k)

/-- Fourier coefficients with the project's explicit volume measure. -/
def torusFourierCoefficient {d : ℕ} (f : Torus d → ℂ) (k : TorusFrequency d) : ℂ :=
  ∫ x : Torus d, UnitAddTorus.mFourier (-k) x • f x ∂torusVolume d

/-- The coefficient of an actual L² class is a genuine integrable product.
-/
theorem torusFourierCoefficient_integrable {d : ℕ} (f : ScalarTorusL2 d)
    (k : TorusFrequency d) :
    Integrable (fun x : Torus d => UnitAddTorus.mFourier (-k) x • f x)
      (torusVolume d) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (torusFourierLp k) f).congr
  filter_upwards [torusFourierLp_coeFn_ae k] with x hx
  simp only [RCLike.inner_apply, hx, UnitAddTorus.mFourier_neg, smul_eq_mul]
  exact mul_comm _ _

private theorem hasSum_torusFourier_of_measure_eq {d : ℕ}
    (μ : Measure (Torus d)) [IsFiniteMeasure μ]
    (hμ : μ = Measure.pi (fun _ : Fin d =>
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))))
    (f : Lp ℂ 2 μ) :
    HasSum (fun k : TorusFrequency d =>
      (∫ x : Torus d, UnitAddTorus.mFourier (-k) x • f x ∂μ) •
        ContinuousMap.toLp 2 μ ℂ (UnitAddTorus.mFourier k)) f := by
  subst μ
  exact UnitAddTorus.hasSum_mFourier_series_L2 f

/-- Mathlib's Hilbert-basis convergence theorem, with its Haar product
replaced by the proved-equal actual torus volume. -/
theorem hasSum_torusFourier {d : ℕ} (f : ScalarTorusL2 d) :
    HasSum (fun k : TorusFrequency d =>
      torusFourierCoefficient f k • torusFourierLp k) f := by
  exact hasSum_torusFourier_of_measure_eq (torusVolume d)
    (torusVolume_eq_fourierProduct d) f

/-- A finite scalar Fourier polynomial as an actual continuous torus field.
-/
def torusFourierPolynomial {d : ℕ} (s : Finset (TorusFrequency d))
    (c : TorusFrequency d → ℂ) : C(Torus d, ℂ) :=
  ∑ k ∈ s, c k • UnitAddTorus.mFourier k

theorem torusFourierPolynomial_apply {d : ℕ} (s : Finset (TorusFrequency d))
    (c : TorusFrequency d → ℂ) (x : Torus d) :
    torusFourierPolynomial s c x = ∑ k ∈ s, c k * UnitAddTorus.mFourier k x := by
  simp only [torusFourierPolynomial, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]

/-- The actual L² embedding of a Fourier polynomial is the corresponding
finite linear combination of the L² monomials. -/
theorem torusFourierPolynomial_toLp {d : ℕ} (s : Finset (TorusFrequency d))
    (c : TorusFrequency d → ℂ) :
    ContinuousMap.toLp 2 (torusVolume d) ℂ (torusFourierPolynomial s c) =
      ∑ k ∈ s, c k • torusFourierLp k := by
  simp only [torusFourierPolynomial, map_sum, map_smul, torusFourierLp]

/-- The scalar polynomial classes converge along the directed set of all
finite frequency sets. No summability stronger than L² is required. -/
theorem torusFourierPolynomial_tendsto {d : ℕ} (f : ScalarTorusL2 d) :
    Tendsto (fun s : Finset (TorusFrequency d) =>
      ContinuousMap.toLp 2 (torusVolume d) ℂ
        (torusFourierPolynomial s (torusFourierCoefficient f))) atTop (𝓝 f) := by
  have h : Tendsto (fun s : Finset (TorusFrequency d) =>
      ∑ k ∈ s, torusFourierCoefficient f k • torusFourierLp k) atTop (𝓝 f) :=
    hasSum_torusFourier f
  simpa only [torusFourierPolynomial_toLp] using h

/-- A Fourier monomial has its actual smooth periodic Euclidean lift.
Smoothness follows from its exponential formula on the quotient projection.
-/
theorem torusFourierMode_contDiff_lift {d : ℕ} (k : TorusFrequency d) :
    ContDiff ℝ ∞ (fun x : SpatialVector d =>
      UnitAddTorus.mFourier k (torusProjection d x)) := by
  change ContDiff ℝ ∞ (fun x : SpatialVector d =>
    ∏ i : Fin d, fourier (k i) (x i : AddCircle (1 : ℝ)))
  simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  apply contDiff_prod
  intro i _hi
  have hcoord : ContDiff ℝ ∞ (fun x : SpatialVector d => (x i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul hcoord).cexp

/-- Every finite Fourier polynomial has a smooth actual Euclidean lift. -/
theorem torusFourierPolynomial_contDiff_lift {d : ℕ}
    (s : Finset (TorusFrequency d)) (c : TorusFrequency d → ℂ) :
    ContDiff ℝ ∞ (fun x : SpatialVector d =>
      torusFourierPolynomial s c (torusProjection d x)) := by
  simp only [torusFourierPolynomial_apply]
  exact ContDiff.sum fun k _hk => contDiff_const.mul (torusFourierMode_contDiff_lift k)

/-- Complexification of one real Euclidean coordinate, acting on actual L²
classes by composition with a continuous linear map. -/
def velocityComplexCoordinate {d : ℕ} (i : Fin d) :
    VelocityL2 d →L[ℝ] ScalarTorusL2 d :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ)).compLpL
    2 (torusVolume d)

theorem velocityComplexCoordinate_coeFn_ae {d : ℕ} (i : Fin d) (u : VelocityL2 d) :
    (velocityComplexCoordinate i u : Torus d → ℂ) =ᵐ[torusVolume d]
      fun x => (u x i : ℂ) := by
  exact (Complex.ofRealCLM.comp
    (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ)).coeFn_compLpL u

/-- The real part of a complex scalar, inserted along one Euclidean basis
vector. It is linear over ℝ, as required by the actual velocity space. -/
def realFourierCoordinate {d : ℕ} (i : Fin d) : ℂ →L[ℝ] SpatialVector d :=
  Complex.reCLM.smulRight (EuclideanSpace.single i (1 : ℝ))

theorem realFourierCoordinate_apply {d : ℕ} (i : Fin d) (z : ℂ) :
    realFourierCoordinate i z = z.re • EuclideanSpace.single i (1 : ℝ) := rfl

/-- The real coordinate inclusions reconstruct the same velocity L² class.
This explicitly uses almost-everywhere representative identities. -/
theorem sum_realFourierCoordinate_velocity {d : ℕ} (u : VelocityL2 d) :
    (∑ i : Fin d, (realFourierCoordinate i).compLpL 2 (torusVolume d)
      (velocityComplexCoordinate i u)) = u := by
  classical
  have heach (i : Fin d) :
      ((realFourierCoordinate i).compLpL 2 (torusVolume d)
        (velocityComplexCoordinate i u) : Torus d → SpatialVector d) =ᵐ[torusVolume d]
          fun x => (u x i) • EuclideanSpace.single i (1 : ℝ) := by
    filter_upwards [(realFourierCoordinate i).coeFn_compLpL (velocityComplexCoordinate i u),
      velocityComplexCoordinate_coeFn_ae i u] with x hx hcoord
    rw [hx, hcoord, realFourierCoordinate_apply, Complex.ofReal_re]
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : Fin d => (realFourierCoordinate i).compLpL 2 (torusVolume d)
      (velocityComplexCoordinate i u)), ae_all_iff.2 heach] with x hsum hx
  rw [hsum]
  calc
    (∑ i : Fin d, (realFourierCoordinate i).compLpL 2 (torusVolume d)
      (velocityComplexCoordinate i u) x) =
        ∑ i : Fin d, (u x i) • EuclideanSpace.single i (1 : ℝ) :=
      Finset.sum_congr rfl fun i _hi => hx i
    _ = u x := by
      ext j
      change (EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ)
        (∑ i : Fin d, (u x i) • EuclideanSpace.single i (1 : ℝ)) = u x j
      simp [map_sum, PiLp.single_apply]

/-- A finite real vector Fourier polynomial, with the displayed complex
coefficients used only to describe real coordinate trigonometric sums. -/
def velocityFourierPolynomial {d : ℕ} (s : Finset (TorusFrequency d))
    (c : Fin d → TorusFrequency d → ℂ) : C(Torus d, SpatialVector d) where
  toFun x := ∑ i : Fin d, realFourierCoordinate i (torusFourierPolynomial s (c i) x)
  continuous_toFun := continuous_finsetSum Finset.univ fun i _hi =>
    (realFourierCoordinate i).continuous.comp (torusFourierPolynomial s (c i)).continuous

theorem velocityFourierPolynomial_contDiff_lift {d : ℕ}
    (s : Finset (TorusFrequency d)) (c : Fin d → TorusFrequency d → ℂ) :
    ContDiff ℝ ∞ (fun x : SpatialVector d =>
      velocityFourierPolynomial s c (torusProjection d x)) := by
  change ContDiff ℝ ∞ (fun x : SpatialVector d => ∑ i : Fin d,
    realFourierCoordinate i (torusFourierPolynomial s (c i) (torusProjection d x)))
  exact ContDiff.sum fun i _hi => (realFourierCoordinate i).contDiff.comp
    (torusFourierPolynomial_contDiff_lift s (c i))

/-- Passing the real vector polynomial into the actual velocity Hilbert
space agrees with the sum of the scalar L² coordinate inclusions. -/
theorem velocityFourierPolynomial_toLp {d : ℕ} (s : Finset (TorusFrequency d))
    (c : Fin d → TorusFrequency d → ℂ) :
    continuousFieldL2 (velocityFourierPolynomial s c) (velocityFourierPolynomial s c).continuous =
      ∑ i : Fin d, (realFourierCoordinate i).compLpL 2 (torusVolume d)
        (ContinuousMap.toLp 2 (torusVolume d) ℂ (torusFourierPolynomial s (c i))) := by
  classical
  have heach (i : Fin d) :
      ((realFourierCoordinate i).compLpL 2 (torusVolume d)
        (ContinuousMap.toLp 2 (torusVolume d) ℂ (torusFourierPolynomial s (c i))) :
          Torus d → SpatialVector d) =ᵐ[torusVolume d]
            fun x => realFourierCoordinate i (torusFourierPolynomial s (c i) x) := by
    filter_upwards [(realFourierCoordinate i).coeFn_compLpL
      (ContinuousMap.toLp 2 (torusVolume d) ℂ (torusFourierPolynomial s (c i))),
      ContinuousMap.coeFn_toLp (p := 2) (μ := torusVolume d) (𝕜 := ℂ)
        (torusFourierPolynomial s (c i))] with x hx hpoly
    rw [hx, hpoly]
  apply Lp.ext
  filter_upwards [continuousFieldL2_coeFn_ae (velocityFourierPolynomial s c)
    (velocityFourierPolynomial s c).continuous,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin d =>
      (realFourierCoordinate i).compLpL 2 (torusVolume d)
        (ContinuousMap.toLp 2 (torusVolume d) ℂ (torusFourierPolynomial s (c i)))),
    ae_all_iff.2 heach] with x hx hsum hcoords
  rw [hx, hsum]
  change (∑ i : Fin d, realFourierCoordinate i (torusFourierPolynomial s (c i) x)) = _
  exact Finset.sum_congr rfl fun i _hi => (hcoords i).symm

/-- The actual Fourier coefficients of each real velocity coordinate. -/
def velocityFourierCoefficient {d : ℕ} (u : VelocityL2 d) (i : Fin d)
    (k : TorusFrequency d) : ℂ :=
  torusFourierCoefficient (velocityComplexCoordinate i u) k

theorem velocityFourierCoefficient_eq_integral {d : ℕ} (u : VelocityL2 d)
    (i : Fin d) (k : TorusFrequency d) :
    velocityFourierCoefficient u i k =
      ∫ x : Torus d, UnitAddTorus.mFourier (-k) x * (u x i : ℂ) ∂torusVolume d := by
  unfold velocityFourierCoefficient torusFourierCoefficient
  apply integral_congr_ae
  filter_upwards [velocityComplexCoordinate_coeFn_ae i u] with x hx
  simp only [hx, smul_eq_mul]

/-- The canonical finite-mode approximation as an element of the actual
real velocity Hilbert space. -/
def velocityFourierApproximation {d : ℕ} (u : VelocityL2 d)
    (s : Finset (TorusFrequency d)) : VelocityL2 d :=
  continuousFieldL2 (velocityFourierPolynomial s (velocityFourierCoefficient u))
    (velocityFourierPolynomial s (velocityFourierCoefficient u)).continuous

theorem velocityFourierApproximation_coeFn_ae {d : ℕ} (u : VelocityL2 d)
    (s : Finset (TorusFrequency d)) :
    (velocityFourierApproximation u s : Torus d → SpatialVector d) =ᵐ[torusVolume d]
      velocityFourierPolynomial s (velocityFourierCoefficient u) :=
  continuousFieldL2_coeFn_ae _ _

/-- Genuine finite-mode convergence to every actual real Euclidean-valued
L² velocity. The approximating fields have the smooth lifts proved above;
no solenoidal-preservation or evolution theorem is assumed. -/
theorem velocityFourierApproximation_tendsto {d : ℕ} (u : VelocityL2 d) :
    Tendsto (velocityFourierApproximation u) atTop (𝓝 u) := by
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _hi =>
    (((realFourierCoordinate i).compLpL 2 (torusVolume d)).continuous.tendsto
      (velocityComplexCoordinate i u)).comp
        (torusFourierPolynomial_tendsto (velocityComplexCoordinate i u)))
  rw [sum_realFourierCoordinate_velocity u] at hsum
  have heq : velocityFourierApproximation u = fun s : Finset (TorusFrequency d) =>
      ∑ i : Fin d, (realFourierCoordinate i).compLpL 2 (torusVolume d)
        (ContinuousMap.toLp 2 (torusVolume d) ℂ
          (torusFourierPolynomial s (torusFourierCoefficient (velocityComplexCoordinate i u)))) := by
    funext s
    exact velocityFourierPolynomial_toLp s (velocityFourierCoefficient u)
  rw [heq]
  exact hsum

end AdmissibleEuler

module

public import AdmissibleEuler.FourierTestApproximation
public import AdmissibleEuler.GalerkinTrajectories
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The actual smooth Fourier tests in finite Galerkin spaces

For each peak-kernel index, one finite Galerkin space contains every
nonnegative-time slice of every regularized divergence-free test. The
frequency set comes from that actual kernel, and transversality is derived
from the already defined distributional solenoidal subspace.

Smooth time-dependent fields are differentiated as actual continuous-map
and L²-valued paths. A pointwise fundamental-theorem identity is first
lifted to the Banach space of continuous torus fields; composition with the
actual L² embedding then gives the L² derivative. No differentiability or
finite-space membership assumption is added to the source test class.

The global projected path agrees with the raw test only on nonnegative
time. This respects the source convention, which does not require the
negative-time extension to be divergence free. Derivative agreement at
zero uses uniqueness of a right derivative, not an additional extension
condition.

The integrated time-dependent Galerkin weak equation, with its projected
initial datum, remains a separate next step. It is not asserted here.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set FourierTestApproximation
open scoped BigOperators ContDiff Topology

private theorem hasDerivAt_const_add_intervalIntegral_real
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (D : ℝ → H) (hD : Continuous D) (v : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => v + ∫ r in (0 : ℝ)..s, D r) (D t) t := by
  have hInt : IntervalIntegrable D volume (0 : ℝ) t := hD.intervalIntegrable 0 t
  have hder : HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..s, D r) (D t) t :=
    intervalIntegral.integral_hasDerivAt_right hInt
      (hD.aestronglyMeasurable (μ := volume)).stronglyMeasurableAtFilter hD.continuousAt
  have h := (hasDerivAt_const t v).add hder
  simpa only [Pi.add_def, zero_add] using h

private theorem hasDerivAt_clm_comp_real
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => L (f s)) (L f') t := by
  have hL : HasFDerivAt (fun x : E => L x) L (f t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E) (F := F) L
  have h := (hL.comp_hasDerivAt t hf :)
  simpa only [Function.comp_def] using h

private theorem hasDerivAt_eq_on_Ici_real
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : ℝ → H} {f' g' : H} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (heq : ∀ s ∈ Set.Ici (0 : ℝ), g s = f s) (ht : 0 ≤ t) :
    f' = g' := by
  have hwithin : HasDerivWithinAt g f' (Set.Ici (0 : ℝ)) t :=
    hf.hasDerivWithinAt.congr_of_mem heq ht
  exact (hwithin.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
    (hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht))

/-- The actual L²-valued path of a smooth space-time field. -/
def smoothTestL2 {d : ℕ} (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsSmoothSpaceTime φ) (t : ℝ) : VelocityL2 d :=
  ContinuousMap.toLp 2 (torusVolume d) ℝ (timeVectorField φ hφ.continuous t)

/-- The L² class of the actual time derivative of the same field. -/
def smoothTestDerivativeL2 {d : ℕ} (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsSmoothSpaceTime φ) (t : ℝ) : VelocityL2 d :=
  ContinuousMap.toLp 2 (torusVolume d) ℝ
    (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous φ hφ) t)

/-- The continuous-map path has its actual pointwise time derivative as
its Banach-space derivative. The primitive identity supplies the required
uniform topology, without an assumed uniform differentiability premise. -/
theorem timeVectorField_hasDerivAt {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) (t : ℝ) :
    HasDerivAt (timeVectorField φ hφ.continuous)
      (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous φ hφ) t) t := by
  let F : C(ℝ, C(Torus d, SpatialVector d)) := timeVectorField φ hφ.continuous
  let D : C(ℝ, C(Torus d, SpatialVector d)) :=
    timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous φ hφ)
  have hprimitive (s : ℝ) : F s = F 0 + ∫ r in (0 : ℝ)..s, D r := by
    apply ContinuousMap.ext
    intro x
    have hD : IntervalIntegrable (D : ℝ → C(Torus d, SpatialVector d))
        volume (0 : ℝ) s := D.continuous.intervalIntegrable 0 s
    have heval := (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm
      (μ := volume) hD
    have hpoint : Continuous (fun r : ℝ => timeDerivative φ r x) :=
      (timeDerivative_joint_continuous φ hφ).comp (continuous_id.prodMk continuous_const)
    have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r (_hr : r ∈ Set.uIcc (0 : ℝ) s) => timeDerivative_hasDerivAt φ hφ r x)
      (hpoint.intervalIntegrable 0 s)
    change φ s x = φ 0 x + (∫ r in (0 : ℝ)..s, D r) x
    change (∫ r in (0 : ℝ)..s, timeDerivative φ r x) =
      (∫ r in (0 : ℝ)..s, D r) x at heval
    rw [← heval, hfund]
    abel
  have hder : HasDerivAt (fun s : ℝ => F 0 + ∫ r in (0 : ℝ)..s, D r) (D t) t := by
    exact (hasDerivAt_const_add_intervalIntegral_real
      (H := C(Torus d, SpatialVector d)) D D.continuous (F 0) t :)
  have heq : (fun s : ℝ => F 0 + ∫ r in (0 : ℝ)..s, D r) = F :=
    funext fun s => (hprimitive s).symm
  rw [heq] at hder
  exact hder

/-- The actual L² path is norm continuous. -/
theorem smoothTestL2_continuous {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) :
    Continuous (smoothTestL2 φ hφ) :=
  (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
    (timeVectorField φ hφ.continuous).continuous

/-- The path of actual derivative classes is norm continuous as well. -/
theorem smoothTestDerivativeL2_continuous {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) :
    Continuous (smoothTestDerivativeL2 φ hφ) :=
  (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
    (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous φ hφ)).continuous

/-- Composition with the genuine continuous-map-to-L² embedding proves
actual L² time differentiability, including at the initial time. -/
theorem smoothTestL2_hasDerivAt {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) (t : ℝ) :
    HasDerivAt (smoothTestL2 φ hφ) (smoothTestDerivativeL2 φ hφ t) t := by
  change HasDerivAt
    (fun s : ℝ => ContinuousMap.toLp 2 (torusVolume d) ℝ (timeVectorField φ hφ.continuous s))
    (ContinuousMap.toLp 2 (torusVolume d) ℝ
      (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous φ hφ) t)) t
  exact (hasDerivAt_clm_comp_real
    (E := C(Torus d, SpatialVector d)) (F := VelocityL2 d)
    (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ)
    (timeVectorField_hasDerivAt φ hφ t) :)

/-- The test at a nonnegative time, in the actual solenoidal Hilbert space.
The membership proof uses periodic integration by parts. -/
def smoothTestSolenoidal {d : ℕ} (φ : ℝ → Torus d → SpatialVector d)
    (hφ : IsDivergenceFreeTest φ) (t : ℝ) (ht : 0 ≤ t) : SolenoidalL2 d :=
  ⟨smoothTestL2 φ hφ.1.1 t,
    smooth_divergenceFree_mem_solenoidal (φ t) (hφ.1.1.contDiff_space t) (hφ.2 t ht)⟩

/-- The Fourier coefficients of a smooth slice are those of its actual L²
class, using the proved almost-everywhere representative identity. -/
theorem smoothTestL2_fourierCoefficient {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ)
    (t : ℝ) (i : Fin d) (k : TorusFrequency d) :
    velocityFourierCoefficient (smoothTestL2 φ hφ t) i k =
      ∫ y : Torus d, UnitAddTorus.mFourier (-k) y * (φ t y i : ℂ) ∂torusVolume d := by
  rw [velocityFourierCoefficient_eq_integral]
  have hrep : (smoothTestL2 φ hφ t : Torus d → SpatialVector d) =ᵐ[torusVolume d] φ t :=
    continuousFieldL2_coeFn_ae (φ t) (timeVectorField φ hφ.continuous t).continuous
  apply integral_congr_ae
  filter_upwards [hrep] with y hy
  rw [hy]

private theorem mFourier_point_add {d : ℕ} (k : TorusFrequency d) (x y : Torus d) :
    UnitAddTorus.mFourier k (x + y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem mFourier_point_neg {d : ℕ} (k : TorusFrequency d) (y : Torus d) :
    UnitAddTorus.mFourier k (-y) = UnitAddTorus.mFourier (-k) y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply,
    smul_neg, neg_smul]

private theorem mFourier_point_sub {d : ℕ} (k : TorusFrequency d) (x y : Torus d) :
    UnitAddTorus.mFourier k (x - y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-k) y := by
  rw [sub_eq_add_neg, mFourier_point_add, mFourier_point_neg]

private theorem convolution_mFourier {d : ℕ} (k : TorusFrequency d)
    (f : Torus d → ℂ) (x : Torus d) :
    (∫ y : Torus d, UnitAddTorus.mFourier k y * f (x - y) ∂torusVolume d) =
      UnitAddTorus.mFourier k x *
        ∫ y : Torus d, UnitAddTorus.mFourier (-k) y * f y ∂torusVolume d := by
  letI : (torusVolume d).IsAddLeftInvariant := by
    change (Measure.pi (fun _ : Fin d =>
      (volume : Measure (AddCircle (1 : ℝ))))).IsAddLeftInvariant
    infer_instance
  letI : (torusVolume d).IsNegInvariant := by
    rw [torusVolume_eq_fourierProduct]
    let negHom : AddCircle (1 : ℝ) →+ AddCircle (1 : ℝ) :=
      { toFun := fun z => -z
        map_zero' := neg_zero
        map_add' := fun z w => neg_add z w }
    have hcircle : MeasurePreserving negHom
        (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
        (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
      AddMonoidHom.measurePreserving
        (f := negHom)
        (μ := (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))))
        (ν := (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))))
        continuous_neg neg_surjective rfl
    have hproduct := measurePreserving_pi
      (fun _ : Fin d => (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))))
      (fun _ : Fin d => (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))))
      (fun _ : Fin d => hcircle)
    have hneg : (fun y : Torus d => fun i : Fin d => negHom (y i)) =
        (fun y : Torus d => -y) := by
      funext y i
      rfl
    rw [hneg] at hproduct
    refine ⟨?_⟩
    simpa only [Measure.neg_def] using hproduct.map_eq
  calc
    _ = ∫ y : Torus d, UnitAddTorus.mFourier k (x - y) * f y ∂torusVolume d := by
      have h := integral_sub_left_eq_self
        (fun y : Torus d => UnitAddTorus.mFourier k y * f (x - y)) (torusVolume d) x
      simpa only [sub_sub_cancel] using h.symm
    _ = ∫ y : Torus d, UnitAddTorus.mFourier k x *
        (UnitAddTorus.mFourier (-k) y * f y) ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with y
      rw [mFourier_point_sub, mul_assoc]
    _ = _ := integral_const_mul _ _

private theorem convolution_eq_finite_modes {d : ℕ} (n : ℕ)
    (s : Finset (TorusFrequency d)) (a : TorusFrequency d → ℂ)
    (ha : ∀ y : Torus d, (peakKernel d n y : ℂ) =
      ∑ k ∈ s, a k * UnitAddTorus.mFourier k y)
    (f : Torus d → ℂ) (hf : Continuous f) (x : Torus d) :
    (∫ y : Torus d, (peakKernel d n y : ℂ) * f (x - y) ∂torusVolume d) =
      ∑ k ∈ s, (a k * ∫ y : Torus d, UnitAddTorus.mFourier (-k) y * f y ∂torusVolume d) *
        UnitAddTorus.mFourier k x := by
  have hInt (k : TorusFrequency d) : Integrable
      (fun y : Torus d => a k * (UnitAddTorus.mFourier k y * f (x - y)))
      (torusVolume d) := by
    have hcont := ((continuous_const : Continuous (fun _ : Torus d => a k)).mul
      ((UnitAddTorus.mFourier k).continuous.mul
        (hf.comp ((continuous_const : Continuous (fun _ : Torus d => x)).sub
          continuous_id))) :)
    have heq : ((fun _ : Torus d => a k) *
        ((UnitAddTorus.mFourier k : Torus d → ℂ) *
          (f ∘ ((fun _ : Torus d => x) - id)))) =
        (fun y : Torus d => a k * (UnitAddTorus.mFourier k y * f (x - y))) := by
      funext y
      rfl
    rw [heq] at hcont
    simpa only [integrableOn_univ] using
      hcont.continuousOn.integrableOn_compact (μ := torusVolume d) isCompact_univ
  calc
    _ = ∫ y : Torus d, ∑ k ∈ s, a k * (UnitAddTorus.mFourier k y * f (x - y))
        ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with y
      rw [ha y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = ∑ k ∈ s, ∫ y : Torus d, a k * (UnitAddTorus.mFourier k y * f (x - y))
        ∂torusVolume d := integral_finsetSum s (fun k _ => hInt k)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_const_mul, convolution_mFourier]
      ring

private theorem regularizedTest_fourier_formula {d : ℕ} (n : ℕ)
    (s : Finset (TorusFrequency d)) (a : TorusFrequency d → ℂ)
    (ha : ∀ y : Torus d, (peakKernel d n y : ℂ) =
      ∑ k ∈ s, a k * UnitAddTorus.mFourier k y)
    (φ : ℝ → Torus d → SpatialVector d)
    (hφ : Continuous (fun p : ℝ × Torus d => φ p.1 p.2)) :
    ∀ (t : ℝ) (x : Torus d), regularizedTest n φ t x =
      velocityFourierPolynomial s (fun i k => a k *
        ∫ y : Torus d, UnitAddTorus.mFourier (-k) y * (φ t y i : ℂ) ∂torusVolume d) x := by
  classical
  let c : ℝ → Fin d → TorusFrequency d → ℂ := fun t i k =>
    a k * ∫ y : Torus d, UnitAddTorus.mFourier (-k) y * (φ t y i : ℂ) ∂torusVolume d
  intro t x
  change regularizedTest n φ t x = velocityFourierPolynomial s (c t) x
  have ht : Continuous (φ t) := hφ.comp (continuous_const.prodMk continuous_id)
  have hInt : Integrable (fun y : Torus d => peakKernel d n y • φ t (x - y))
      (torusVolume d) := by
    have hc : Continuous (fun y : Torus d => peakKernel d n y • φ t (x - y)) :=
      (peakKernel_continuous d n).smul (ht.comp (continuous_const.sub continuous_id))
    simpa only [integrableOn_univ] using
      hc.continuousOn.integrableOn_compact (μ := torusVolume d) isCompact_univ
  have hcoord (i : Fin d) :
      (regularizedTest n φ t x) i = (torusFourierPolynomial s (c t i) x).re := by
    let L : SpatialVector d →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ)
    have hcomplex : ((regularizedTest n φ t x) i : ℂ) =
        torusFourierPolynomial s (c t i) x := by
      calc
        _ = L (∫ y : Torus d, peakKernel d n y • φ t (x - y) ∂torusVolume d) := rfl
        _ = ∫ y : Torus d, L (peakKernel d n y • φ t (x - y)) ∂torusVolume d :=
          (L.integral_comp_comm hInt).symm
        _ = ∫ y : Torus d, (peakKernel d n y : ℂ) * (φ t (x - y) i : ℂ)
            ∂torusVolume d := by
          apply integral_congr_ae
          filter_upwards with y
          change ((peakKernel d n y * (φ t (x - y)) i : ℝ) : ℂ) = _
          exact Complex.ofReal_mul _ _
        _ = _ := by
          simpa only [torusFourierPolynomial_apply, c] using
            convolution_eq_finite_modes n s a ha (fun y => (φ t y i : ℂ))
              (L.continuous.comp ht) x
    simpa only [Complex.ofReal_re] using congrArg Complex.re hcomplex
  calc
    _ = ∑ i : Fin d, (regularizedTest n φ t x) i • EuclideanSpace.single i (1 : ℝ) := by
      symm
      ext j
      change (EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ)
        (∑ i : Fin d, (regularizedTest n φ t x) i • EuclideanSpace.single i (1 : ℝ)) = _
      simp [map_sum, PiLp.single_apply]
    _ = ∑ i : Fin d, (torusFourierPolynomial s (c t i) x).re •
        EuclideanSpace.single i (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ => congrArg
        (fun r : ℝ => r • EuclideanSpace.single i (1 : ℝ)) (hcoord i)
    _ = _ := rfl

/-- The frequency support of the actual kernel gives one Galerkin index
for every nonnegative-time slice. The index depends only on the kernel
index and dimension, and the zero mode is retained. -/
theorem exists_galerkin_index_regularizedTest (d n : ℕ) :
    ∃ M : ℕ, ∀ (φ : ℝ → Torus d → SpatialVector d)
      (hφ : IsDivergenceFreeTest φ) (N : ℕ), M ≤ N → ∀ (t : ℝ) (ht : 0 ≤ t),
        smoothTestSolenoidal (regularizedTest n φ)
          (regularizedTest_isDivergenceFreeTest n hφ) t ht ∈ galerkinSubspace d N := by
  classical
  obtain ⟨s, a, ha⟩ := peakKernel_finite_fourier d n
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp (galerkinFrequencyBox_tendsto d)) s)
  refine ⟨M, ?_⟩
  intro φ hφ N hMN t ht
  apply finiteFourierSubspace_mono (hM N hMN)
  let u : SolenoidalL2 d := smoothTestSolenoidal φ hφ t ht
  let c : FourierCoefficientArray s := fun i k =>
    a k.val * velocityFourierCoefficient (u : VelocityL2 d) i k.val
  have hc : c ∈ transverseFourierCoefficients s := by
    intro k
    change (∑ i : Fin d, (k.val i : ℂ) *
      (a k.val * velocityFourierCoefficient (u : VelocityL2 d) i k.val)) = 0
    calc
      _ = a k.val * ∑ i : Fin d,
          (k.val i : ℂ) * velocityFourierCoefficient (u : VelocityL2 d) i k.val := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by
        rw [solenoidal_velocityFourierCoefficient_transverse (u : VelocityL2 d)
          u.property k.val, mul_zero]
  refine ⟨⟨c, hc⟩, ?_⟩
  apply Subtype.ext
  change (ContinuousMap.toLp 2 (torusVolume d) ℝ)
      (velocityFourierPolynomial s (extendFourierCoefficients s c)) =
    (ContinuousMap.toLp 2 (torusVolume d) ℝ)
      (timeVectorField (regularizedTest n φ)
        (regularizedTest_isSmoothSpaceTime n hφ.1.1).continuous t)
  apply congrArg (ContinuousMap.toLp 2 (torusVolume d) ℝ)
  have hext : velocityFourierPolynomial s (extendFourierCoefficients s c) =
      velocityFourierPolynomial s (fun i k => a k *
        ∫ y : Torus d, UnitAddTorus.mFourier (-k) y * (φ t y i : ℂ) ∂torusVolume d) := by
    apply velocityFourierPolynomial_congr_coefficients
    intro i k hk
    simp only [extendFourierCoefficients, dif_pos hk, c]
    change a k * velocityFourierCoefficient (smoothTestL2 φ hφ.1.1 t) i k = _
    rw [smoothTestL2_fourierCoefficient]
  rw [hext]
  apply ContinuousMap.ext
  intro x
  exact (regularizedTest_fourier_formula n s a ha φ hφ.1.1.continuous t x).symm

/-- The globally defined finite-space test path is the actual orthogonal
projection of the smooth L² path. No solenoidality is required at negative
times in this definition. -/
def projectedSmoothTest {d : ℕ} (N : ℕ)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ)
    (t : ℝ) : GalerkinSpace d N :=
  galerkinAmbientProjection d N (smoothTestL2 φ hφ t)

/-- The projected path has the projection of the actual derivative class
as its genuine finite-dimensional derivative. -/
theorem projectedSmoothTest_hasDerivAt {d : ℕ} (N : ℕ)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ) (t : ℝ) :
    HasDerivAt (projectedSmoothTest N φ hφ)
      (galerkinAmbientProjection d N (smoothTestDerivativeL2 φ hφ t)) t := by
  change HasDerivAt (fun s : ℝ => galerkinAmbientProjection d N (smoothTestL2 φ hφ s))
    (galerkinAmbientProjection d N (smoothTestDerivativeL2 φ hφ t)) t
  exact (hasDerivAt_clm_comp_real (E := VelocityL2 d) (F := GalerkinSpace d N)
    (galerkinAmbientProjection d N) (smoothTestL2_hasDerivAt φ hφ t) :)

/-- When the actual slice belongs to the finite space, the projection
leaves that same L² class unchanged. -/
theorem projectedSmoothTest_coe_of_mem {d N : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ)
    (t : ℝ) (ht : 0 ≤ t)
    (hmem : smoothTestSolenoidal φ hφ t ht ∈ galerkinSubspace d N) :
    ((projectedSmoothTest N φ hφ.1.1 t : SolenoidalL2 d) : VelocityL2 d) =
      smoothTestL2 φ hφ.1.1 t := by
  let u : SolenoidalL2 d := smoothTestSolenoidal φ hφ t ht
  change (((galerkinSubspace d N).orthogonalProjectionOnto
    (solenoidalProjection d (u : VelocityL2 d)) : SolenoidalL2 d) : VelocityL2 d) =
      (u : VelocityL2 d)
  rw [solenoidalProjection_coe]
  change (galerkinProjection d N u : VelocityL2 d) = (u : VelocityL2 d)
  rw [galerkinProjection_eq_self hmem]

/-- The actual smooth representative of the projected slice is the
original smooth field, not just an almost-everywhere equal field. -/
theorem projectedSmoothTest_representative_of_mem {d N : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ)
    (t : ℝ) (ht : 0 ≤ t)
    (hmem : smoothTestSolenoidal φ hφ t ht ∈ galerkinSubspace d N) :
    galerkinRepresentative d N (projectedSmoothTest N φ hφ.1.1 t) =
      timeVectorField φ hφ.1.1.continuous t := by
  letI : (torusVolume d).IsOpenPosMeasure := by
    change (Measure.pi (fun _ : Fin d =>
      (volume : Measure (AddCircle (1 : ℝ))))).IsOpenPosMeasure
    infer_instance
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (torusVolume d)
  rw [galerkinRepresentative_toLp]
  exact projectedSmoothTest_coe_of_mem φ hφ t ht hmem

/-- Agreement on the half-line forces agreement of the actual derivative
classes at every nonnegative time, including zero. The endpoint uses
uniqueness of the derivative within `Ici 0`. -/
theorem projectedSmoothTest_derivative_coe {d N : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ)
    (hmem : ∀ (t : ℝ) (ht : 0 ≤ t),
      smoothTestSolenoidal φ hφ t ht ∈ galerkinSubspace d N)
    (t : ℝ) (ht : 0 ≤ t) :
    ((galerkinAmbientProjection d N (smoothTestDerivativeL2 φ hφ.1.1 t) :
      SolenoidalL2 d) : VelocityL2 d) = smoothTestDerivativeL2 φ hφ.1.1 t := by
  let L : VelocityL2 d →L[ℝ] VelocityL2 d :=
    (solenoidalSubspace d).subtypeL.comp
      ((galerkinSubspace d N).subtypeL.comp (galerkinAmbientProjection d N))
  have h := (hasDerivAt_clm_comp_real (E := VelocityL2 d) (F := VelocityL2 d)
    L (f := smoothTestL2 φ hφ.1.1)
    (f' := smoothTestDerivativeL2 φ hφ.1.1 t) (t := t)
    (smoothTestL2_hasDerivAt φ hφ.1.1 t :) :)
  have hpath : HasDerivAt
      (fun s : ℝ => ((projectedSmoothTest N φ hφ.1.1 s : SolenoidalL2 d) : VelocityL2 d))
      (((galerkinAmbientProjection d N (smoothTestDerivativeL2 φ hφ.1.1 t) :
        SolenoidalL2 d) : VelocityL2 d)) t := by
    simpa only [Function.comp_def] using h
  have heq : ∀ s ∈ Set.Ici (0 : ℝ), smoothTestL2 φ hφ.1.1 s =
      ((projectedSmoothTest N φ hφ.1.1 s : SolenoidalL2 d) : VelocityL2 d) := by
    intro s hs
    exact (projectedSmoothTest_coe_of_mem φ hφ s hs (hmem s hs)).symm
  exact (hasDerivAt_eq_on_Ici_real (H := VelocityL2 d) hpath
    (smoothTestL2_hasDerivAt φ hφ.1.1 t) heq ht :)

/-- One finite spectral cutoff suffices for the same regularized field and
its actual time derivative on the entire nonnegative-time domain. These
properties are derived from the genuine source test, rather than required
as additional input. -/
theorem exists_regularizedTest_galerkin_path {d : ℕ} (n : ℕ)
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      let Ψ := regularizedTest n φ
      let hΨ := regularizedTest_isDivergenceFreeTest n hφ
      (∀ (t : ℝ) (ht : 0 ≤ t), smoothTestSolenoidal Ψ hΨ t ht ∈ galerkinSubspace d N) ∧
      (∀ (t : ℝ), 0 ≤ t →
        galerkinRepresentative d N (projectedSmoothTest N Ψ hΨ.1.1 t) =
          timeVectorField Ψ hΨ.1.1.continuous t) ∧
      ∀ (t : ℝ), 0 ≤ t →
        ((galerkinAmbientProjection d N (smoothTestDerivativeL2 Ψ hΨ.1.1 t) :
          SolenoidalL2 d) : VelocityL2 d) = smoothTestDerivativeL2 Ψ hΨ.1.1 t := by
  obtain ⟨M, hM⟩ := exists_galerkin_index_regularizedTest d n
  refine ⟨M, fun N hMN => ?_⟩
  let Ψ := regularizedTest n φ
  let hΨ := regularizedTest_isDivergenceFreeTest n hφ
  have hmem : ∀ (t : ℝ) (ht : 0 ≤ t),
      smoothTestSolenoidal Ψ hΨ t ht ∈ galerkinSubspace d N := hM φ hφ N hMN
  exact ⟨hmem,
    fun t ht => projectedSmoothTest_representative_of_mem Ψ hΨ t ht (hmem t ht),
    fun t ht => projectedSmoothTest_derivative_coe Ψ hΨ hmem t ht⟩

end AdmissibleEuler

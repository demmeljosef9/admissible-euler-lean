module

public import AdmissibleEuler.FourierTorus
public import AdmissibleEuler.SmoothTests
public import AdmissibleEuler.TorusIntegrationByParts
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine finite Fourier kernels for uniform test approximation

The peak is an explicit real trigonometric polynomial, strictly positive
everywhere and equal to its maximum one only at the torus origin. Its
normalized powers are actual finite Fourier kernels with integral one.
The pinned peak-function theorem is applied to continuous-map-valued
integrands. This gives uniform convergence over a compact parameter space
and the whole spatial torus, rather than only pointwise or L² convergence.

The full joint derivative of the actual periodic lift is descended and
differentiated under the integral with compact-domain bounds. Iteration
proves that regularization preserves full smoothness, while its time and
spatial derivatives satisfy the same convolution formula. Consequently
the fields and both derivatives converge uniformly on every compact time
set times the whole torus. Divergence and the original upper time cutoff
are preserved, and an actual finite Fourier formula is proved for each
regularized field with one frequency set for all times.

This uses normalized powers of an explicit trigonometric peak in place of
the paper's sharp Fourier cutoff for test approximation. It does not
identify these regularizations with the Galerkin orthogonal projections,
and it does not assert passage to the limiting Euler equation.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.FourierTestApproximation

open MeasureTheory Filter Set
open scoped BigOperators ComplexConjugate ContDiff Topology

private theorem coordinate_fourier_norm (z : AddCircle (1 : ℝ)) :
    ‖fourier 1 z‖ = 1 :=
  Circle.norm_coe _

private theorem coordinate_fourier_re_bounds (z : AddCircle (1 : ℝ)) :
    -1 ≤ (fourier 1 z).re ∧ (fourier 1 z).re ≤ 1 := by
  have h := Complex.abs_re_le_norm (fourier 1 z)
  rw [coordinate_fourier_norm] at h
  exact abs_le.mp h

private theorem coordinate_fourier_re_eq_one_iff (z : AddCircle (1 : ℝ)) :
    (fourier 1 z).re = 1 ↔ z = 0 := by
  constructor
  · intro h
    have him : (fourier 1 z).im = 0 := Complex.abs_re_eq_norm.mp (by
      rw [h, coordinate_fourier_norm]
      norm_num)
    have heq : fourier 1 z = fourier 1 (0 : AddCircle (1 : ℝ)) := by
      rw [fourier_eval_zero]
      exact Complex.ext h him
    rw [fourier_one, fourier_one] at heq
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext heq)
  · rintro rfl
    simp only [fourier_eval_zero, Complex.one_re]

/-- A dimension-independent construction, including the zero-dimensional
torus. Its denominator is always strictly positive. -/
def torusPeak (d : ℕ) (y : Torus d) : ℝ :=
  1 - (∑ i : Fin d, (1 - (fourier 1 (y i)).re)) / (2 * d + 1)

theorem torusPeak_continuous (d : ℕ) : Continuous (torusPeak d) := by
  exact continuous_const.sub
    ((continuous_finset_sum Finset.univ fun i _ => continuous_const.sub
      (Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply i)))).div_const _)

theorem torusPeak_zero (d : ℕ) : torusPeak d 0 = 1 := by
  simp [torusPeak, fourier_eval_zero]

theorem torusPeak_pos (d : ℕ) (y : Torus d) : 0 < torusPeak d y := by
  have hd : (0 : ℝ) < 2 * d + 1 := by positivity
  have hsum : (∑ i : Fin d, (1 - (fourier 1 (y i)).re)) ≤ 2 * d := by
    calc
      _ ≤ ∑ _ : Fin d, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
        linarith [(coordinate_fourier_re_bounds (y i)).1]
      _ = 2 * d := by simp; ring
  have hquot : (∑ i : Fin d, (1 - (fourier 1 (y i)).re)) / (2 * d + 1) < 1 :=
    (div_lt_one hd).mpr (by linarith)
  exact sub_pos.mpr hquot

theorem torusPeak_le_one (d : ℕ) (y : Torus d) : torusPeak d y ≤ 1 := by
  have hsum : 0 ≤ ∑ i : Fin d, (1 - (fourier 1 (y i)).re) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (coordinate_fourier_re_bounds (y i)).2
  have hd : (0 : ℝ) ≤ 2 * d + 1 := by positivity
  exact sub_le_self _ (div_nonneg hsum hd)

/-- The origin is the unique maximum. No coordinate or zero-mode
restriction is imposed, including when d = 0. -/
theorem torusPeak_lt_one {d : ℕ} {y : Torus d} (hy : y ≠ 0) : torusPeak d y < 1 := by
  classical
  have hnot : ¬ ∀ i : Fin d, y i = 0 := by
    intro h
    exact hy (funext h)
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  have hi' : (fourier 1 (y i)).re < 1 := lt_of_le_of_ne
    (coordinate_fourier_re_bounds (y i)).2
    (fun h => hi ((coordinate_fourier_re_eq_one_iff (y i)).mp h))
  have hsum : 0 < ∑ j : Fin d, (1 - (fourier 1 (y j)).re) :=
    Finset.sum_pos'
      (fun j _ => sub_nonneg.mpr (coordinate_fourier_re_bounds (y j)).2)
      ⟨i, Finset.mem_univ i, sub_pos.mpr hi'⟩
  have hd : (0 : ℝ) < 2 * d + 1 := by positivity
  exact sub_lt_self _ (div_pos hsum hd)

/-- The actual normalizing mass of the nth power. -/
def peakMass (d n : ℕ) : ℝ := ∫ y : Torus d, torusPeak d y ^ n ∂torusVolume d

theorem peakMass_pos (d n : ℕ) : 0 < peakMass d n := by
  have hInt : Integrable (fun y : Torus d => torusPeak d y ^ n) (torusVolume d) :=
    continuous_torus_integrable _ ((torusPeak_continuous d).pow n)
  apply (integral_pos_iff_support_of_nonneg
    (fun y => (pow_pos (torusPeak_pos d y) n).le) hInt).mpr
  have hs : Function.support (fun y : Torus d => torusPeak d y ^ n) = Set.univ := by
    ext y
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (pow_pos (torusPeak_pos d y) n).ne'
  rw [hs, measure_univ]
  exact zero_lt_one

/-- A genuine normalized real trigonometric kernel. -/
def peakKernel (d n : ℕ) (y : Torus d) : ℝ :=
  (peakMass d n)⁻¹ * torusPeak d y ^ n

theorem peakKernel_continuous (d n : ℕ) : Continuous (peakKernel d n) :=
  continuous_const.mul ((torusPeak_continuous d).pow n)

theorem peakKernel_nonneg (d n : ℕ) (y : Torus d) : 0 ≤ peakKernel d n y :=
  mul_nonneg (inv_nonneg.mpr (peakMass_pos d n).le) (pow_nonneg (torusPeak_pos d y).le n)

theorem peakKernel_integral (d n : ℕ) :
    (∫ y : Torus d, peakKernel d n y ∂torusVolume d) = 1 := by
  change (∫ y : Torus d, (peakMass d n)⁻¹ * torusPeak d y ^ n ∂torusVolume d) = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (peakMass_pos d n).ne'

private def complexPeak (d : ℕ) : C(Torus d, ℂ) :=
  1 - (((2 * d + 1 : ℝ)⁻¹ : ℝ) : ℂ) •
    ∑ i : Fin d, (1 - (1 / 2 : ℂ) •
      (UnitAddTorus.mFourier (Pi.single i (1 : ℤ)) +
        UnitAddTorus.mFourier (-Pi.single i (1 : ℤ))))

private theorem complexPeak_apply (d : ℕ) (y : Torus d) :
    complexPeak d y = (torusPeak d y : ℂ) := by
  have hreal (z : ℂ) : (1 / 2 : ℂ) * (z + conj z) = (z.re : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  simp only [complexPeak, ContinuousMap.sub_apply, ContinuousMap.one_apply,
    ContinuousMap.smul_apply, ContinuousMap.sum_apply, ContinuousMap.add_apply,
    smul_eq_mul]
  simp_rw [UnitAddTorus.mFourier_neg, hreal, UnitAddTorus.mFourier_single]
  simp only [torusPeak, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_sum]
  rw [div_eq_mul_inv]
  simp only [Complex.ofReal_inv]
  ring

private theorem complexPeak_mem (d : ℕ) :
    complexPeak d ∈ UnitAddTorus.mFourierSubalgebra (Fin d) := by
  let A := UnitAddTorus.mFourierSubalgebra (Fin d)
  have hmode (k : TorusFrequency d) : UnitAddTorus.mFourier k ∈ A := by
    change UnitAddTorus.mFourier k ∈
      Algebra.adjoin ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d)))
    exact Algebra.subset_adjoin (Set.mem_range_self k)
  have hsum : (∑ i : Fin d, (1 - (1 / 2 : ℂ) •
      (UnitAddTorus.mFourier (Pi.single i (1 : ℤ)) +
        UnitAddTorus.mFourier (-Pi.single i (1 : ℤ))))) ∈ A := by
    apply A.sum_mem
    intro i _
    have hadd := A.add_mem (hmode (Pi.single i (1 : ℤ)))
      (hmode (-Pi.single i (1 : ℤ)))
    have hhalf := A.toSubalgebra.toSubmodule.smul_mem (1 / 2 : ℂ) hadd
    exact A.sub_mem A.one_mem hhalf
  have hscale := A.toSubalgebra.toSubmodule.smul_mem
    ((((2 * d + 1 : ℝ)⁻¹ : ℝ) : ℂ)) hsum
  change complexPeak d ∈ A.toSubalgebra
  simpa only [complexPeak] using A.sub_mem A.one_mem hscale

private def complexKernel (d n : ℕ) : C(Torus d, ℂ) :=
  (((peakMass d n)⁻¹ : ℝ) : ℂ) • complexPeak d ^ n

private theorem complexKernel_apply (d n : ℕ) (y : Torus d) :
    complexKernel d n y = (peakKernel d n y : ℂ) := by
  change (((peakMass d n)⁻¹ : ℝ) : ℂ) * (complexPeak d y) ^ n = _
  rw [complexPeak_apply]
  simp only [peakKernel, Complex.ofReal_mul, Complex.ofReal_pow]

/-- Every normalized kernel has an actual finite Fourier expansion.
The coefficients are obtained from membership in the Fourier algebra,
whose equality with the finite linear span is already proved in mathlib. -/
theorem peakKernel_finite_fourier (d n : ℕ) :
    ∃ (s : Finset (TorusFrequency d)) (c : TorusFrequency d → ℂ),
      ∀ y : Torus d, (peakKernel d n y : ℂ) =
        ∑ k ∈ s, c k * UnitAddTorus.mFourier k y := by
  classical
  have hA : complexKernel d n ∈ UnitAddTorus.mFourierSubalgebra (Fin d) :=
    (UnitAddTorus.mFourierSubalgebra (Fin d)).toSubalgebra.toSubmodule.smul_mem _
      ((UnitAddTorus.mFourierSubalgebra (Fin d)).pow_mem (complexPeak_mem d) n)
  have hspan : complexKernel d n ∈
      Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))) := by
    rw [← UnitAddTorus.mFourierSubalgebra_coe]
    exact hA
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  refine ⟨c.support, c, fun y => ?_⟩
  calc
    _ = complexKernel d n y := (complexKernel_apply d n y).symm
    _ = (c.sum fun k a => a • UnitAddTorus.mFourier k) y :=
      congrArg (fun f : C(Torus d, ℂ) => f y) hc.symm
    _ = _ := by simp [Finsupp.sum]

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Genuine normalized kernel integrals converge for every continuous
Banach-valued function on the actual product-volume torus. -/
theorem peakKernel_average_tendsto {d : ℕ} (g : Torus d → E) (hg : Continuous g) :
    Tendsto (fun n : ℕ => ∫ y : Torus d, peakKernel d n y • g y ∂torusVolume d)
      atTop (𝓝 (g 0)) := by
  letI : (torusVolume d).IsOpenPosMeasure := by
    change (Measure.pi (fun _ : Fin d =>
      (volume : Measure (AddCircle (1 : ℝ))))).IsOpenPosMeasure
    infer_instance
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := torusVolume d) (s := Set.univ) (x₀ := (0 : Torus d))
    isCompact_univ (torusPeak_continuous d).continuousOn
    (fun y _ hy => by simpa only [torusPeak_zero] using torusPeak_lt_one hy)
    (fun y _ => (torusPeak_pos d y).le) (by rw [torusPeak_zero]; exact zero_lt_one)
    (by simp) hg.continuousOn
  simpa only [setIntegral_univ, peakKernel, peakMass, mul_smul, integral_smul] using h

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private def translationFamily {d : ℕ} (f : C(X × Torus d, E)) :
    C(Torus d, C(X × Torus d, E)) :=
  (⟨fun p : Torus d × (X × Torus d) => f (p.2.1, p.2.2 - p.1),
    f.continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).sub continuous_fst))⟩ :
    C(Torus d × (X × Torus d), E)).curry

/-- Spatial convolution with the actual finite kernels converges
uniformly over both the whole torus and any compact parameter space.
In particular X may be any compact real time interval. -/
theorem peakKernel_convolution_tendstoUniformly {d : ℕ} (f : C(X × Torus d, E)) :
    TendstoUniformly
      (fun n (p : X × Torus d) =>
        ∫ y : Torus d, peakKernel d n y • f (p.1, p.2 - y) ∂torusVolume d)
      f atTop := by
  letI : SeminormedAddCommGroup C(X × Torus d, E) :=
    (inferInstance : NormedAddCommGroup C(X × Torus d, E)).toSeminormedAddCommGroup
  let F : C(Torus d, C(X × Torus d, E)) := translationFamily f
  have hlim := peakKernel_average_tendsto F F.continuous
  have hzero : F 0 = f := by
    ext p
    change f (p.1, p.2 - 0) = f p
    simp only [sub_zero, Prod.eta]
  rw [hzero] at hlim
  have hUniform := ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
  have hInt (n : ℕ) : Integrable
      (fun y : Torus d => peakKernel d n y • F y) (torusVolume d) := by
    have hcont := ((peakKernel_continuous d n).smul F.continuous :)
    have heq : (peakKernel d n • (F : Torus d → C(X × Torus d, E))) =
        (fun y : Torus d => peakKernel d n y • F y) := by
      funext y
      rfl
    rw [heq] at hcont
    simpa only [integrableOn_univ] using
      hcont.continuousOn.integrableOn_compact (μ := torusVolume d) isCompact_univ
  have heq (n : ℕ) (p : X × Torus d) :
      (∫ y : Torus d, peakKernel d n y • F y ∂torusVolume d) p =
        ∫ y : Torus d, peakKernel d n y • f (p.1, p.2 - y) ∂torusVolume d := by
    rw [ContinuousMap.integral_apply (hInt n)]
    rfl
  simpa only [heq] using hUniform

end Convergence

section Differentiation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The full derivative of the actual Euclidean space-time lift, descended
to the torus. As for `spatialDerivative`, the representative is used only
to define the value, and independence is proved below. -/
def spaceTimeDerivative {d : ℕ} (φ : ℝ → Torus d → E) (t : ℝ) (y : Torus d) :
    (ℝ × SpatialVector d) →L[ℝ] E :=
  fderiv ℝ (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))
    (t, torusRepresentative y)

theorem spaceTimeDerivative_projection {d : ℕ} (φ : ℝ → Torus d → E)
    (t : ℝ) (x : SpatialVector d) :
    spaceTimeDerivative φ t (torusProjection d x) =
      fderiv ℝ (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2)) (t, x) := by
  let c : ℝ × SpatialVector d := (0, torusRepresentative (torusProjection d x) - x)
  have hperiod : ∀ p : ℝ × SpatialVector d,
      φ (p + c).1 (torusProjection d (p + c).2) = φ p.1 (torusProjection d p.2) := by
    intro p
    change φ (p.1 + 0)
      (torusProjection d (p.2 + (torusRepresentative (torusProjection d x) - x))) = _
    rw [add_zero, map_add, map_sub, torusProjection_representative, sub_self, add_zero]
  have h := fderiv_eq_of_translate_eq
    (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2)) c hperiod (t, x)
  have heq : (t, x) + c = (t, torusRepresentative (torusProjection d x)) := by
    apply Prod.ext
    · exact add_zero t
    · change x + (torusRepresentative (torusProjection d x) - x) = _
      rw [add_comm, sub_add_cancel]
  rw [heq] at h
  exact h

/-- The descended full derivative has a genuinely smooth lift. This is
the property that permits iteration of the integral differentiation proof.
-/
theorem spaceTimeDerivative_isSmoothSpaceTime {d : ℕ} {φ : ℝ → Torus d → E}
    (hφ : IsSmoothSpaceTime φ) : IsSmoothSpaceTime (spaceTimeDerivative φ) := by
  change ContDiff ℝ ∞ (fun p : ℝ × SpatialVector d =>
    spaceTimeDerivative φ p.1 (torusProjection d p.2))
  simpa only [spaceTimeDerivative_projection] using (contDiff_infty_iff_fderiv.mp hφ).2

private theorem shiftedLift_hasFDerivAt {d : ℕ} (φ : ℝ → Torus d → E)
    (hφ : IsSmoothSpaceTime φ) (y : Torus d) (p : ℝ × SpatialVector d) :
    HasFDerivAt (fun q : ℝ × SpatialVector d => φ q.1 (torusProjection d q.2 - y))
      (spaceTimeDerivative φ p.1 (torusProjection d p.2 - y)) p := by
  let c : ℝ × SpatialVector d := (0, torusRepresentative y)
  have h := (((hφ.differentiable (by simp)) (p - c)).hasFDerivAt).comp p
    ((hasFDerivAt_id p).sub_const c)
  have heq : (fun q : ℝ × SpatialVector d =>
      φ (q - c).1 (torusProjection d (q - c).2)) =
      fun q : ℝ × SpatialVector d => φ q.1 (torusProjection d q.2 - y) := by
    funext q
    change φ (q.1 - 0) (torusProjection d (q.2 - torusRepresentative y)) = _
    rw [sub_zero, map_sub, torusProjection_representative]
  have hderiv :
      fderiv ℝ (fun q : ℝ × SpatialVector d => φ q.1 (torusProjection d q.2)) (p - c) =
        spaceTimeDerivative φ p.1 (torusProjection d p.2 - y) := by
    change fderiv ℝ (fun q : ℝ × SpatialVector d => φ q.1 (torusProjection d q.2))
      (p.1 - 0, p.2 - torusRepresentative y) = _
    rw [sub_zero, ← spaceTimeDerivative_projection, map_sub, torusProjection_representative]
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, heq, hderiv] using h

/-- Spatial regularization with the actual normalized finite Fourier kernel.
Only the spatial variable is convolved. -/
def regularizedTest {d : ℕ} (n : ℕ) (φ : ℝ → Torus d → E) (t : ℝ) (x : Torus d) : E :=
  ∫ y : Torus d, peakKernel d n y • φ t (x - y) ∂torusVolume d

theorem regularizedTest_joint_continuous {d : ℕ} (n : ℕ) (φ : ℝ → Torus d → E)
    (hφ : Continuous (fun p : ℝ × Torus d => φ p.1 p.2)) :
    Continuous (fun p : ℝ × Torus d => regularizedTest n φ p.1 p.2) := by
  have hF : Continuous (fun p : (ℝ × Torus d) × Torus d =>
      peakKernel d n p.2 • φ p.1.1 (p.1.2 - p.2)) :=
    ((peakKernel_continuous d n).comp continuous_snd).smul
      (hφ.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).sub continuous_snd)))
  have h := continuous_parametric_integral_of_continuous
    (μ := torusVolume d) (f := fun p : ℝ × Torus d =>
      fun y : Torus d => peakKernel d n y • φ p.1 (p.2 - y)) hF
    (isCompact_univ : IsCompact (Set.univ : Set (Torus d)))
  simpa only [setIntegral_univ, regularizedTest] using h

/-- Differentiation of the regularized lift is justified by the actual
compact-domain bound on its joint derivative. All Bochner integrability
and measurability premises are derived from smoothness and compactness. -/
theorem regularizedTest_hasFDerivAt {d : ℕ} (n : ℕ) (φ : ℝ → Torus d → E)
    (hφ : IsSmoothSpaceTime φ) (p : ℝ × SpatialVector d) :
    HasFDerivAt
      (fun q : ℝ × SpatialVector d => regularizedTest n φ q.1 (torusProjection d q.2))
      (regularizedTest n (spaceTimeDerivative φ) p.1 (torusProjection d p.2)) p := by
  let F : (ℝ × SpatialVector d) → Torus d → E :=
    fun q y => peakKernel d n y • φ q.1 (torusProjection d q.2 - y)
  let F' : (ℝ × SpatialVector d) → Torus d → (ℝ × SpatialVector d) →L[ℝ] E :=
    fun q y => peakKernel d n y •
      spaceTimeDerivative φ q.1 (torusProjection d q.2 - y)
  have harg : Continuous (fun q : (ℝ × SpatialVector d) × Torus d =>
      (q.1.1, torusProjection d q.1.2 - q.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      (((torusProjection_isOpenQuotientMap d).continuous.comp
        (continuous_snd.comp continuous_fst)).sub continuous_snd)
  have hF : Continuous (fun q : (ℝ × SpatialVector d) × Torus d => F q.1 q.2) :=
    ((peakKernel_continuous d n).comp continuous_snd).smul (hφ.continuous.comp harg)
  have hF' : Continuous (fun q : (ℝ × SpatialVector d) × Torus d => F' q.1 q.2) :=
    ((peakKernel_continuous d n).comp continuous_snd).smul
      ((spaceTimeDerivative_isSmoothSpaceTime hφ).continuous.comp harg)
  have hFslice (q : ℝ × SpatialVector d) : Continuous (F q) := by
    have hpair : Continuous (fun y : Torus d => (q, y)) :=
      continuous_const.prodMk continuous_id
    have h := (hF.comp hpair :)
    simpa only [Function.comp_def] using h
  have hF'slice (q : ℝ × SpatialVector d) : Continuous (F' q) := by
    have hpair : Continuous (fun y : Torus d => (q, y)) :=
      continuous_const.prodMk continuous_id
    have h := (hF'.comp hpair :)
    simpa only [Function.comp_def] using h
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall p 1).prod
      (isCompact_univ : IsCompact (Set.univ : Set (Torus d)))).exists_bound_of_continuousOn
      hF'.continuousOn
  have hInt : Integrable (F p) (torusVolume d) := by
    simpa only [integrableOn_univ] using
      (hFslice p).continuousOn.integrableOn_compact (μ := torusVolume d) isCompact_univ
  have hbound : ∀ᵐ y ∂torusVolume d, ∀ q ∈ Metric.closedBall p 1, ‖F' q y‖ ≤ C := by
    filter_upwards with y
    intro q hq
    exact hC (q, y) ⟨hq, Set.mem_univ y⟩
  have hdiff : ∀ᵐ y ∂torusVolume d, ∀ q ∈ Metric.closedBall p 1,
      HasFDerivAt (fun r => F r y) (F' q y) q := by
    filter_upwards with y
    intro q _
    exact (shiftedLift_hasFDerivAt φ hφ y q).const_smul (peakKernel d n y)
  have hresult : HasFDerivAt (fun q => ∫ y : Torus d, F q y ∂torusVolume d)
      (∫ y : Torus d, F' p y ∂torusVolume d) p := by
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F) (F' := F') (bound := fun _ => C)
      (Metric.closedBall_mem_nhds p zero_lt_one)
      (Eventually.of_forall fun q => (hFslice q).aestronglyMeasurable)
      hInt (hF'slice p).aestronglyMeasurable
      hbound (integrable_const C) hdiff
  exact hresult

end Differentiation

universe u

private theorem regularizedTest_contDiff_nat (d n m : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (φ : ℝ → Torus d → E), IsSmoothSpaceTime φ →
        ContDiff ℝ m (fun p : ℝ × SpatialVector d =>
          regularizedTest n φ p.1 (torusProjection d p.2)) := by
  induction m with
  | zero =>
      intro E _ _ φ hφ
      apply contDiff_zero.mpr
      exact (regularizedTest_joint_continuous n φ hφ.continuous).comp
        (spaceTimeProjection_isOpenQuotientMap d).continuous
  | succ m ih =>
      intro E _ _ φ hφ
      apply contDiff_succ_iff_hasFDerivAt.mpr
      exact ⟨fun p : ℝ × SpatialVector d =>
        regularizedTest n (spaceTimeDerivative φ) p.1 (torusProjection d p.2),
        ih _ (spaceTimeDerivative φ) (spaceTimeDerivative_isSmoothSpaceTime hφ),
        fun p => regularizedTest_hasFDerivAt n φ hφ p⟩

section SmoothTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convolution preserves full smoothness of the genuine Euclidean lift.
The proof iterates the established differentiation-under-the-integral
identity, rather than assuming smoothness of the regularization. -/
theorem regularizedTest_isSmoothSpaceTime {d : ℕ} (n : ℕ) {φ : ℝ → Torus d → E}
    (hφ : IsSmoothSpaceTime φ) : IsSmoothSpaceTime (regularizedTest n φ) := by
  apply contDiff_infty.mpr
  intro m
  exact regularizedTest_contDiff_nat d n m E φ hφ

/-- The same upper time cutoff is preserved exactly, with no enlargement.
-/
theorem regularizedTest_hasUpperTimeCutoff {d : ℕ} (n : ℕ) {φ : ℝ → Torus d → E}
    (hφ : HasUpperTimeCutoff φ) : HasUpperTimeCutoff (regularizedTest n φ) := by
  obtain ⟨T, hT, hzero⟩ := hφ
  refine ⟨T, hT, fun t ht x => ?_⟩
  simp only [regularizedTest, hzero t ht, smul_zero, integral_zero]

theorem regularizedTest_isSmoothVectorTest {d : ℕ} (n : ℕ)
    {φ : ℝ → Torus d → SpatialVector d} (hφ : IsSmoothVectorTest φ) :
    IsSmoothVectorTest (regularizedTest n φ) :=
  ⟨regularizedTest_isSmoothSpaceTime n hφ.1, regularizedTest_hasUpperTimeCutoff n hφ.2⟩

theorem spaceTimeDerivative_time_apply {d : ℕ} (φ : ℝ → Torus d → E)
    (hφ : IsSmoothSpaceTime φ) (t : ℝ) (x : Torus d) :
    spaceTimeDerivative φ t x (1, 0) = timeDerivative φ t x := by
  have hf := ((hφ.differentiable (by simp)) (t, torusRepresentative x)).hasFDerivAt
  have h := hf.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (torusRepresentative x)))
  have h' : HasDerivAt (fun s : ℝ => φ s x) (spaceTimeDerivative φ t x (1, 0)) t := by
    simpa only [Function.comp_def, id_eq, spaceTimeDerivative,
      torusProjection_representative] using h
  exact h'.deriv.symm

theorem spaceTimeDerivative_spatial_apply {d : ℕ} (φ : ℝ → Torus d → E)
    (hφ : IsSmoothSpaceTime φ) (t : ℝ) (x : Torus d) (v : SpatialVector d) :
    spaceTimeDerivative φ t x (0, v) = spatialDerivative (φ t) x v := by
  have hf := ((hφ.differentiable (by simp)) (t, torusRepresentative x)).hasFDerivAt
  have h := hf.comp (torusRepresentative x)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (torusRepresentative x))
  have heq : fderiv ℝ (fun z : SpatialVector d => φ t (torusProjection d z))
      (torusRepresentative x) =
      (spaceTimeDerivative φ t x).comp (ContinuousLinearMap.inr ℝ ℝ (SpatialVector d)) := by
    simpa only [Function.comp_def, spaceTimeDerivative] using h.fderiv
  exact (congrArg (fun L : SpatialVector d →L[ℝ] E => L v) heq).symm

/-- The full derivative of the regularized test is exactly the same
regularization of the full descended derivative. -/
theorem spaceTimeDerivative_regularizedTest {d : ℕ} (n : ℕ) {φ : ℝ → Torus d → E}
    (hφ : IsSmoothSpaceTime φ) (t : ℝ) (x : Torus d) :
    spaceTimeDerivative (regularizedTest n φ) t x =
      regularizedTest n (spaceTimeDerivative φ) t x := by
  have h := (regularizedTest_hasFDerivAt n φ hφ (t, torusRepresentative x)).fderiv
  change fderiv ℝ
    (fun q : ℝ × SpatialVector d => regularizedTest n φ q.1 (torusProjection d q.2))
    (t, torusRepresentative x) = _
  simpa only [torusProjection_representative] using h

private theorem regularizedTest_integrand_integrable {d : ℕ} (n : ℕ)
    (f : Torus d → E) (hf : Continuous f) (x : Torus d) :
    Integrable (fun y : Torus d => peakKernel d n y • f (x - y)) (torusVolume d) := by
  have hcont := ((peakKernel_continuous d n).smul
    (hf.comp ((continuous_const : Continuous (fun _ : Torus d => x)).sub
      continuous_id)) :)
  have heq : (peakKernel d n • (f ∘ ((fun _ : Torus d => x) - id))) =
      (fun y : Torus d => peakKernel d n y • f (x - y)) := by
    funext y
    rfl
  rw [heq] at hcont
  simpa only [integrableOn_univ] using
    hcont.continuousOn.integrableOn_compact (μ := torusVolume d) isCompact_univ

variable [CompleteSpace E]

/-- The ordinary time derivative commutes with the actual spatial
regularization, with no derivative-interchange premise. -/
theorem timeDerivative_regularizedTest {d : ℕ} (n : ℕ) {φ : ℝ → Torus d → E}
    (hφ : IsSmoothSpaceTime φ) (t : ℝ) (x : Torus d) :
    timeDerivative (regularizedTest n φ) t x =
      regularizedTest n (timeDerivative φ) t x := by
  rw [← spaceTimeDerivative_time_apply _ (regularizedTest_isSmoothSpaceTime n hφ),
    spaceTimeDerivative_regularizedTest n hφ]
  have hInt : Integrable
      (fun y : Torus d => peakKernel d n y • spaceTimeDerivative φ t (x - y))
      (torusVolume d) :=
    regularizedTest_integrand_integrable n (spaceTimeDerivative φ t)
      ((spaceTimeDerivative_isSmoothSpaceTime hφ).continuous.comp
        (continuous_const.prodMk continuous_id)) x
  change (∫ y : Torus d, peakKernel d n y • spaceTimeDerivative φ t (x - y)
    ∂torusVolume d) (1, 0) = _
  rw [ContinuousLinearMap.integral_apply hInt]
  apply integral_congr_ae
  filter_upwards with y
  exact congrArg (fun z : E => peakKernel d n y • z)
    (spaceTimeDerivative_time_apply φ hφ t (x - y))

/-- The spatial derivative commutes in its actual operator norm space.
This is the identity needed to turn uniform kernel convergence into the
required uniform gradient convergence. -/
theorem spatialDerivative_regularizedTest {d : ℕ} (n : ℕ) {φ : ℝ → Torus d → E}
    (hφ : IsSmoothSpaceTime φ) (t : ℝ) (x : Torus d) :
    spatialDerivative (regularizedTest n φ t) x =
      regularizedTest n (fun s y => spatialDerivative (φ s) y) t x := by
  have hInt : Integrable
      (fun y : Torus d => peakKernel d n y • spaceTimeDerivative φ t (x - y))
      (torusVolume d) :=
    regularizedTest_integrand_integrable n (spaceTimeDerivative φ t)
      ((spaceTimeDerivative_isSmoothSpaceTime hφ).continuous.comp
        (continuous_const.prodMk continuous_id)) x
  have hGrad : Integrable
      (fun y : Torus d => peakKernel d n y • spatialDerivative (φ t) (x - y))
      (torusVolume d) :=
    regularizedTest_integrand_integrable n (spatialDerivative (φ t))
      (spatialDerivative_continuous _ (hφ.contDiff_space t)) x
  ext v
  calc
    _ = spaceTimeDerivative (regularizedTest n φ) t x (0, v) :=
      (spaceTimeDerivative_spatial_apply _ (regularizedTest_isSmoothSpaceTime n hφ) t x v).symm
    _ = (regularizedTest n (spaceTimeDerivative φ) t x) (0, v) :=
      congrArg (fun L : (ℝ × SpatialVector d) →L[ℝ] E => L (0, v))
        (spaceTimeDerivative_regularizedTest n hφ t x)
    _ = ∫ y : Torus d, peakKernel d n y •
        spaceTimeDerivative φ t (x - y) (0, v) ∂torusVolume d :=
      ContinuousLinearMap.integral_apply hInt (0, v)
    _ = ∫ y : Torus d, peakKernel d n y •
        spatialDerivative (φ t) (x - y) v ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with y
      exact congrArg (fun z : E => peakKernel d n y • z)
        (spaceTimeDerivative_spatial_apply φ hφ t (x - y) v)
    _ = _ := (ContinuousLinearMap.integral_apply hGrad v).symm

/-- Uniform convergence of the actual regularized test on every compact
time set times the full torus. -/
theorem regularizedTest_tendstoUniformlyOn {d : ℕ} (φ : ℝ → Torus d → E)
    (hφ : Continuous (fun p : ℝ × Torus d => φ p.1 p.2))
    (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (p : ℝ × Torus d) => regularizedTest n φ p.1 p.2)
      (fun p : ℝ × Torus d => φ p.1 p.2) atTop (K ×ˢ Set.univ) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : C(K × Torus d, E) :=
    ⟨fun p => φ p.1 p.2,
      hφ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  have h := peakKernel_convolution_tendstoUniformly f
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with n hn
  intro p hp
  exact hn (⟨p.1, hp.1⟩, p.2)

/-- Uniform convergence of the actual time derivatives, including at the
initial time when it belongs to K. -/
theorem timeDerivative_regularizedTest_tendstoUniformlyOn {d : ℕ}
    (φ : ℝ → Torus d → E) (hφ : IsSmoothSpaceTime φ) (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (p : ℝ × Torus d) => timeDerivative (regularizedTest n φ) p.1 p.2)
      (fun p : ℝ × Torus d => timeDerivative φ p.1 p.2) atTop (K ×ˢ Set.univ) := by
  have heq : (fun n (p : ℝ × Torus d) => timeDerivative (regularizedTest n φ) p.1 p.2) =
      fun n (p : ℝ × Torus d) => regularizedTest n (timeDerivative φ) p.1 p.2 := by
    funext n p
    exact timeDerivative_regularizedTest n hφ p.1 p.2
  rw [heq]
  exact regularizedTest_tendstoUniformlyOn (timeDerivative φ)
    (timeDerivative_joint_continuous φ hφ) K hK

/-- Uniform convergence of the actual spatial gradients in operator norm.
No C¹ density or Fourier coefficient-decay hypothesis is an input. -/
theorem spatialDerivative_regularizedTest_tendstoUniformlyOn {d : ℕ}
    (φ : ℝ → Torus d → E) (hφ : IsSmoothSpaceTime φ) (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (p : ℝ × Torus d) => spatialDerivative (regularizedTest n φ p.1) p.2)
      (fun p : ℝ × Torus d => spatialDerivative (φ p.1) p.2) atTop (K ×ˢ Set.univ) := by
  have heq : (fun n (p : ℝ × Torus d) =>
      spatialDerivative (regularizedTest n φ p.1) p.2) =
      fun n (p : ℝ × Torus d) =>
        regularizedTest n (fun s y => spatialDerivative (φ s) y) p.1 p.2 := by
    funext n p
    exact spatialDerivative_regularizedTest n hφ p.1 p.2
  rw [heq]
  exact regularizedTest_tendstoUniformlyOn (fun s y => spatialDerivative (φ s) y)
    (spatialDerivative_joint_continuous φ hφ) K hK

end SmoothTests

section SolenoidalTests

/-- Divergence commutes with the genuine spatial regularization. The
finite sum is interchanged only after proving each coordinate integrable.
-/
theorem spatialDivergence_regularizedTest {d : ℕ} (n : ℕ)
    {φ : ℝ → Torus d → SpatialVector d} (hφ : IsSmoothSpaceTime φ)
    (t : ℝ) (x : Torus d) :
    spatialDivergence (regularizedTest n φ t) x =
      ∫ y : Torus d, peakKernel d n y * spatialDivergence (φ t) (x - y)
        ∂torusVolume d := by
  classical
  let A : Torus d → SpatialVector d →L[ℝ] SpatialVector d :=
    fun y => peakKernel d n y • spatialDerivative (φ t) (x - y)
  have hD := spatialDerivative_continuous (φ t) (hφ.contDiff_space t)
  have hA : Integrable A (torusVolume d) :=
    regularizedTest_integrand_integrable n (spatialDerivative (φ t)) hD x
  have hV (i : Fin d) : Integrable
      (fun y : Torus d => A y (EuclideanSpace.single i (1 : ℝ))) (torusVolume d) :=
    regularizedTest_integrand_integrable n
      (fun z => spatialDerivative (φ t) z (EuclideanSpace.single i (1 : ℝ)))
      (hD.clm_apply continuous_const) x
  have hI (i : Fin d) : Integrable
      (fun y : Torus d => peakKernel d n y *
        (spatialDerivative (φ t) (x - y) (EuclideanSpace.single i (1 : ℝ))) i)
      (torusVolume d) :=
    regularizedTest_integrand_integrable n
      (fun z => (spatialDerivative (φ t) z (EuclideanSpace.single i (1 : ℝ))) i)
      ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous.comp
        (hD.clm_apply continuous_const)) x
  have hcoord (i : Fin d) :
      (spatialDerivative (regularizedTest n φ t) x (EuclideanSpace.single i (1 : ℝ))) i =
        ∫ y : Torus d, peakKernel d n y *
          (spatialDerivative (φ t) (x - y) (EuclideanSpace.single i (1 : ℝ))) i
          ∂torusVolume d := by
    rw [spatialDerivative_regularizedTest n hφ]
    change ((∫ y : Torus d, A y ∂torusVolume d)
      (EuclideanSpace.single i (1 : ℝ))) i = _
    rw [ContinuousLinearMap.integral_apply hA]
    exact ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).integral_comp_comm (hV i)).symm
  calc
    _ = ∑ i : Fin d, ∫ y : Torus d, peakKernel d n y *
        (spatialDerivative (φ t) (x - y) (EuclideanSpace.single i (1 : ℝ))) i
        ∂torusVolume d := by
      change (∑ i : Fin d,
        (spatialDerivative (regularizedTest n φ t) x (EuclideanSpace.single i (1 : ℝ))) i) = _
      exact Finset.sum_congr rfl fun i _ => hcoord i
    _ = ∫ y : Torus d, ∑ i : Fin d, peakKernel d n y *
        (spatialDerivative (φ t) (x - y) (EuclideanSpace.single i (1 : ℝ))) i
        ∂torusVolume d := (integral_finsetSum Finset.univ (fun i _ => hI i)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      exact (Finset.mul_sum Finset.univ _ _).symm

/-- The original admissible test class is preserved: actual smoothness,
the same upper time cutoff, and zero divergence at every nonnegative time.
-/
theorem regularizedTest_isDivergenceFreeTest {d : ℕ} (n : ℕ)
    {φ : ℝ → Torus d → SpatialVector d} (hφ : IsDivergenceFreeTest φ) :
    IsDivergenceFreeTest (regularizedTest n φ) := by
  refine ⟨regularizedTest_isSmoothVectorTest n hφ.1, fun t ht x => ?_⟩
  rw [spatialDivergence_regularizedTest n hφ.1.1]
  simp only [hφ.2 t ht, mul_zero, integral_zero]

end SolenoidalTests

section FiniteModes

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

/-- The same finite set of spatial frequencies represents the entire
regularized time-dependent field. The finite support depends only on the
kernel index, and the zero frequency is allowed. -/
theorem regularizedTest_finite_fourier {d : ℕ} (n : ℕ)
    (φ : ℝ → Torus d → SpatialVector d)
    (hφ : Continuous (fun p : ℝ × Torus d => φ p.1 p.2)) :
    ∃ (s : Finset (TorusFrequency d)) (c : ℝ → Fin d → TorusFrequency d → ℂ),
      ∀ (t : ℝ) (x : Torus d),
        regularizedTest n φ t x = velocityFourierPolynomial s (c t) x := by
  classical
  obtain ⟨s, a, ha⟩ := peakKernel_finite_fourier d n
  let c : ℝ → Fin d → TorusFrequency d → ℂ := fun t i k =>
    a k * ∫ y : Torus d, UnitAddTorus.mFourier (-k) y * (φ t y i : ℂ) ∂torusVolume d
  refine ⟨s, c, fun t x => ?_⟩
  have ht : Continuous (φ t) := hφ.comp (continuous_const.prodMk continuous_id)
  have hInt : Integrable (fun y : Torus d => peakKernel d n y • φ t (x - y))
      (torusVolume d) := regularizedTest_integrand_integrable n (φ t) ht x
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

end FiniteModes

/-- Every genuine smooth divergence-free test has finite Fourier
approximants preserving the original upper cutoff and divergence, with
uniform convergence of the fields, time derivatives, and actual spatial
gradients on every compact time set. No C¹ density, coefficient decay or
derivative-interchange assumption is added to the source test class. -/
theorem exists_finite_fourier_solenoidal_approximation {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ) :
    ∃ Ψ : ℕ → ℝ → Torus d → SpatialVector d,
      (∀ n, IsDivergenceFreeTest (Ψ n)) ∧
      (∀ n, ∃ (s : Finset (TorusFrequency d))
        (c : ℝ → Fin d → TorusFrequency d → ℂ),
          ∀ t x, Ψ n t x = velocityFourierPolynomial s (c t) x) ∧
      (∀ T : ℝ, (∀ t, T ≤ t → ∀ x : Torus d, φ t x = 0) →
        ∀ n t, T ≤ t → ∀ x : Torus d, Ψ n t x = 0) ∧
      ∀ (K : Set ℝ), IsCompact K →
        TendstoUniformlyOn (fun n (p : ℝ × Torus d) => Ψ n p.1 p.2)
          (fun p : ℝ × Torus d => φ p.1 p.2) atTop (K ×ˢ Set.univ) ∧
        TendstoUniformlyOn
          (fun n (p : ℝ × Torus d) => timeDerivative (Ψ n) p.1 p.2)
          (fun p : ℝ × Torus d => timeDerivative φ p.1 p.2) atTop (K ×ˢ Set.univ) ∧
        TendstoUniformlyOn
          (fun n (p : ℝ × Torus d) => spatialDerivative (Ψ n p.1) p.2)
          (fun p : ℝ × Torus d => spatialDerivative (φ p.1) p.2) atTop (K ×ˢ Set.univ) := by
  refine ⟨fun n => regularizedTest n φ,
    fun n => regularizedTest_isDivergenceFreeTest n hφ,
    fun n => regularizedTest_finite_fourier n φ hφ.1.1.continuous, ?_, ?_⟩
  · intro T hzero n t ht x
    simp only [regularizedTest, hzero t ht, smul_zero, integral_zero]
  · intro K hK
    exact ⟨regularizedTest_tendstoUniformlyOn φ hφ.1.1.continuous K hK,
      timeDerivative_regularizedTest_tendstoUniformlyOn φ hφ.1.1 K hK,
      spatialDerivative_regularizedTest_tendstoUniformlyOn φ hφ.1.1 K hK⟩

end AdmissibleEuler.FourierTestApproximation

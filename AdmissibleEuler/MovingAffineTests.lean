module

public import AdmissibleEuler.AffineTimeChange
public import AdmissibleEuler.TorusL2Translation
public import AdmissibleEuler.TimeTranslationTests
public import AdmissibleEuler.SpatialAdvection
public import AdmissibleEuler.FourierTestApproximation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual tests under affine time and moving spatial translation

For source time `s = a + c * (t - a)` and spatial point
`y = x + torusProjection ((t - a) • b)`, the inverse pullback evaluates
the original test at `t = a + c⁻¹ * (s - a)` and
`x = y - torusProjection ((t - a) • b)`.

The genuine Euclidean lift is a smooth affine composition. Its actual
time derivative is `c⁻¹` times the original time derivative minus the
directional spatial derivative along `b`. Spatial derivatives and
divergence translate exactly. Positive affine scales preserve upper
cutoffs; scales at least one with nonnegative activation preserve the
original nonnegative-time divergence condition. Tests vanishing through
activation have exact zero initial value after this same pullback.

These are the test identities for the corrected equation in source
Lemma 3, with `c = 1 + h * τ` and `b = h • z`. They do not assume or
assert a transformed weak equation for rough source paths.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.MovingAffineTests

open Set FourierTestApproximation
open scoped ContDiff

variable {d : ℕ}

section Fields

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal inverse affine-time and moving spatial pullback of a test. -/
def movingAffineTest (φ : ℝ → Torus d → F) (a c : ℝ) (b : SpatialVector d)
    (s : ℝ) (y : Torus d) : F :=
  φ (affineTimeChange a c⁻¹ s)
    (y - torusProjection d ((affineTimeChange a c⁻¹ s - a) • b))

/-- Joint smoothness follows from the actual affine Euclidean lift.
No regularity of a canonical torus representative is used. -/
theorem movingAffineTest_isSmoothSpaceTime
    (φ : ℝ → Torus d → F) (hφ : IsSmoothSpaceTime φ)
    (a c : ℝ) (b : SpatialVector d) :
    IsSmoothSpaceTime (movingAffineTest φ a c b) := by
  have hT : ContDiff ℝ ∞ (fun p : ℝ × SpatialVector d =>
      affineTimeChange a c⁻¹ p.1) :=
    contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))
  have hX : ContDiff ℝ ∞ (fun p : ℝ × SpatialVector d =>
      p.2 - (affineTimeChange a c⁻¹ p.1 - a) • b) :=
    contDiff_snd.sub ((hT.sub contDiff_const).smul contDiff_const)
  have h := ContDiff.comp₂ hφ hT hX
  simpa only [IsSmoothSpaceTime, movingAffineTest, map_sub] using h

/-- The descended spatial derivative commutes with the fixed spatial
translation at each source time. This total-derivative identity requires
no differentiability premise. -/
theorem spatialDerivative_movingAffineTest
    (φ : ℝ → Torus d → F) (a c : ℝ) (b : SpatialVector d)
    (s : ℝ) (y : Torus d) :
    spatialDerivative (movingAffineTest φ a c b s) y =
      spatialDerivative (φ (affineTimeChange a c⁻¹ s))
        (y - torusProjection d ((affineTimeChange a c⁻¹ s - a) • b)) := by
  let f : Torus d → F := φ (affineTimeChange a c⁻¹ s)
  let q : Torus d := torusProjection d ((affineTimeChange a c⁻¹ s - a) • b)
  change spatialDerivative (fun x => f (x - q)) y = spatialDerivative f (y - q)
  have hshift : (fun x : Torus d => f (x - q)) = (fun x => f (-q + x)) := by
    funext x
    congr 1
    abel
  have hpoint : -q + y = y - q := by abel
  rw [hshift, spatialDerivative_torusTranslate, hpoint]

private theorem hasDerivAt_const_sub_smul
    (f : ℝ → ℝ) {s f' : ℝ} (hf : HasDerivAt f f' s) (a : ℝ) (x b : F) :
    HasDerivAt (fun r : ℝ => x - (f r - a) • b) (-(f' • b)) s := by
  have h := (hasDerivAt_const s x).sub ((hf.sub_const a).smul_const b)
  have hfun : ((fun _ : ℝ => x) - fun r : ℝ => (f r - a) • b) =
      (fun r : ℝ => x - (f r - a) • b) := by
    funext r
    rfl
  rw [hfun] at h
  simpa only [zero_sub] using h

/-- The genuine chain rule for the same inverse moving test. The full
descended space-time derivative is evaluated on the actual affine tangent
vector and then split into its time and spatial parts. -/
theorem hasDerivAt_movingAffineTest
    (φ : ℝ → Torus d → F) (hφ : IsSmoothSpaceTime φ)
    (a c : ℝ) (b : SpatialVector d) (s : ℝ) (y : Torus d) :
    HasDerivAt (fun r => movingAffineTest φ a c b r y)
      (c⁻¹ • (timeDerivative φ (affineTimeChange a c⁻¹ s)
          (y - torusProjection d ((affineTimeChange a c⁻¹ s - a) • b)) -
        spatialDerivative (φ (affineTimeChange a c⁻¹ s))
          (y - torusProjection d ((affineTimeChange a c⁻¹ s - a) • b)) b)) s := by
  let T : ℝ → ℝ := affineTimeChange a c⁻¹
  let X : ℝ → SpatialVector d := fun r => torusRepresentative y - (T r - a) • b
  let G : ℝ × SpatialVector d → F := fun p => φ p.1 (torusProjection d p.2)
  have hT : HasDerivAt T c⁻¹ s := hasDerivAt_affineTimeChange a c⁻¹ s
  have hX : HasDerivAt X (-(c⁻¹ • b)) s :=
    hasDerivAt_const_sub_smul T hT a (torusRepresentative y) b
  have hG : HasFDerivAt G (fderiv ℝ G (T s, X s)) (T s, X s) :=
    ((hφ.differentiable (by simp)) (T s, X s)).hasFDerivAt
  have hder := hG.comp_hasDerivAt s (hT.prodMk hX)
  have hfull : fderiv ℝ G (T s, X s) =
      spaceTimeDerivative φ (T s) (y - torusProjection d ((T s - a) • b)) := by
    simpa only [G, X, map_sub, torusProjection_representative] using
      (spaceTimeDerivative_projection φ (T s) (X s)).symm
  have hdir : (c⁻¹, -(c⁻¹ • b)) =
      c⁻¹ • ((1 : ℝ), (0 : SpatialVector d)) - c⁻¹ • ((0 : ℝ), b) := by
    apply Prod.ext <;> simp
  have hvalue : (fderiv ℝ G (T s, X s)) (c⁻¹, -(c⁻¹ • b)) =
      c⁻¹ • (timeDerivative φ (T s) (y - torusProjection d ((T s - a) • b)) -
        spatialDerivative (φ (T s)) (y - torusProjection d ((T s - a) • b)) b) := by
    rw [hfull, hdir, map_sub,
      map_smul (spaceTimeDerivative φ (T s) (y - torusProjection d ((T s - a) • b)))
        c⁻¹ ((1 : ℝ), (0 : SpatialVector d)),
      map_smul (spaceTimeDerivative φ (T s) (y - torusProjection d ((T s - a) • b)))
        c⁻¹ ((0 : ℝ), b),
      spaceTimeDerivative_time_apply φ hφ,
      spaceTimeDerivative_spatial_apply φ hφ, smul_sub]
  rw [hvalue] at hder
  simpa only [Function.comp_def, G, X, T, movingAffineTest, map_sub,
    torusProjection_representative] using hder

/-- The total temporal derivative equals the displayed actual chain-rule
expression, at every real source time and every torus point. -/
theorem timeDerivative_movingAffineTest
    (φ : ℝ → Torus d → F) (hφ : IsSmoothSpaceTime φ)
    (a c : ℝ) (b : SpatialVector d) (s : ℝ) (y : Torus d) :
    timeDerivative (movingAffineTest φ a c b) s y =
      c⁻¹ • (timeDerivative φ (affineTimeChange a c⁻¹ s)
          (y - torusProjection d ((affineTimeChange a c⁻¹ s - a) • b)) -
        spatialDerivative (φ (affineTimeChange a c⁻¹ s))
          (y - torusProjection d ((affineTimeChange a c⁻¹ s - a) • b)) b) :=
  (hasDerivAt_movingAffineTest φ hφ a c b s y).deriv

/-- Every upper time cutoff is transported by a positive affine scale.
The positive chosen cutoff allows any real activation time. -/
theorem movingAffineTest_hasUpperTimeCutoff
    (φ : ℝ → Torus d → F) (hφ : HasUpperTimeCutoff φ)
    (a : ℝ) {c : ℝ} (hc : 0 < c) (b : SpatialVector d) :
    HasUpperTimeCutoff (movingAffineTest φ a c b) := by
  obtain ⟨T, _hT, hzero⟩ := hφ
  refine ⟨max (affineTimeChange a c T) 0 + 1, ?_, ?_⟩
  · linarith [le_max_right (affineTimeChange a c T) 0]
  · intro s hs y
    have hs' : affineTimeChange a c T ≤ s := by
      linarith [le_max_left (affineTimeChange a c T) 0]
    have hinv : affineTimeChange a c⁻¹ (affineTimeChange a c T) = T := by
      simpa only [inv_inv] using
        affineTimeChange_inv a (inv_ne_zero hc.ne') T
    have hTs : T ≤ affineTimeChange a c⁻¹ s := by
      rw [← hinv]
      change a + c⁻¹ * (affineTimeChange a c T - a) ≤ a + c⁻¹ * (s - a)
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hs' a) (inv_nonneg.mpr hc.le)
      linarith
    exact hzero (affineTimeChange a c⁻¹ s) hTs _

/-- A test which vanishes through activation still vanishes through the
same activation time after the inverse transformation. -/
theorem movingAffineTest_zero_of_le
    (φ : ℝ → Torus d → F) (a : ℝ) {c : ℝ} (hc : 0 < c) (b : SpatialVector d)
    (hzero : ∀ t : ℝ, t ≤ a → ∀ y : Torus d, φ t y = 0)
    {s : ℝ} (hs : s ≤ a) (y : Torus d) :
    movingAffineTest φ a c b s y = 0 := by
  have hTs : affineTimeChange a c⁻¹ s ≤ a := by
    have hmul := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hc.le)
      (sub_nonpos.mpr hs)
    dsimp [affineTimeChange]
    linarith
  exact hzero _ hTs _

/-- Interior-tail tests have exact zero initial value after this same
pullback. This supplies the original weak equation's zero initial term. -/
theorem movingAffineTest_initial_eq_zero
    (φ : ℝ → Torus d → F) {a : ℝ} (ha : 0 ≤ a) {c : ℝ} (hc : 0 < c)
    (b : SpatialVector d)
    (hzero : ∀ t : ℝ, t ≤ a → ∀ y : Torus d, φ t y = 0) (y : Torus d) :
    movingAffineTest φ a c b 0 y = 0 :=
  movingAffineTest_zero_of_le φ a hc b hzero ha y

end Fields

/-- The vector-field chain rule written with the existing actual spatial
advection operator and the constant Euclidean drift. -/
theorem timeDerivative_movingAffineTest_eq_advection
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothSpaceTime φ)
    (a c : ℝ) (b : SpatialVector d) (s : ℝ) (y : Torus d) :
    timeDerivative (movingAffineTest φ a c b) s y =
      c⁻¹ • (timeDerivative φ (affineTimeChange a c⁻¹ s)
          (y - torusProjection d ((affineTimeChange a c⁻¹ s - a) • b)) -
        spatialAdvection (fun _ => b) (φ (affineTimeChange a c⁻¹ s))
          (y - torusProjection d ((affineTimeChange a c⁻¹ s - a) • b))) :=
  timeDerivative_movingAffineTest φ hφ a c b s y

/-- Spatial divergence is the divergence of the original field at the
actual inverse-transformed point. -/
theorem spatialDivergence_movingAffineTest
    (φ : ℝ → Torus d → SpatialVector d) (a c : ℝ) (b : SpatialVector d)
    (s : ℝ) (y : Torus d) :
    spatialDivergence (movingAffineTest φ a c b s) y =
      spatialDivergence (φ (affineTimeChange a c⁻¹ s))
        (y - torusProjection d ((affineTimeChange a c⁻¹ s - a) • b)) := by
  unfold spatialDivergence
  rw [spatialDerivative_movingAffineTest]

/-- The literal inverse moving test belongs to the original smooth
vector-test class for every positive scale. -/
theorem movingAffineTest_isSmoothVectorTest
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ)
    (a : ℝ) {c : ℝ} (hc : 0 < c) (b : SpatialVector d) :
    IsSmoothVectorTest (movingAffineTest φ a c b) :=
  ⟨movingAffineTest_isSmoothSpaceTime φ hφ.1 a c b,
    movingAffineTest_hasUpperTimeCutoff φ hφ.2 a hc b⟩

private theorem inverseTime_nonneg {a c s : ℝ}
    (ha : 0 ≤ a) (hc : 1 ≤ c) (hs : 0 ≤ s) :
    0 ≤ affineTimeChange a c⁻¹ s := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hinv1 : c⁻¹ ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_right hc0).mp
    simpa only [inv_mul_cancel₀ hc0.ne', one_mul] using hc
  have h₁ : 0 ≤ (1 - c⁻¹) * a := mul_nonneg (sub_nonneg.mpr hinv1) ha
  have h₂ : 0 ≤ c⁻¹ * s := mul_nonneg (inv_nonneg.mpr hc0.le) hs
  unfold affineTimeChange
  nlinarith

/-- The original half-line solenoidal test condition is preserved for the
source scales `c ≥ 1` and activation `a ≥ 0`. No divergence condition at
negative original times is added. -/
theorem movingAffineTest_isDivergenceFreeTest
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsDivergenceFreeTest φ)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ c) (b : SpatialVector d) :
    IsDivergenceFreeTest (movingAffineTest φ a c b) := by
  refine ⟨movingAffineTest_isSmoothVectorTest φ hφ.1 a
    (lt_of_lt_of_le zero_lt_one hc) b, ?_⟩
  intro s hs y
  rw [spatialDivergence_movingAffineTest]
  exact hφ.2 _ (inverseTime_nonneg ha hc hs) _

end AdmissibleEuler.MovingAffineTests

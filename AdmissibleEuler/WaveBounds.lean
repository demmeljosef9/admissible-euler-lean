module

public import AdmissibleEuler.WaveProfile
public import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for the actual localized waves

The constants below are defined from the fixed cutoff and its actual first
and second directional derivatives. They do not depend on the frequency.
Continuity and compact support prove that each scalar supremum is finite and
bounds the corresponding derivative at every spacetime point.

The exact formulas in `WaveProfile` then give a uniform `1/N²` potential
correction, a uniform `1/N` velocity correction, and uniform `1/N` bounds for
the potential and its material derivative, for every real `N ≥ 1`. The unit
and perpendicular hypotheses are the paper's wave-direction hypotheses.
No estimate or oscillatory limit is supplied as an assumption.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.WaveBounds

open LocalizedPotential
open scoped ContDiff

variable {d : ℕ}

/-- The ordinary scalar uniform norm. Its finiteness and pointwise bound
are proved below for continuous compactly supported functions. -/
def uniformNorm (f : LocalizedStress.SpaceTime d → ℝ) : ℝ :=
  sSup (Set.range (fun p ↦ ‖f p‖))

private theorem norm_range_bddAbove {f : LocalizedStress.SpaceTime d → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    BddAbove (Set.range (fun p ↦ ‖f p‖)) := by
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, ?_⟩
  rintro r ⟨p, rfl⟩
  by_cases hp : p ∈ tsupport f
  · exact (hC p hp).trans (le_max_left C 0)
  · have hz : f p = 0 := by
      by_contra hne
      exact hp (subset_tsupport f hne)
    change ‖f p‖ ≤ max C 0
    rw [hz, norm_zero]
    exact le_max_right C 0

/-- Compact support and continuity supply a genuine global uniform bound. -/
theorem norm_le_uniformNorm {f : LocalizedStress.SpaceTime d → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) (p : LocalizedStress.SpaceTime d) :
    ‖f p‖ ≤ uniformNorm f :=
  le_csSup (norm_range_bddAbove hf hs) ⟨p, rfl⟩

/-- The uniform norm used in the frequency-independent constants is nonnegative. -/
theorem uniformNorm_nonneg {f : LocalizedStress.SpaceTime d → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) : 0 ≤ uniformNorm f :=
  (norm_nonneg (f 0)).trans (norm_le_uniformNorm hf hs 0)

/-- Constant directional derivatives retain compact support. This uses
the support theorem for the actual Fréchet derivative. -/
theorem directionalDerivative_hasCompactSupport
    {f : LocalizedStress.SpaceTime d → ℝ} (hs : HasCompactSupport f)
    (v : LocalizedStress.SpaceTime d) :
    HasCompactSupport (directionalDerivative v f) :=
  hs.fderiv_apply ℝ v

/-- A fixed constant controlling the potential, with no frequency argument. -/
def potentialConstant (χ : LocalizedStress.SpaceTime d → ℝ) (ρ : ℝ)
    (n k : SpatialVector d) : ℝ :=
  ‖ρ‖ * (uniformNorm χ +
    uniformNorm (directionalDerivative ((0 : ℝ), k) χ) +
    uniformNorm (directionalDerivative ((0 : ℝ), n) χ))

/-- A fixed constant controlling the velocity error from its leading wave. -/
def velocityConstant (χ : LocalizedStress.SpaceTime d → ℝ) (ρ : ℝ)
    (n k : SpatialVector d) : ℝ :=
  ‖ρ‖ * (2 * uniformNorm (directionalDerivative ((0 : ℝ), k) χ) +
    uniformNorm (directionalDerivative ((0 : ℝ), n) χ) +
    uniformNorm (directionalDerivative ((0 : ℝ), k)
      (directionalDerivative ((0 : ℝ), k) χ)) +
    uniformNorm (directionalDerivative ((0 : ℝ), n)
      (directionalDerivative ((0 : ℝ), k) χ)))

/-- The material-potential constant uses the first and second derivatives
of the fixed cutoff in the fixed material direction `(1,w)`. -/
def materialPotentialConstant (χ : LocalizedStress.SpaceTime d → ℝ) (ρ : ℝ)
    (n k w : SpatialVector d) : ℝ :=
  potentialConstant (directionalDerivative ((1 : ℝ), w) χ) ρ n k

private theorem oscillatory_coefficient_norm_le (ρ D c : ℝ)
    (hD : 0 < D) (hc : ‖c‖ ≤ 1) : ‖(ρ / D) * c‖ ≤ ‖ρ‖ / D := by
  rw [norm_mul, norm_div, Real.norm_of_nonneg hD.le]
  calc
    (‖ρ‖ / D) * ‖c‖ ≤ (‖ρ‖ / D) * 1 :=
      mul_le_mul_of_nonneg_left hc (div_nonneg (norm_nonneg ρ) hD.le)
    _ = ‖ρ‖ / D := mul_one _

private theorem unit_combination_norm_le (n k : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (a b : ℝ) :
    ‖a • n - b • k‖ ≤ ‖a‖ + ‖b‖ := by
  calc
    ‖a • n - b • k‖ ≤ ‖a • n‖ + ‖b • k‖ := norm_sub_le _ _
    _ = ‖a‖ + ‖b‖ := by simp only [norm_smul, hn, hk, mul_one]

private theorem oscillatory_combination_norm_le (ρ D c : ℝ)
    (hD : 0 < D) (hc : ‖c‖ ≤ 1) (n k : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (a b : ℝ) :
    ‖((ρ / D) * c) • (a • n - b • k)‖ ≤ (‖ρ‖ / D) * (‖a‖ + ‖b‖) := by
  rw [norm_smul]
  exact mul_le_mul (oscillatory_coefficient_norm_le ρ D c hD hc)
    (unit_combination_norm_le n k hn hk a b) (norm_nonneg _)
    (div_nonneg (norm_nonneg ρ) hD.le)

private theorem div_sq_le_div {a N : ℝ} (ha : 0 ≤ a) (hN : 1 ≤ N) :
    a / N ^ 2 ≤ a / N := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hNpow : N ≤ N ^ 2 := by
    calc
      N = N * 1 := (mul_one N).symm
      _ ≤ N * N := mul_le_mul_of_nonneg_left hN hNpos.le
      _ = N ^ 2 := (pow_two N).symm
  exact div_le_div_of_nonneg_left ha hNpos hNpow

/-- The potential correction to its leading `1/N` wave has a genuine
uniform `1/N²` bound, derived from the fixed first cutoff derivatives. -/
theorem potential_remainder_norm_le
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (N : ℝ) (hN : 0 < N) (p : LocalizedStress.SpaceTime d) :
    ‖LocalizedStress.potential ρ N n k (WaveProfile.scalarSource χ N k w) p -
      ((ρ / N) * χ p * Real.sin (WaveProfile.phase N k w p)) • n‖ ≤
      (‖ρ‖ * (uniformNorm (directionalDerivative ((0 : ℝ), k) χ) +
        uniformNorm (directionalDerivative ((0 : ℝ), n) χ))) / N ^ 2 := by
  have hcos : ‖Real.cos (WaveProfile.phase N k w p)‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (WaveProfile.phase N k w p)
  have hN2 : 0 < N ^ 2 := by positivity
  have hkχ := norm_le_uniformNorm (directionalDerivative_contDiff hχ ((0 : ℝ), k)).continuous
    (directionalDerivative_hasCompactSupport hs ((0 : ℝ), k)) p
  have hnχ := norm_le_uniformNorm (directionalDerivative_contDiff hχ ((0 : ℝ), n)).continuous
    (directionalDerivative_hasCompactSupport hs ((0 : ℝ), n)) p
  rw [WaveProfile.potential_expansion hχ ρ N hN.ne' n k w hk hnk p]
  let a : SpatialVector d := ((ρ / N) * χ p * Real.sin (WaveProfile.phase N k w p)) • n
  let b : SpatialVector d := ((ρ / N ^ 2) * Real.cos (WaveProfile.phase N k w p)) •
    (directionalDerivative ((0 : ℝ), k) χ p • n -
      directionalDerivative ((0 : ℝ), n) χ p • k)
  change ‖(a - b) - a‖ ≤ _
  rw [show (a - b) - a = -b by abel, norm_neg]
  calc
    ‖b‖ ≤ (‖ρ‖ / N ^ 2) *
        (‖directionalDerivative ((0 : ℝ), k) χ p‖ +
          ‖directionalDerivative ((0 : ℝ), n) χ p‖) :=
      oscillatory_combination_norm_le ρ (N ^ 2) _ hN2 hcos n k hn hk _ _
    _ ≤ (‖ρ‖ / N ^ 2) *
        (uniformNorm (directionalDerivative ((0 : ℝ), k) χ) +
          uniformNorm (directionalDerivative ((0 : ℝ), n) χ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hkχ hnχ)
        (div_nonneg (norm_nonneg ρ) hN2.le)
    _ = _ := by ring

/-- Uniform `1/N` control of the actual potential. The constant is fixed
by the cutoff, amplitude and directions before choosing the frequency. -/
theorem potential_norm_le
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (N : ℝ) (hN : 1 ≤ N) (p : LocalizedStress.SpaceTime d) :
    ‖LocalizedStress.potential ρ N n k (WaveProfile.scalarSource χ N k w) p‖ ≤
      potentialConstant χ ρ n k / N := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hsin : ‖Real.sin (WaveProfile.phase N k w p)‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (WaveProfile.phase N k w p)
  have hk0 := uniformNorm_nonneg (directionalDerivative_contDiff hχ ((0 : ℝ), k)).continuous
    (directionalDerivative_hasCompactSupport hs ((0 : ℝ), k))
  have hn0 := uniformNorm_nonneg (directionalDerivative_contDiff hχ ((0 : ℝ), n)).continuous
    (directionalDerivative_hasCompactSupport hs ((0 : ℝ), n))
  let Q := LocalizedStress.potential ρ N n k (WaveProfile.scalarSource χ N k w) p
  let a : SpatialVector d := ((ρ / N) * χ p * Real.sin (WaveProfile.phase N k w p)) • n
  have ha : ‖a‖ ≤ (‖ρ‖ * uniformNorm χ) / N := by
    calc
      ‖a‖ = ‖(ρ / N) * Real.sin (WaveProfile.phase N k w p)‖ * ‖χ p‖ := by
        change ‖((ρ / N) * χ p * Real.sin (WaveProfile.phase N k w p)) • n‖ = _
        rw [norm_smul, hn, mul_one,
          show (ρ / N) * χ p * Real.sin (WaveProfile.phase N k w p) =
            ((ρ / N) * Real.sin (WaveProfile.phase N k w p)) * χ p by ring, norm_mul]
      _ ≤ (‖ρ‖ / N) * uniformNorm χ :=
        mul_le_mul (oscillatory_coefficient_norm_le ρ N _ hNpos hsin)
          (norm_le_uniformNorm hχ.continuous hs p) (norm_nonneg _)
          (div_nonneg (norm_nonneg ρ) hNpos.le)
      _ = _ := by ring
  change ‖Q‖ ≤ _
  calc
    ‖Q‖ = ‖(Q - a) + a‖ := by rw [sub_add_cancel]
    _ ≤ ‖Q - a‖ + ‖a‖ := norm_add_le _ _
    _ ≤ (‖ρ‖ * (uniformNorm (directionalDerivative ((0 : ℝ), k) χ) +
        uniformNorm (directionalDerivative ((0 : ℝ), n) χ))) / N ^ 2 +
        (‖ρ‖ * uniformNorm χ) / N :=
      add_le_add (potential_remainder_norm_le hχ hs ρ n k w hn hk hnk N hNpos p) ha
    _ ≤ (‖ρ‖ * (uniformNorm (directionalDerivative ((0 : ℝ), k) χ) +
        uniformNorm (directionalDerivative ((0 : ℝ), n) χ))) / N +
        (‖ρ‖ * uniformNorm χ) / N :=
      add_le_add (div_sq_le_div (mul_nonneg (norm_nonneg ρ) (add_nonneg hk0 hn0)) hN)
        le_rfl
    _ = potentialConstant χ ρ n k / N := by unfold potentialConstant; ring

/-- Uniform `1/N` control of the actual velocity error from the leading
cutoff-plane wave. The constant involves only fixed first and second
cutoff derivatives and is independent of the frequency and point. -/
theorem velocity_remainder_norm_le
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (N : ℝ) (hN : 1 ≤ N) (p : LocalizedStress.SpaceTime d) :
    ‖LocalizedStress.velocity k (LocalizedStress.potential ρ N n k
      (WaveProfile.scalarSource χ N k w)) p -
      (ρ * χ p * Real.cos (WaveProfile.phase N k w p)) • n‖ ≤
      velocityConstant χ ρ n k / N := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hN2 : 0 < N ^ 2 := by positivity
  have hsin : ‖Real.sin (WaveProfile.phase N k w p)‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (WaveProfile.phase N k w p)
  have hcos : ‖Real.cos (WaveProfile.phase N k w p)‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (WaveProfile.phase N k w p)
  have hDk := directionalDerivative_contDiff hχ ((0 : ℝ), k)
  have hDn := directionalDerivative_contDiff hχ ((0 : ℝ), n)
  have hsDk := directionalDerivative_hasCompactSupport hs ((0 : ℝ), k)
  have hsDn := directionalDerivative_hasCompactSupport hs ((0 : ℝ), n)
  have hDkk := directionalDerivative_contDiff hDk ((0 : ℝ), k)
  have hDnk := directionalDerivative_contDiff hDk ((0 : ℝ), n)
  have hsDkk := directionalDerivative_hasCompactSupport hsDk ((0 : ℝ), k)
  have hsDnk := directionalDerivative_hasCompactSupport hsDk ((0 : ℝ), n)
  have hkχ := norm_le_uniformNorm hDk.continuous hsDk p
  have hnχ := norm_le_uniformNorm hDn.continuous hsDn p
  have hkkχ := norm_le_uniformNorm hDkk.continuous hsDkk p
  have hnkχ := norm_le_uniformNorm hDnk.continuous hsDnk p
  have hkk0 := uniformNorm_nonneg hDkk.continuous hsDkk
  have hnk0 := uniformNorm_nonneg hDnk.continuous hsDnk
  rw [WaveProfile.velocity_expansion hχ ρ N hNpos.ne' n k w hk hnk p]
  let a : SpatialVector d := (ρ * χ p * Real.cos (WaveProfile.phase N k w p)) • n
  let b : SpatialVector d := ((ρ / N) * Real.sin (WaveProfile.phase N k w p)) •
    ((2 * directionalDerivative ((0 : ℝ), k) χ p) • n -
      directionalDerivative ((0 : ℝ), n) χ p • k)
  let c : SpatialVector d := ((ρ / N ^ 2) * Real.cos (WaveProfile.phase N k w p)) •
    (directionalDerivative ((0 : ℝ), k) (directionalDerivative ((0 : ℝ), k) χ) p • n -
      directionalDerivative ((0 : ℝ), n) (directionalDerivative ((0 : ℝ), k) χ) p • k)
  have hb : ‖b‖ ≤ (‖ρ‖ / N) *
      (2 * uniformNorm (directionalDerivative ((0 : ℝ), k) χ) +
        uniformNorm (directionalDerivative ((0 : ℝ), n) χ)) := by
    have htwo : ‖2 * directionalDerivative ((0 : ℝ), k) χ p‖ ≤
        2 * uniformNorm (directionalDerivative ((0 : ℝ), k) χ) := by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hkχ (by norm_num : (0 : ℝ) ≤ 2)
    calc
      ‖b‖ ≤ (‖ρ‖ / N) * (‖2 * directionalDerivative ((0 : ℝ), k) χ p‖ +
          ‖directionalDerivative ((0 : ℝ), n) χ p‖) :=
        oscillatory_combination_norm_le ρ N _ hNpos hsin n k hn hk _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add htwo hnχ)
        (div_nonneg (norm_nonneg ρ) hNpos.le)
  have hc : ‖c‖ ≤ (‖ρ‖ / N ^ 2) *
      (uniformNorm (directionalDerivative ((0 : ℝ), k)
        (directionalDerivative ((0 : ℝ), k) χ)) +
        uniformNorm (directionalDerivative ((0 : ℝ), n)
          (directionalDerivative ((0 : ℝ), k) χ))) := by
    calc
      ‖c‖ ≤ (‖ρ‖ / N ^ 2) *
          (‖directionalDerivative ((0 : ℝ), k) (directionalDerivative ((0 : ℝ), k) χ) p‖ +
            ‖directionalDerivative ((0 : ℝ), n) (directionalDerivative ((0 : ℝ), k) χ) p‖) :=
        oscillatory_combination_norm_le ρ (N ^ 2) _ hN2 hcos n k hn hk _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hkkχ hnkχ)
        (div_nonneg (norm_nonneg ρ) hN2.le)
  change ‖(a + b - c) - a‖ ≤ _
  rw [show (a + b - c) - a = b - c by abel]
  calc
    ‖b - c‖ ≤ ‖b‖ + ‖c‖ := norm_sub_le _ _
    _ ≤ (‖ρ‖ / N) *
        (2 * uniformNorm (directionalDerivative ((0 : ℝ), k) χ) +
          uniformNorm (directionalDerivative ((0 : ℝ), n) χ)) +
        (‖ρ‖ / N ^ 2) *
        (uniformNorm (directionalDerivative ((0 : ℝ), k)
          (directionalDerivative ((0 : ℝ), k) χ)) +
          uniformNorm (directionalDerivative ((0 : ℝ), n)
            (directionalDerivative ((0 : ℝ), k) χ))) := add_le_add hb hc
    _ = (‖ρ‖ * (2 * uniformNorm (directionalDerivative ((0 : ℝ), k) χ) +
          uniformNorm (directionalDerivative ((0 : ℝ), n) χ))) / N +
        (‖ρ‖ * (uniformNorm (directionalDerivative ((0 : ℝ), k)
          (directionalDerivative ((0 : ℝ), k) χ)) +
          uniformNorm (directionalDerivative ((0 : ℝ), n)
            (directionalDerivative ((0 : ℝ), k) χ)))) / N ^ 2 := by ring
    _ ≤ (‖ρ‖ * (2 * uniformNorm (directionalDerivative ((0 : ℝ), k) χ) +
          uniformNorm (directionalDerivative ((0 : ℝ), n) χ))) / N +
        (‖ρ‖ * (uniformNorm (directionalDerivative ((0 : ℝ), k)
          (directionalDerivative ((0 : ℝ), k) χ)) +
          uniformNorm (directionalDerivative ((0 : ℝ), n)
            (directionalDerivative ((0 : ℝ), k) χ)))) / N :=
      add_le_add le_rfl (div_sq_le_div (mul_nonneg (norm_nonneg ρ)
        (add_nonneg hkk0 hnk0)) hN)
    _ = velocityConstant χ ρ n k / N := by unfold velocityConstant; ring

/-- Uniform `1/N` control of the actual material derivative of the
potential. Material differentiation of the phase is zero, so its constant
depends only on the material derivative of the fixed cutoff and its spatial
derivatives. The drift is fixed before the frequency and remains arbitrary. -/
theorem materialPotential_norm_le
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (N : ℝ) (hN : 1 ≤ N) (p : LocalizedStress.SpaceTime d) :
    ‖LocalizedStress.materialDerivative w (LocalizedStress.potential ρ N n k
      (WaveProfile.scalarSource χ N k w)) p‖ ≤
      materialPotentialConstant χ ρ n k w / N := by
  have hMχ := directionalDerivative_contDiff hχ ((1 : ℝ), w)
  have hsMχ := directionalDerivative_hasCompactSupport hs ((1 : ℝ), w)
  have heq : directionalDerivative ((1 : ℝ), w) (WaveProfile.scalarSource χ N k w) =
      WaveProfile.scalarSource (directionalDerivative ((1 : ℝ), w) χ) N k w := by
    funext q
    exact WaveProfile.material_scalarSource hχ N k w q
  unfold LocalizedStress.materialDerivative
  rw [LocalizedStress.directionalDerivative_potential ρ N n k
    (WaveProfile.scalarSource_contDiff hχ N k w) ((1 : ℝ), w) p, heq]
  exact potential_norm_le hMχ hsMχ ρ n k w hn hk hnk N hN p

end AdmissibleEuler.WaveBounds

module

public import AdmissibleEuler.PeriodizedStressEstimates
public import AdmissibleEuler.MatrixPerturbation
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbing the actual localized wave remainder into a positive margin

Step D of source Lemma 4 absorbs the velocity and material-potential
remainders after the cutoff, amplitude, directions and background are fixed.
The exact Reynolds remainder contains the factor `w - b - L`, where `L`
is the leading wave. In particular, its interaction with `L` is retained.

All quadratic bounds below use Euclidean vector norms and the outer-product
formula. No operator-norm meaning is assigned to the elementwise matrix norm.
The final absorption statement is conditional on the source's leading
one-quarter margin on a supplied compact space-time set. It does not
construct the cuboids or establish that leading margin.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.PeriodizedWavePositivity

open Set MatrixPerturbation
open scoped BigOperators ContDiff

variable {d : ℕ}

private theorem quadratic_smul (R : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (ξ : SpatialVector d) :
    dotProduct (c • ξ : SpatialVector d) (R.mulVec (c • ξ : SpatialVector d)) =
      c ^ 2 * dotProduct ξ (R.mulVec ξ) := by
  change dotProduct (c • (ξ : Fin d → ℝ)) (R.mulVec (c • (ξ : Fin d → ℝ))) = _
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Positive definiteness supplies a uniform Euclidean quadratic lower
bound. Compactness also covers the empty unit sphere in dimension zero. -/
theorem posDef_uniform_quadratic_lower
    (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) :
    ∃ η : ℝ, 0 < η ∧ ∀ ξ : SpatialVector d,
      η * ‖ξ‖ ^ 2 ≤ dotProduct ξ (R.mulVec ξ) := by
  have hcoe : Continuous (fun ξ : SpatialVector d => (ξ : Fin d → ℝ)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).continuous
  have hq : Continuous (fun ξ : SpatialVector d => dotProduct ξ (R.mulVec ξ)) :=
    hcoe.dotProduct (continuous_const.matrix_mulVec hcoe)
  have hpositive : ∀ ξ ∈ Metric.sphere (0 : SpatialVector d) 1,
      0 < dotProduct ξ (R.mulVec ξ) := by
    intro ξ hξ
    have hnorm : ‖ξ‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hξ
    have hne : ξ ≠ 0 := by
      intro hz
      simp only [hz, norm_zero] at hnorm
      norm_num at hnorm
    have hcoord : (ξ : Fin d → ℝ) ≠ 0 := by
      intro hz
      apply hne
      ext i
      exact congrFun hz i
    simpa only [star_trivial] using hR.dotProduct_mulVec_pos hcoord
  obtain ⟨η, hη, hunit⟩ :=
    (isCompact_sphere (0 : SpatialVector d) 1).exists_forall_le' hq.continuousOn hpositive
  refine ⟨η, hη, ?_⟩
  intro ξ
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  let u : SpatialVector d := ‖ξ‖⁻¹ • ξ
  have hu : u ∈ Metric.sphere (0 : SpatialVector d) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  have hrestore : ‖ξ‖ • u = ξ := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  calc
    η * ‖ξ‖ ^ 2 ≤ dotProduct u (R.mulVec u) * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hunit u hu) (sq_nonneg ‖ξ‖)
    _ = dotProduct (‖ξ‖ • u : SpatialVector d)
        (R.mulVec (‖ξ‖ • u : SpatialVector d)) := by
      exact (mul_comm _ _).trans (quadratic_smul R ‖ξ‖ u).symm
    _ = dotProduct ξ (R.mulVec ξ) := by rw [hrestore]

/-- The actual perturbed Reynolds stress minus the stress of the actual
leading torus wave. All fields are the previously constructed fields. -/
def reynoldsRemainder (χ : LocalizedStress.SpaceTime d → ℝ) (ρ N : ℝ)
    (n k w b : SpatialVector d) (W : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (y : Torus d) : Matrix (Fin d) (Fin d) ℝ :=
  reynoldsStress
      (fun i => (b + PeriodizedWave.velocity χ ρ N n k w t y) i)
      (W + PeriodizedWave.stress χ ρ N n k w t y) -
    reynoldsStress
      (fun i => (b + PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w t y) i)
      (W + LocalizedStress.symmetricTensor w
        (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w t y))

/-- The exact nonlinear remainder, including the interaction of the
velocity error with the leading wave. The material potential is actual. -/
theorem reynoldsRemainder_eq
    {χ : LocalizedStress.SpaceTime d → ℝ} (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w b : SpatialVector d) (W : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (y : Torus d) :
    let L := PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w t y
    let e := PeriodizedWave.velocity χ ρ N n k w t y - L
    let m := SpaceTimePeriodization.periodize
      (LocalizedStress.materialDerivative w
        (PeriodizedWave.euclideanPotential χ ρ N n k w)) t y
    reynoldsRemainder χ ρ N n k w b W t y =
      LocalizedStress.symmetricTensor (w - b - L) e -
        LocalizedStress.symmetricTensor k m -
        Matrix.vecMulVec (e : Fin d → ℝ) (e : Fin d → ℝ) := by
  let L := PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w t y
  let z := PeriodizedWave.velocity χ ρ N n k w t y
  let Z := PeriodizedWave.stress χ ρ N n k w t y
  let m := SpaceTimePeriodization.periodize
    (LocalizedStress.materialDerivative w
      (PeriodizedWave.euclideanPotential χ ρ N n k w)) t y
  have hZ : Z - LocalizedStress.symmetricTensor w L =
      LocalizedStress.symmetricTensor w (z - L) - LocalizedStress.symmetricTensor k m :=
    PeriodizedWave.stress_sub_symmetricTensor_eq hs ρ N n k w L t y
  ext i j
  have hZij := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) hZ
  change Z i j - (w i * L j + w j * L i) =
    (w i * (z j - L j) + w j * (z i - L i)) -
      (k i * m j + k j * m i) at hZij
  change (W i j + Z i j - (b i + z i) * (b j + z j)) -
      (W i j + (w i * L j + w j * L i) - (b i + L i) * (b j + L j)) =
    ((w i - b i - L i) * (z j - L j) +
      (w j - b j - L j) * (z i - L i)) -
      (k i * m j + k j * m i) - (z i - L i) * (z j - L j)
  linear_combination hZij

private theorem abs_dotProduct_le (a ξ : SpatialVector d) :
    |dotProduct a ξ| ≤ ‖a‖ * ‖ξ‖ := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mul_comm] using
    abs_real_inner_le_norm ξ a

private theorem symmetricTensor_quadratic (a b ξ : SpatialVector d) :
    dotProduct ξ ((LocalizedStress.symmetricTensor a b).mulVec ξ) =
      2 * dotProduct a ξ * dotProduct b ξ := by
  have hS : LocalizedStress.symmetricTensor a b =
      Matrix.vecMulVec (a : Fin d → ℝ) (b : Fin d → ℝ) +
        Matrix.vecMulVec (b : Fin d → ℝ) (a : Fin d → ℝ) := by
    ext i j
    change a i * b j + a j * b i = a i * b j + b i * a j
    ring
  rw [hS, Matrix.add_mulVec, dotProduct_add]
  simp only [PerpendicularDirection.outer_mulVec, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm ξ a, dotProduct_comm ξ b]
  ring

private theorem symmetricTensor_quadratic_abs_le (a b ξ : SpatialVector d) :
    |dotProduct ξ ((LocalizedStress.symmetricTensor a b).mulVec ξ)| ≤
      2 * ‖a‖ * ‖b‖ * ‖ξ‖ ^ 2 := by
  rw [symmetricTensor_quadratic, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |dotProduct a ξ| * |dotProduct b ξ| ≤
        (2 * (‖a‖ * ‖ξ‖)) * (‖b‖ * ‖ξ‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (abs_dotProduct_le a ξ) (by norm_num))
        (abs_dotProduct_le b ξ) (abs_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by ring

private theorem outer_self_quadratic_abs_le (e ξ : SpatialVector d) :
    |dotProduct ξ ((Matrix.vecMulVec (e : Fin d → ℝ) (e : Fin d → ℝ)).mulVec ξ)| ≤
      ‖e‖ ^ 2 * ‖ξ‖ ^ 2 := by
  calc
    _ = |dotProduct e ξ| * |dotProduct e ξ| := by
      rw [quadratic_outer_self, abs_pow, pow_two]
    _ ≤ (‖e‖ * ‖ξ‖) * (‖e‖ * ‖ξ‖) :=
      mul_le_mul (abs_dotProduct_le e ξ) (abs_dotProduct_le e ξ)
        (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

private theorem structured_quadratic_abs_le (v e k m ξ : SpatialVector d) :
    |dotProduct ξ ((LocalizedStress.symmetricTensor v e -
      LocalizedStress.symmetricTensor k m -
      Matrix.vecMulVec (e : Fin d → ℝ) (e : Fin d → ℝ)).mulVec ξ)| ≤
      (2 * ‖v‖ * ‖e‖ + 2 * ‖k‖ * ‖m‖ + ‖e‖ ^ 2) * ‖ξ‖ ^ 2 := by
  simp only [Matrix.sub_mulVec, dotProduct_sub]
  calc
    _ ≤ (|dotProduct ξ ((LocalizedStress.symmetricTensor v e).mulVec ξ)| +
          |dotProduct ξ ((LocalizedStress.symmetricTensor k m).mulVec ξ)|) +
        |dotProduct ξ ((Matrix.vecMulVec (e : Fin d → ℝ) (e : Fin d → ℝ)).mulVec ξ)| := by
      have h₁ := norm_sub_le
        (dotProduct ξ ((LocalizedStress.symmetricTensor v e).mulVec ξ) -
          dotProduct ξ ((LocalizedStress.symmetricTensor k m).mulVec ξ))
        (dotProduct ξ ((Matrix.vecMulVec (e : Fin d → ℝ) (e : Fin d → ℝ)).mulVec ξ))
      have h₂ := norm_sub_le
        (dotProduct ξ ((LocalizedStress.symmetricTensor v e).mulVec ξ))
        (dotProduct ξ ((LocalizedStress.symmetricTensor k m).mulVec ξ))
      simp only [Real.norm_eq_abs] at h₁ h₂
      exact h₁.trans (add_le_add h₂ le_rfl)
    _ ≤ (2 * ‖v‖ * ‖e‖ * ‖ξ‖ ^ 2 + 2 * ‖k‖ * ‖m‖ * ‖ξ‖ ^ 2) +
        ‖e‖ ^ 2 * ‖ξ‖ ^ 2 :=
      add_le_add (add_le_add (symmetricTensor_quadratic_abs_le v e ξ)
        (symmetricTensor_quadratic_abs_le k m ξ)) (outer_self_quadratic_abs_le e ξ)
    _ = _ := by ring

/-- A dimension-free bound for the actual Reynolds remainder, retaining
the exact tensor structure instead of an elementwise matrix-norm bound. -/
theorem reynoldsRemainder_quadratic_le
    {χ : LocalizedStress.SpaceTime d → ℝ} (hs : HasCompactSupport χ)
    (ρ N : ℝ) (n k w b : SpatialVector d) (W : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (y : Torus d) (ξ : SpatialVector d) :
    let L := PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w t y
    let e := PeriodizedWave.velocity χ ρ N n k w t y - L
    let m := SpaceTimePeriodization.periodize
      (LocalizedStress.materialDerivative w
        (PeriodizedWave.euclideanPotential χ ρ N n k w)) t y
    |dotProduct ξ ((reynoldsRemainder χ ρ N n k w b W t y).mulVec ξ)| ≤
      (2 * ‖w - b - L‖ * ‖e‖ + 2 * ‖k‖ * ‖m‖ + ‖e‖ ^ 2) * ‖ξ‖ ^ 2 := by
  dsimp only
  rw [reynoldsRemainder_eq hs ρ N n k w b W t y]
  exact structured_quadratic_abs_le _ _ _ _ ξ

private theorem waveConstants_nonneg
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0) :
    0 ≤ WaveBounds.velocityConstant χ ρ n k ∧
      0 ≤ WaveBounds.materialPotentialConstant χ ρ n k w := by
  constructor
  · have h := WaveBounds.velocity_remainder_norm_le hχ hs ρ n k w hn hk hnk
      1 le_rfl (0 : LocalizedStress.SpaceTime d)
    simpa only [div_one] using (norm_nonneg _).trans h
  · have h := WaveBounds.materialPotential_norm_le hχ hs ρ n k w hn hk hnk
      1 le_rfl (0 : LocalizedStress.SpaceTime d)
    simpa only [div_one] using (norm_nonneg _).trans h

/-- The source remainder constant, fixed before the frequency. Here `B`
bounds the difference of the frozen drift and the background velocity. -/
def reynoldsErrorConstant (χ : LocalizedStress.SpaceTime d → ℝ) (ρ : ℝ)
    (n k w : SpatialVector d) (B : ℝ) : ℝ :=
  2 * (B + |ρ| * WaveBounds.uniformNorm χ) * WaveBounds.velocityConstant χ ρ n k +
    2 * WaveBounds.materialPotentialConstant χ ρ n k w +
    (WaveBounds.velocityConstant χ ρ n k) ^ 2

/-- The quadratic form of the actual Reynolds remainder is bounded by
the fixed source constant divided by frequency, with no dimension factor. -/
theorem reynoldsRemainder_quadratic_le_inv
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w b : SpatialVector d) (W : Matrix (Fin d) (Fin d) ℝ)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (B : ℝ) (hB : ‖w - b‖ ≤ B) (N : ℝ) (hN : 1 ≤ N)
    (t : ℝ) (y : Torus d) (ξ : SpatialVector d) :
    |dotProduct ξ ((reynoldsRemainder χ ρ N n k w b W t y).mulVec ξ)| ≤
      (reynoldsErrorConstant χ ρ n k w B / N) * ‖ξ‖ ^ 2 := by
  let A := |ρ| * WaveBounds.uniformNorm χ
  let Cv := WaveBounds.velocityConstant χ ρ n k
  let Cm := WaveBounds.materialPotentialConstant χ ρ n k w
  let L := PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w t y
  let e := PeriodizedWave.velocity χ ρ N n k w t y - L
  let m := SpaceTimePeriodization.periodize
    (LocalizedStress.materialDerivative w
      (PeriodizedWave.euclideanPotential χ ρ N n k w)) t y
  have hB0 : 0 ≤ B := (norm_nonneg (w - b)).trans hB
  have hA0 : 0 ≤ A :=
    mul_nonneg (abs_nonneg ρ) (WaveBounds.uniformNorm_nonneg hχ.continuous hs)
  obtain ⟨hCv, _hCm⟩ := waveConstants_nonneg hχ hs ρ n k w hn hk hnk
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hL : ‖L‖ ≤ A := by
    simpa only [Real.norm_eq_abs] using
      PeriodizedWaveEstimates.leadingVelocity_norm_le hχ hs hchart ρ N n k w hn t y
  have he : ‖e‖ ≤ Cv / N :=
    PeriodizedWaveEstimates.velocity_remainder_norm_le
      hχ hs hchart ρ n k w hn hk hnk N hN t y
  have hm : ‖m‖ ≤ Cm / N :=
    PeriodizedStressEstimates.materialPotential_norm_le
      hχ hs hchart ρ n k w hn hk hnk N hN t y
  have hv : ‖w - b - L‖ ≤ B + A :=
    (norm_sub_le (w - b) L).trans (add_le_add hB hL)
  have hCvN : Cv / N ≤ Cv := by
    simpa only [div_one] using div_le_div_of_nonneg_left hCv zero_lt_one hN
  have heSq : ‖e‖ ^ 2 ≤ Cv ^ 2 / N := by
    calc
      ‖e‖ ^ 2 = ‖e‖ * ‖e‖ := pow_two _
      _ ≤ (Cv / N) * Cv :=
        mul_le_mul he (he.trans hCvN) (norm_nonneg _) (div_nonneg hCv hNpos.le)
      _ = _ := by ring
  have hcoef : 2 * ‖w - b - L‖ * ‖e‖ + 2 * ‖k‖ * ‖m‖ + ‖e‖ ^ 2 ≤
      reynoldsErrorConstant χ ρ n k w B / N := by
    calc
      _ = 2 * ‖w - b - L‖ * ‖e‖ + 2 * ‖m‖ + ‖e‖ ^ 2 := by
        rw [hk, mul_one]
      _ ≤ 2 * (B + A) * (Cv / N) + 2 * (Cm / N) + Cv ^ 2 / N :=
        add_le_add (add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num)) he
            (norm_nonneg _) (mul_nonneg (by norm_num) (add_nonneg hB0 hA0)))
          (mul_le_mul_of_nonneg_left hm (by norm_num))) heSq
      _ = _ := by
        dsimp only [reynoldsErrorConstant, A, Cv, Cm]
        ring
  have hstructured := reynoldsRemainder_quadratic_le hs ρ N n k w b W t y ξ
  exact hstructured.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖ξ‖))

private theorem isHermitian_of_transpose_eq
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.transpose = M) : M.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simpa only [star_trivial, Matrix.transpose_apply] using
    congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) hM

private theorem reynoldsStress_isHermitian (b : Fin d → ℝ)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHermitian) :
    (reynoldsStress b W).IsHermitian :=
  hW.sub (isHermitian_of_transpose_eq (outer_self_symmetric b))

private theorem quarter_margin_absorption
    (Rbar Rlead Ractual : Matrix (Fin d) (Fin d) ℝ)
    (hRbar : Rbar.PosDef) (hactual : Ractual.IsHermitian)
    (hlead : ∀ ξ : SpatialVector d,
      (1 / 4 : ℝ) * dotProduct ξ (Rbar.mulVec ξ) ≤ dotProduct ξ (Rlead.mulVec ξ))
    (herr : ∀ ξ : SpatialVector d,
      |dotProduct ξ ((Ractual - Rlead).mulVec ξ)| ≤
        (1 / 8 : ℝ) * dotProduct ξ (Rbar.mulVec ξ)) :
    (Ractual - (1 / 8 : ℝ) • Rbar).PosSemidef ∧ Ractual.PosDef := by
  have hquad (ξ : SpatialVector d) :
      (1 / 8 : ℝ) * dotProduct ξ (Rbar.mulVec ξ) ≤ dotProduct ξ (Ractual.mulVec ξ) := by
    have he := herr ξ
    simp only [Matrix.sub_mulVec, dotProduct_sub] at he
    have he' := (abs_le.mp he).1
    have hl := hlead ξ
    linarith
  have hquadPi (x : Fin d → ℝ) :
      (1 / 8 : ℝ) * dotProduct x (Rbar.mulVec x) ≤ dotProduct x (Ractual.mulVec x) := by
    let ξ : SpatialVector d := (EuclideanSpace.equiv (Fin d) ℝ).symm x
    have hξ : (ξ : Fin d → ℝ) = x :=
      (EuclideanSpace.equiv (Fin d) ℝ).apply_symm_apply x
    simpa only [hξ] using hquad ξ
  constructor
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hactual.sub (hRbar.isHermitian.smul (IsSelfAdjoint.all (1 / 8 : ℝ))))
    intro x
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] using sub_nonneg.mpr (hquadPi x)
  · apply Matrix.PosDef.of_dotProduct_mulVec_pos hactual
    intro x hx
    have hpos : 0 < dotProduct x (Rbar.mulVec x) := by
      simpa only [star_trivial] using hRbar.dotProduct_mulVec_pos hx
    simpa only [star_trivial] using
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 8) hpos).trans_le (hquadPi x)

/-- On a supplied compact space-time set, the actual localized wave
preserves an eighth of the fixed positive reference matrix and is strictly
positive for all sufficiently large frequencies. The source leading
quarter-margin is an explicit hypothesis. The proof chooses a bound `B`
and a coercivity constant `η` before setting `N₀ = max 1 (8C / η)`. -/
theorem exists_frequency_reynolds_posDef
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ℝ) (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (K : Set (ℝ × Torus d)) (hK : IsCompact K)
    (b : ℝ × Torus d → SpatialVector d) (hb : ContinuousOn b K)
    (W : ℝ × Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ p ∈ K, (W p).transpose = W p)
    (Rbar : Matrix (Fin d) (Fin d) ℝ) (hRbar : Rbar.PosDef)
    (hlead : ∀ (N : ℝ), 1 ≤ N → ∀ p ∈ K, ∀ ξ : SpatialVector d,
      (1 / 4 : ℝ) * dotProduct ξ (Rbar.mulVec ξ) ≤
        dotProduct ξ ((reynoldsStress
          (fun i => (b p + PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2) i)
          (W p + LocalizedStress.symmetricTensor w
            (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2))).mulVec ξ)) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ (N : ℝ), N₀ ≤ N → ∀ p ∈ K,
      (reynoldsStress
          (fun i => (b p + PeriodizedWave.velocity χ ρ N n k w p.1 p.2) i)
          (W p + PeriodizedWave.stress χ ρ N n k w p.1 p.2) -
        (1 / 8 : ℝ) • Rbar).PosSemidef ∧
      (reynoldsStress
        (fun i => (b p + PeriodizedWave.velocity χ ρ N n k w p.1 p.2) i)
        (W p + PeriodizedWave.stress χ ρ N n k w p.1 p.2)).PosDef := by
  have hb' : ContinuousOn (fun p => w - b p) K := continuousOn_const.sub hb
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hb'
  let B : ℝ := max B₀ 0
  have hB : ∀ p ∈ K, ‖w - b p‖ ≤ B := fun p hp =>
    (hB₀ p hp).trans (le_max_left B₀ 0)
  obtain ⟨η, hη, hcoercive⟩ := posDef_uniform_quadratic_lower Rbar hRbar
  let C := reynoldsErrorConstant χ ρ n k w B
  refine ⟨max 1 (8 * C / η), le_max_left _ _, ?_⟩
  intro N hN p hp
  have hN1 : 1 ≤ N := (le_max_left 1 (8 * C / η)).trans hN
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hCN : C / N ≤ η / 8 := by
    have hthreshold : 8 * C / η ≤ N := (le_max_right 1 (8 * C / η)).trans hN
    have hmul : 8 * C ≤ N * η := (div_le_iff₀ hη).mp hthreshold
    apply (div_le_iff₀ hNpos).mpr
    nlinarith
  let Ractual := reynoldsStress
    (fun i => (b p + PeriodizedWave.velocity χ ρ N n k w p.1 p.2) i)
    (W p + PeriodizedWave.stress χ ρ N n k w p.1 p.2)
  let Rlead := reynoldsStress
    (fun i => (b p + PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2) i)
    (W p + LocalizedStress.symmetricTensor w
      (PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w p.1 p.2))
  have hactual : Ractual.IsHermitian := reynoldsStress_isHermitian _
    ((isHermitian_of_transpose_eq (hW p hp)).add
      (isHermitian_of_transpose_eq (PeriodizedWave.stress_symmetric hs ρ N n k w p.1 p.2)))
  apply quarter_margin_absorption Rbar Rlead Ractual hRbar hactual (hlead N hN1 p hp)
  intro ξ
  change |dotProduct ξ ((reynoldsRemainder χ ρ N n k w (b p) (W p) p.1 p.2).mulVec ξ)| ≤ _
  calc
    _ ≤ (C / N) * ‖ξ‖ ^ 2 := reynoldsRemainder_quadratic_le_inv
      hχ hs hchart ρ n k w (b p) (W p) hn hk hnk B (hB p hp) N hN1 p.1 p.2 ξ
    _ ≤ (η / 8) * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hCN (sq_nonneg ‖ξ‖)
    _ ≤ (1 / 8 : ℝ) * dotProduct ξ (Rbar.mulVec ξ) := by
      have h := mul_le_mul_of_nonneg_left (hcoercive ξ) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      nlinarith

/-- The actual leading torus wave has a scalar amplitude in the source
interval `[-ρ,ρ]`. Only the absolute cutoff bound is needed; the paper's
stronger condition `0 ≤ χ ≤ 1` implies it. -/
theorem leadingVelocity_eq_smul_of_cutoff_bound
    {χ : LocalizedStress.SpaceTime d → ℝ}
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (hcut : ∀ p, |χ p| ≤ 1) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (N : ℝ) (n k w : SpatialVector d) (t : ℝ) (y : Torus d) :
    ∃ r : ℝ, |r| ≤ ρ ∧
      PeriodizedWaveEstimates.leadingVelocity χ ρ N n k w t y = r • n := by
  let x := torusRepresentative y
  let r := ρ * χ (t, x) * Real.cos (WaveProfile.phase N k w (t, x))
  refine ⟨r, ?_, ?_⟩
  · dsimp only [r]
    rw [abs_mul, abs_mul, abs_of_nonneg hρ]
    calc
      ρ * |χ (t, x)| * |Real.cos (WaveProfile.phase N k w (t, x))| ≤
          (ρ * 1) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hcut (t, x)) hρ)
          (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg hρ zero_le_one)
      _ = ρ := by ring
  · simpa only [x, r, torusProjection_representative] using
      PeriodizedWaveEstimates.leadingVelocity_projection_eq hchart ρ N n k w t x
        (PeriodizedWaveEstimates.representative_mem_spatialChart y)

/-- The source Step B margin for every scalar amplitude supplies the
leading-wave hypothesis of the actual Step D absorption theorem. The same
cutoff and actual velocity/stress fields are retained for all large N. -/
theorem exists_frequency_reynolds_posDef_of_amplitude_margin
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ)
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (hcut : ∀ p, |χ p| ≤ 1) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (n k w : SpatialVector d)
    (hn : ‖n‖ = 1) (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0)
    (K : Set (ℝ × Torus d)) (hK : IsCompact K)
    (b : ℝ × Torus d → SpatialVector d) (hb : ContinuousOn b K)
    (W : ℝ × Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ p ∈ K, (W p).transpose = W p)
    (Rbar : Matrix (Fin d) (Fin d) ℝ) (hRbar : Rbar.PosDef)
    (hmargin : ∀ p ∈ K, ∀ r : ℝ, |r| ≤ ρ → ∀ ξ : SpatialVector d,
      (1 / 4 : ℝ) * dotProduct ξ (Rbar.mulVec ξ) ≤
        dotProduct ξ ((reynoldsStress
          ((fun i => b p i) + velocityIncrement (fun i => n i) r)
          (W p + momentIncrement (fun i => w i) (fun i => n i) r)).mulVec ξ)) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ (N : ℝ), N₀ ≤ N → ∀ p ∈ K,
      (reynoldsStress
          (fun i => (b p + PeriodizedWave.velocity χ ρ N n k w p.1 p.2) i)
          (W p + PeriodizedWave.stress χ ρ N n k w p.1 p.2) -
        (1 / 8 : ℝ) • Rbar).PosSemidef ∧
      (reynoldsStress
        (fun i => (b p + PeriodizedWave.velocity χ ρ N n k w p.1 p.2) i)
        (W p + PeriodizedWave.stress χ ρ N n k w p.1 p.2)).PosDef := by
  apply exists_frequency_reynolds_posDef hχ hs hchart ρ n k w hn hk hnk
    K hK b hb W hW Rbar hRbar
  intro N _hN p hp ξ
  obtain ⟨r, hr, hL⟩ :=
    leadingVelocity_eq_smul_of_cutoff_bound hchart hcut ρ hρ N n k w p.1 p.2
  rw [hL]
  have hZ : LocalizedStress.symmetricTensor w (r • n) =
      momentIncrement (fun i => w i) (fun i => n i) r := by
    ext i j
    change w i * (r * n j) + w j * (r * n i) =
      (2 * r) * ((1 / 2 : ℝ) * (n i * w j + n j * w i))
    ring
  rw [hZ]
  exact hmargin p hp r hr ξ

end AdmissibleEuler.PeriodizedWavePositivity

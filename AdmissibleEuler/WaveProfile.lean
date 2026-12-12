module

public import AdmissibleEuler.LocalizedStress
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact cutoff-plane-wave formulas

For `θ(t,x) = N ⟪k, x - t w⟫` and the smooth scalar source
`ψ = χ cos θ`, this file derives the paper's localized potential and velocity
directly from their actual Fréchet derivatives. The velocity formula separates
the leading wave from the explicit terms carrying `1/N` and `1/N²`.

No error estimate or oscillatory limit is assumed. The only geometric inputs
for the leading-wave formulas are that `k` is a unit vector and that `n` is
perpendicular to `k`; the drift `w` is arbitrary. Bounds on the cutoff and its
derivatives, compact support, and averaging are separate obligations.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.WaveProfile

open LocalizedPotential
open scoped ContDiff

section ScalarCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product rule for genuine scalar directional derivatives. -/
theorem directionalDerivative_mul {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    directionalDerivative v (fun y ↦ f y * g y) x =
      directionalDerivative v f x * g x + f x * directionalDerivative v g x := by
  unfold directionalDerivative
  rw [fderiv_fun_mul hf hg]
  change f x * (fderiv ℝ g x v) + g x * (fderiv ℝ f x v) = _
  ring

/-- Directional derivatives respect subtraction of differentiable functions. -/
theorem directionalDerivative_sub {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    directionalDerivative v (fun y ↦ f y - g y) x =
      directionalDerivative v f x - directionalDerivative v g x := by
  unfold directionalDerivative
  rw [fderiv_fun_sub hf hg]
  rfl

/-- A constant scalar factors out of a genuine directional derivative. -/
theorem directionalDerivative_const_mul {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) (v : E) :
    directionalDerivative v (fun y ↦ c * f y) x = c * directionalDerivative v f x := by
  change (fderiv ℝ (fun y ↦ c • f y) x) v = _
  rw [fderiv_fun_const_smul hf c]
  rfl

/-- The cosine chain rule in a constant direction. -/
theorem directionalDerivative_cos {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    directionalDerivative v (fun y ↦ Real.cos (f y)) x =
      -Real.sin (f x) * directionalDerivative v f x := by
  unfold directionalDerivative
  rw [hf.hasFDerivAt.cos.fderiv]
  rfl

/-- The sine chain rule in a constant direction. -/
theorem directionalDerivative_sin {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    directionalDerivative v (fun y ↦ Real.sin (f y)) x =
      Real.cos (f x) * directionalDerivative v f x := by
  unfold directionalDerivative
  rw [hf.hasFDerivAt.sin.fderiv]
  rfl

end ScalarCalculus

variable {d : ℕ}

/-- The exact transported oscillatory phase from the paper. -/
def phase (N : ℝ) (k w : SpatialVector d) (p : LocalizedStress.SpaceTime d) : ℝ :=
  N * inner ℝ k (p.2 - p.1 • w)

/-- The continuous linear map representing the actual spacetime phase. -/
def phaseLinear (N : ℝ) (k w : SpatialVector d) :
    LocalizedStress.SpaceTime d →L[ℝ] ℝ :=
  N • ((InnerProductSpace.toDual ℝ (SpatialVector d) k).comp
      (ContinuousLinearMap.snd ℝ ℝ (SpatialVector d)) -
    (inner ℝ k w) • (ContinuousLinearMap.fst ℝ ℝ (SpatialVector d)))

/-- The linear-map expression agrees exactly with the displayed phase. -/
theorem phase_eq_linear (N : ℝ) (k w : SpatialVector d) :
    phase N k w = (phaseLinear N k w : LocalizedStress.SpaceTime d → ℝ) := by
  funext p
  change N * inner ℝ k (p.2 - p.1 • w) =
    N * (inner ℝ k p.2 - (inner ℝ k w) * p.1)
  rw [inner_sub_right, inner_smul_right]
  ring

/-- The exact phase is jointly smooth in time and space. -/
theorem phase_contDiff (N : ℝ) (k w : SpatialVector d) :
    ContDiff ℝ ∞ (phase N k w) := by
  rw [phase_eq_linear]
  exact (phaseLinear N k w).contDiff

/-- Since the phase is linear, its directional derivative is its value
on the direction vector, independently of the evaluation point. -/
theorem directionalDerivative_phase (N : ℝ) (k w : SpatialVector d)
    (v p : LocalizedStress.SpaceTime d) :
    directionalDerivative v (phase N k w) p = phase N k w v := by
  rw [phase_eq_linear]
  unfold directionalDerivative
  rw [ContinuousLinearMap.fderiv]

/-- The transported phase vanishes on the material direction `(1,w)`. -/
@[simp]
theorem phase_material (N : ℝ) (k w : SpatialVector d) :
    phase N k w ((1 : ℝ), w) = 0 := by
  simp [phase]

/-- The genuine material derivative of the oscillatory cosine vanishes. -/
theorem material_cos_eq_zero (N : ℝ) (k w : SpatialVector d)
    (p : LocalizedStress.SpaceTime d) :
    directionalDerivative ((1 : ℝ), w) (fun q ↦ Real.cos (phase N k w q)) p = 0 := by
  rw [directionalDerivative_cos (((phase_contDiff N k w).differentiable (by simp)) p),
    directionalDerivative_phase, phase_material, mul_zero]

/-- Unit length gives the exact spatial phase derivative in direction `k`. -/
theorem phase_spatial_self (N : ℝ) (k w : SpatialVector d) (hk : ‖k‖ = 1) :
    phase N k w ((0 : ℝ), k) = N := by
  simp [phase, real_inner_self_eq_norm_sq, hk]

/-- Perpendicularity gives a zero spatial phase derivative in direction `n`. -/
theorem phase_spatial_perpendicular (N : ℝ) (n k w : SpatialVector d)
    (hnk : inner ℝ n k = 0) : phase N k w ((0 : ℝ), n) = 0 := by
  have hkn : inner ℝ k n = 0 := inner_eq_zero_symm.mp hnk
  simp [phase, hkn]

/-- The actual smooth cutoff multiplied by the transported cosine. -/
def scalarSource (χ : LocalizedStress.SpaceTime d → ℝ) (N : ℝ)
    (k w : SpatialVector d) (p : LocalizedStress.SpaceTime d) : ℝ :=
  χ p * Real.cos (phase N k w p)

/-- The source used in the potential is jointly smooth. -/
theorem scalarSource_contDiff {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (N : ℝ) (k w : SpatialVector d) :
    ContDiff ℝ ∞ (scalarSource χ N k w) :=
  hχ.mul (phase_contDiff N k w).cos

/-- The exact first derivative of the cutoff-plane-wave source. -/
theorem directionalDerivative_scalarSource {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (N : ℝ) (k w : SpatialVector d)
    (v p : LocalizedStress.SpaceTime d) :
    directionalDerivative v (scalarSource χ N k w) p =
      directionalDerivative v χ p * Real.cos (phase N k w p) -
        phase N k w v * χ p * Real.sin (phase N k w p) := by
  have hphase := ((phase_contDiff N k w).differentiable (by simp)) p
  unfold scalarSource
  rw [directionalDerivative_mul ((hχ.differentiable (by simp)) p) hphase.cos,
    directionalDerivative_cos hphase, directionalDerivative_phase]
  ring

/-- The exact second derivative. Every remainder term is an actual first
or second derivative of the cutoff; no error estimate is postulated. -/
theorem directionalDerivative_scalarSource_twice
    {χ : LocalizedStress.SpaceTime d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (N : ℝ) (k w : SpatialVector d) (u v p : LocalizedStress.SpaceTime d) :
    directionalDerivative u (directionalDerivative v (scalarSource χ N k w)) p =
      directionalDerivative u (directionalDerivative v χ) p * Real.cos (phase N k w p) -
        (phase N k w v * directionalDerivative u χ p +
          phase N k w u * directionalDerivative v χ p) * Real.sin (phase N k w p) -
        (phase N k w u * phase N k w v) * χ p * Real.cos (phase N k w p) := by
  have hphase := ((phase_contDiff N k w).differentiable (by simp)) p
  have hDχ := directionalDerivative_contDiff hχ v
  have hright : DifferentiableAt ℝ
      (fun q ↦ phase N k w v * (χ q * Real.sin (phase N k w q))) p := by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      ((((hχ.mul (phase_contDiff N k w).sin).const_smul
        (phase N k w v)).differentiable (by simp)) p)
  have hfirst : directionalDerivative v (scalarSource χ N k w) =
      fun q ↦ directionalDerivative v χ q * Real.cos (phase N k w q) -
        phase N k w v * (χ q * Real.sin (phase N k w q)) := by
    funext q
    rw [directionalDerivative_scalarSource hχ N k w v q]
    ring
  rw [hfirst, directionalDerivative_sub
    (((hDχ.mul (phase_contDiff N k w).cos).differentiable (by simp)) p)
    hright,
    directionalDerivative_mul ((hDχ.differentiable (by simp)) p) hphase.cos,
    directionalDerivative_const_mul
      (((hχ.mul (phase_contDiff N k w).sin).differentiable (by simp)) p),
    directionalDerivative_mul ((hχ.differentiable (by simp)) p) hphase.sin,
    directionalDerivative_cos hphase, directionalDerivative_sin hphase,
    directionalDerivative_phase]
  ring

/-- Material differentiation of the source differentiates only the cutoff. -/
theorem material_scalarSource {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (N : ℝ) (k w : SpatialVector d)
    (p : LocalizedStress.SpaceTime d) :
    directionalDerivative ((1 : ℝ), w) (scalarSource χ N k w) p =
      directionalDerivative ((1 : ℝ), w) χ p * Real.cos (phase N k w p) := by
  simpa only [phase_material, zero_mul, sub_zero] using
    directionalDerivative_scalarSource hχ N k w ((1 : ℝ), w) p

/-- The exact cutoff potential: its main term carries `1/N`, and its
cutoff-derivative correction carries `1/N²`. -/
theorem potential_expansion {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (ρ N : ℝ) (hN : N ≠ 0) (n k w : SpatialVector d)
    (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0) (p : LocalizedStress.SpaceTime d) :
    LocalizedStress.potential ρ N n k (scalarSource χ N k w) p =
      ((ρ / N) * χ p * Real.sin (phase N k w p)) • n -
      ((ρ / N ^ 2) * Real.cos (phase N k w p)) •
        (directionalDerivative ((0 : ℝ), k) χ p • n -
          directionalDerivative ((0 : ℝ), n) χ p • k) := by
  unfold LocalizedStress.potential
  rw [directionalDerivative_scalarSource hχ N k w ((0 : ℝ), k) p,
    directionalDerivative_scalarSource hχ N k w ((0 : ℝ), n) p,
    phase_spatial_self N k w hk, phase_spatial_perpendicular N n k w hnk]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hN] <;> ring

/-- The exact expansion of the actual perturbation velocity. The two
corrections involve only derivatives of the cutoff and explicitly carry
`1/N` and `1/N²`, respectively. -/
theorem velocity_expansion {χ : LocalizedStress.SpaceTime d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (ρ N : ℝ) (hN : N ≠ 0) (n k w : SpatialVector d)
    (hk : ‖k‖ = 1) (hnk : inner ℝ n k = 0) (p : LocalizedStress.SpaceTime d) :
    LocalizedStress.velocity k (LocalizedStress.potential ρ N n k
      (scalarSource χ N k w)) p =
      (ρ * χ p * Real.cos (phase N k w p)) • n +
      ((ρ / N) * Real.sin (phase N k w p)) •
        ((2 * directionalDerivative ((0 : ℝ), k) χ p) • n -
          directionalDerivative ((0 : ℝ), n) χ p • k) -
      ((ρ / N ^ 2) * Real.cos (phase N k w p)) •
        (directionalDerivative ((0 : ℝ), k)
            (directionalDerivative ((0 : ℝ), k) χ) p • n -
          directionalDerivative ((0 : ℝ), n)
            (directionalDerivative ((0 : ℝ), k) χ) p • k) := by
  unfold LocalizedStress.velocity
  rw [LocalizedStress.directionalDerivative_potential ρ N n k
    (scalarSource_contDiff hχ N k w) ((0 : ℝ), k) p]
  unfold LocalizedStress.potential
  rw [directionalDerivative_scalarSource_twice hχ N k w ((0 : ℝ), k) ((0 : ℝ), k) p,
    directionalDerivative_scalarSource_twice hχ N k w ((0 : ℝ), n) ((0 : ℝ), k) p,
    phase_spatial_self N k w hk, phase_spatial_perpendicular N n k w hnk]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [hN] <;> ring

end AdmissibleEuler.WaveProfile

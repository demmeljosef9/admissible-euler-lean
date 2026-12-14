module

public import AdmissibleEuler.LocalizedPotential
public import AdmissibleEuler.MatrixPerturbation
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Matrix.Normed

/-!
# The time-dependent stress cancellation in Lemma 4

The spacetime potential uses the actual derivatives of a smooth scalar
function on `ℝ × ℝᵈ`. Spatial differentiation is differentiation in direction
`(0,v)`, and the material derivative for the arbitrary constant drift `w` is
differentiation in direction `(1,w)`. The slice lemmas identify these with
ordinary partial spatial and time derivatives.

For `z = (k · ∇)Q`, the stress is exactly
`Z = 2 [w ⊗ z - k ⊗ D_w Q]_sym`, as in the paper. Its divergence equals
`-∂ₜz`. All derivative interchanges follow from smoothness of the actual
scalar source; no PDE or divergence identity is assumed in the final theorem.
Compact support, passage to the torus, and the oscillatory estimates are
separate obligations.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.LocalizedStress

open LocalizedPotential
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

abbrev SpaceTime (d : ℕ) := ℝ × SpatialVector d

variable {d : ℕ}

section SliceDerivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restricting the joint derivative to a spatial direction gives the
actual derivative of the fixed-time spatial slice. -/
theorem directionalDerivative_spatial_slice {f : SpaceTime d → F}
    {t : ℝ} {x : SpatialVector d} (hf : DifferentiableAt ℝ f (t, x))
    (v : SpatialVector d) :
    directionalDerivative v (fun y ↦ f (t, y)) x =
      directionalDerivative ((0 : ℝ), v) f (t, x) := by
  have h := hf.hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  exact congrArg (fun L : SpatialVector d →L[ℝ] F ↦ L v) h.fderiv

/-- The derivative in the time direction is the ordinary derivative of
the fixed-space time curve. -/
theorem directionalDerivative_time_slice {f : SpaceTime d → F}
    {t : ℝ} {x : SpatialVector d} (hf : DifferentiableAt ℝ f (t, x)) :
    directionalDerivative ((1 : ℝ), (0 : SpatialVector d)) f (t, x) =
      deriv (fun s : ℝ ↦ f (s, x)) t := by
  have h := hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact h.deriv.symm

end SliceDerivatives

/-- Spatial divergence, computed using actual joint directional derivatives. -/
def spatialDivergence (Q : SpaceTime d → SpatialVector d) (p : SpaceTime d) : ℝ :=
  ∑ i : Fin d, (directionalDerivative
    ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) Q p) i

/-- The joint-coordinate definition is the ordinary Euclidean divergence
of the spatial slice. -/
theorem spatialDivergence_eq_slice {Q : SpaceTime d → SpatialVector d}
    {p : SpaceTime d} (hQ : DifferentiableAt ℝ Q p) :
    spatialDivergence Q p = LocalizedPotential.divergence (fun y ↦ Q (p.1, y)) p.2 := by
  unfold spatialDivergence LocalizedPotential.divergence
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun v : SpatialVector d ↦ v i)
    (directionalDerivative_spatial_slice hQ (EuclideanSpace.single i (1 : ℝ))).symm

/-- The time-dependent potential with the exact scalar normalization in
the paper. Its scalar source will later be the cutoff times the cosine. -/
def potential (ρ N : ℝ) (n k : SpatialVector d) (ψ : SpaceTime d → ℝ)
    (p : SpaceTime d) : SpatialVector d :=
  (-(2 * ρ) / N ^ 2) • ((1 / 2 : ℝ) •
    (directionalDerivative ((0 : ℝ), k) ψ p • n -
      directionalDerivative ((0 : ℝ), n) ψ p • k))

/-- The joint potential agrees with the already defined Euclidean
potential on each time slice. -/
theorem potential_eq_slice (ρ N : ℝ) (n k : SpatialVector d)
    {ψ : SpaceTime d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (p : SpaceTime d) :
    potential ρ N n k ψ p =
      LocalizedPotential.potential ρ N n k (fun y ↦ ψ (p.1, y)) p.2 := by
  unfold potential LocalizedPotential.potential LocalizedPotential.antisymmetricPotential
  rw [directionalDerivative_spatial_slice ((hψ.differentiable (by simp)) p) k,
    directionalDerivative_spatial_slice ((hψ.differentiable (by simp)) p) n]

/-- The actual joint potential is smooth in both time and space. -/
theorem potential_contDiff (ρ N : ℝ) (n k : SpatialVector d)
    {ψ : SpaceTime d → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (potential ρ N n k ψ) := by
  exact ((((directionalDerivative_contDiff hψ ((0 : ℝ), k)).smul_const n).sub
    ((directionalDerivative_contDiff hψ ((0 : ℝ), n)).smul_const k)).const_smul
      (1 / 2 : ℝ)).const_smul (-(2 * ρ) / N ^ 2)

/-- Every fixed-time potential has zero spatial divergence. -/
theorem potential_spatialDivergence (ρ N : ℝ) (n k : SpatialVector d)
    {ψ : SpaceTime d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (p : SpaceTime d) :
    spatialDivergence (potential ρ N n k ψ) p = 0 := by
  rw [spatialDivergence_eq_slice
    (((potential_contDiff ρ N n k hψ).differentiable (by simp)) p)]
  have heq : (fun y ↦ potential ρ N n k ψ (p.1, y)) =
      LocalizedPotential.potential ρ N n k (fun y ↦ ψ (p.1, y)) := by
    funext y
    exact potential_eq_slice ρ N n k hψ (p.1, y)
  rw [heq]
  exact LocalizedPotential.potential_divergence ρ N n k
    (hψ.comp (contDiff_const.prodMk contDiff_id)) p.2

/-- Any constant spacetime directional derivative commutes with forming
the potential. Hessian symmetry is supplied by the actual smooth source. -/
theorem directionalDerivative_potential (ρ N : ℝ) (n k : SpatialVector d)
    {ψ : SpaceTime d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v p : SpaceTime d) :
    directionalDerivative v (potential ρ N n k ψ) p =
      potential ρ N n k (directionalDerivative v ψ) p := by
  have hk := ((directionalDerivative_contDiff hψ ((0 : ℝ), k)).differentiable (by simp)) p
  have hn := ((directionalDerivative_contDiff hψ ((0 : ℝ), n)).differentiable (by simp)) p
  have hderiv := (((hk.hasFDerivAt.smul_const n).sub
    (hn.hasFDerivAt.smul_const k)).const_smul (1 / 2 : ℝ)).const_smul
      (-(2 * ρ) / N ^ 2)
  change HasFDerivAt (fun q ↦ (-(2 * ρ) / N ^ 2) • ((1 / 2 : ℝ) •
    (directionalDerivative ((0 : ℝ), k) ψ q • n -
      directionalDerivative ((0 : ℝ), n) ψ q • k))) _ p at hderiv
  change (fderiv ℝ (fun q ↦ (-(2 * ρ) / N ^ 2) • ((1 / 2 : ℝ) •
    (directionalDerivative ((0 : ℝ), k) ψ q • n -
      directionalDerivative ((0 : ℝ), n) ψ q • k))) p) v = _
  rw [hderiv.fderiv]
  change (-(2 * ρ) / N ^ 2) • ((1 / 2 : ℝ) •
    (directionalDerivative v (directionalDerivative ((0 : ℝ), k) ψ) p • n -
      directionalDerivative v (directionalDerivative ((0 : ℝ), n) ψ) p • k)) = _
  rw [directionalDerivative_commute hψ v ((0 : ℝ), k) p,
    directionalDerivative_commute hψ v ((0 : ℝ), n) p]
  rfl

/-- Every constant spacetime directional derivative of the potential is
spatially divergence-free, including the material derivative. -/
theorem directional_potential_spatialDivergence (ρ N : ℝ) (n k : SpatialVector d)
    {ψ : SpaceTime d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v p : SpaceTime d) :
    spatialDivergence (directionalDerivative v (potential ρ N n k ψ)) p = 0 := by
  have heq : directionalDerivative v (potential ρ N n k ψ) =
      potential ρ N n k (directionalDerivative v ψ) := by
    funext q
    exact directionalDerivative_potential ρ N n k hψ v q
  rw [heq]
  exact potential_spatialDivergence ρ N n k (directionalDerivative_contDiff hψ v) p

/-- The perturbation velocity `z = (k · ∇)Q`. -/
def velocity (k : SpatialVector d) (Q : SpaceTime d → SpatialVector d) :
    SpaceTime d → SpatialVector d :=
  directionalDerivative ((0 : ℝ), k) Q

/-- The material derivative along the constant spacetime direction `(1,w)`. -/
def materialDerivative (w : SpatialVector d) (Q : SpaceTime d → SpatialVector d) :
    SpaceTime d → SpatialVector d :=
  directionalDerivative ((1 : ℝ), w) Q

/-- The material derivative equals the ordinary time derivative plus the
spatial directional derivative for a differentiable field. -/
theorem materialDerivative_eq_partial {Q : SpaceTime d → SpatialVector d}
    {p : SpaceTime d} (hQ : DifferentiableAt ℝ Q p) (w : SpatialVector d) :
    materialDerivative w Q p = deriv (fun t : ℝ ↦ Q (t, p.2)) p.1 +
      directionalDerivative w (fun x ↦ Q (p.1, x)) p.2 := by
  rw [directionalDerivative_spatial_slice hQ w,
    ← directionalDerivative_time_slice hQ]
  change (fderiv ℝ Q p) ((1 : ℝ), w) =
    (fderiv ℝ Q p) ((1 : ℝ), (0 : SpatialVector d)) +
      (fderiv ℝ Q p) ((0 : ℝ), w)
  rw [← map_add]
  congr 1
  simp

/-- Twice the symmetric part of an outer product. -/
def symmetricTensor (a b : SpatialVector d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (a : Fin d → ℝ) (b : Fin d → ℝ) +
    (Matrix.vecMulVec (a : Fin d → ℝ) (b : Fin d → ℝ)).transpose

/-- The spatial divergence of an actual matrix field, differentiated
entry by entry in the standard-basis convention. -/
def matrixDivergence (A : SpaceTime d → Matrix (Fin d) (Fin d) ℝ)
    (p : SpaceTime d) : SpatialVector d :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin d,
    directionalDerivative ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))
      (fun q ↦ A q i j) p)

/-- A symmetric tensor with one constant factor is smooth whenever the
other vector factor is smooth. -/
theorem symmetricTensor_contDiff (a : SpatialVector d)
    {Q : SpaceTime d → SpatialVector d} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (fun p ↦ symmetricTensor a (Q p)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have hi : ContDiff ℝ ∞ (fun p ↦ Q p i) :=
    (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).contDiff.comp hQ
  have hj : ContDiff ℝ ∞ (fun p ↦ Q p j) :=
    (EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ).contDiff.comp hQ
  change ContDiff ℝ ∞ (fun p ↦ a i * Q p j + a j * Q p i)
  exact (hj.const_smul (a i)).add (hi.const_smul (a j))

/-- The actual product-rule identity
`div(a⊗Q + Q⊗a) = (a·∇)Q + (div Q)a` for a constant vector `a`. -/
theorem matrixDivergence_symmetricTensor (a : SpatialVector d)
    {Q : SpaceTime d → SpatialVector d} (hQ : ContDiff ℝ ∞ Q) (p : SpaceTime d) :
    matrixDivergence (fun q ↦ symmetricTensor a (Q q)) p =
      directionalDerivative ((0 : ℝ), a) Q p + spatialDivergence Q p • a := by
  ext i
  have hd := ((hQ.differentiable (by simp)) p).hasFDerivAt
  have hentry (j : Fin d) : HasFDerivAt (fun q ↦ symmetricTensor a (Q q) i j)
      (a i • ((EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ).comp (fderiv ℝ Q p)) +
        a j • ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).comp (fderiv ℝ Q p))) p := by
    have hi : HasFDerivAt (fun q ↦ Q q i)
        ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).comp (fderiv ℝ Q p)) p :=
      (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).hasFDerivAt.comp p hd
    have hj : HasFDerivAt (fun q ↦ Q q j)
        ((EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ).comp (fderiv ℝ Q p)) p :=
      (EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ).hasFDerivAt.comp p hd
    change HasFDerivAt (fun q ↦ a i * Q q j + a j * Q q i) _ p
    exact (hj.const_smul (a i)).add (hi.const_smul (a j))
  have hsum : (∑ j : Fin d, a j *
      (directionalDerivative ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) Q p) i) =
        (directionalDerivative ((0 : ℝ), a) Q p) i := by
    let L : SpatialVector d →L[ℝ] ℝ :=
      ((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).comp
        (fderiv ℝ Q p)).comp (ContinuousLinearMap.inr ℝ ℝ (SpatialVector d))
    have ha : a = ∑ j : Fin d, a j • EuclideanSpace.single j (1 : ℝ) := by
      simpa only [PiLp.basisFun_repr, PiLp.basisFun_apply] using
        ((PiLp.basisFun 2 ℝ (Fin d)).sum_repr a).symm
    change (∑ j : Fin d, a j * L (EuclideanSpace.single j (1 : ℝ))) = L a
    simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg (fun v ↦ L v) ha).symm
  change (∑ j : Fin d, directionalDerivative
    ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) (fun q ↦ symmetricTensor a (Q q) i j) p) =
      (directionalDerivative ((0 : ℝ), a) Q p) i + spatialDivergence Q p * a i
  calc
    _ = ∑ j : Fin d,
        (a i * (directionalDerivative ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) Q p) j +
          a j * (directionalDerivative ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) Q p) i) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold directionalDerivative
      rw [(hentry j).fderiv]
      rfl
    _ = a i * spatialDivergence Q p +
        (directionalDerivative ((0 : ℝ), a) Q p) i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      rfl
    _ = _ := by ring

/-- Matrix divergence respects subtraction of smooth matrix fields. -/
theorem matrixDivergence_sub
    {A B : SpaceTime d → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (p : SpaceTime d) :
    matrixDivergence (fun q ↦ A q - B q) p = matrixDivergence A p - matrixDivergence B p := by
  ext i
  change (∑ j : Fin d, directionalDerivative
    ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) (fun q ↦ A q i j - B q i j) p) =
      (∑ j : Fin d, directionalDerivative
        ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) (fun q ↦ A q i j) p) -
      (∑ j : Fin d, directionalDerivative
        ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) (fun q ↦ B q i j) p)
  calc
    _ = ∑ j : Fin d,
        (directionalDerivative ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))
          (fun q ↦ A q i j) p -
        directionalDerivative ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))
          (fun q ↦ B q i j) p) := by
      apply Finset.sum_congr rfl
      intro j _
      have hAij : ContDiff ℝ ∞ (fun q ↦ A q i j) :=
        contDiff_pi.mp (contDiff_pi.mp hA i) j
      have hBij : ContDiff ℝ ∞ (fun q ↦ B q i j) :=
        contDiff_pi.mp (contDiff_pi.mp hB i) j
      unfold directionalDerivative
      rw [fderiv_fun_sub
        ((hAij.differentiable (by simp)) p)
        ((hBij.differentiable (by simp)) p)]
      rfl
    _ = _ := by rw [Finset.sum_sub_distrib]

/-- The exact symmetric stress `2 [w⊗z - k⊗D_wQ]_sym` from the paper. -/
def stress (w k : SpatialVector d) (Q : SpaceTime d → SpatialVector d)
    (p : SpaceTime d) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) • MatrixPerturbation.symmPart
    (Matrix.vecMulVec (w : Fin d → ℝ) (velocity k Q p : Fin d → ℝ) -
      Matrix.vecMulVec (k : Fin d → ℝ) (materialDerivative w Q p : Fin d → ℝ))

/-- The stress has the exact expansion used for its product-rule calculation. -/
theorem stress_eq (w k : SpatialVector d) (Q : SpaceTime d → SpatialVector d)
    (p : SpaceTime d) :
    stress w k Q p = symmetricTensor w (velocity k Q p) -
      symmetricTensor k (materialDerivative w Q p) := by
  ext i j
  change (2 : ℝ) * ((1 / 2 : ℝ) *
    ((w i * velocity k Q p j - k i * materialDerivative w Q p j) +
      (w j * velocity k Q p i - k j * materialDerivative w Q p i))) =
        (w i * velocity k Q p j + w j * velocity k Q p i) -
          (k i * materialDerivative w Q p j + k j * materialDerivative w Q p i)
  ring

/-- The constructed stress is symmetric. -/
theorem stress_symmetric (w k : SpatialVector d) (Q : SpaceTime d → SpatialVector d)
    (p : SpaceTime d) : (stress w k Q p).transpose = stress w k Q p := by
  simp only [stress_eq]
  ext i j
  change (w j * velocity k Q p i + w i * velocity k Q p j) -
      (k j * materialDerivative w Q p i + k i * materialDerivative w Q p j) =
    (w i * velocity k Q p j + w j * velocity k Q p i) -
      (k i * materialDerivative w Q p j + k j * materialDerivative w Q p i)
  ring

/-- The actual time-dependent stress satisfies `div Z = -∂ₜz` for the
smooth scalar potential. The drift is arbitrary; no PDE identity is assumed. -/
theorem potential_stress_cancellation (ρ N : ℝ) (n k w : SpatialVector d)
    {ψ : SpaceTime d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (p : SpaceTime d) :
    matrixDivergence (stress w k (potential ρ N n k ψ)) p =
      -deriv (fun t : ℝ ↦ velocity k (potential ρ N n k ψ) (t, p.2)) p.1 := by
  let Q := potential ρ N n k ψ
  have hQ : ContDiff ℝ ∞ Q := potential_contDiff ρ N n k hψ
  have hz : ContDiff ℝ ∞ (velocity k Q) :=
    directionalDerivative_contDiff hQ ((0 : ℝ), k)
  have hM : ContDiff ℝ ∞ (materialDerivative w Q) :=
    directionalDerivative_contDiff hQ ((1 : ℝ), w)
  have hzdiv : spatialDivergence (velocity k Q) p = 0 :=
    directional_potential_spatialDivergence ρ N n k hψ ((0 : ℝ), k) p
  have hMdiv : spatialDivergence (materialDerivative w Q) p = 0 :=
    directional_potential_spatialDivergence ρ N n k hψ ((1 : ℝ), w) p
  have hZ : stress w k Q = fun q ↦ symmetricTensor w (velocity k Q q) -
      symmetricTensor k (materialDerivative w Q q) := by
    funext q
    exact stress_eq w k Q q
  change matrixDivergence (stress w k Q) p =
    -deriv (fun t : ℝ ↦ velocity k Q (t, p.2)) p.1
  rw [hZ, matrixDivergence_sub (symmetricTensor_contDiff w hz)
    (symmetricTensor_contDiff k hM) p,
    matrixDivergence_symmetricTensor w hz p,
    matrixDivergence_symmetricTensor k hM p, hzdiv, hMdiv, zero_smul, add_zero,
    zero_smul, add_zero]
  have hcomm : directionalDerivative ((0 : ℝ), k) (materialDerivative w Q) p =
      materialDerivative w (velocity k Q) p :=
    directionalDerivative_commute hQ ((0 : ℝ), k) ((1 : ℝ), w) p
  rw [hcomm, materialDerivative_eq_partial ((hz.differentiable (by simp)) p) w,
    directionalDerivative_spatial_slice ((hz.differentiable (by simp)) p) w]
  abel

end AdmissibleEuler.LocalizedStress

module

public import AdmissibleEuler.TorusEnergy
public import AdmissibleEuler.PerpendicularDirection
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The antisymmetric differential potential in Lemma 4

All derivatives in this file are actual real Fréchet derivatives on Euclidean
space. The potential is expressed as
`[n ⊗ k]_asym ∇ψ = ((D_k ψ) n - (D_n ψ) k) / 2`.
Its divergence vanishes by symmetry of the genuine Hessian of a smooth
scalar function. A further constant directional derivative is divergence-free
by the same identity applied to the differentiated scalar potential.

These local differential identities do not require unit length, orthogonality,
or a restriction on dimension. Those assumptions are needed elsewhere for the
choice and normalization of the paper's wave directions. In particular no
restriction on the drift is introduced here. Compact support, localization
on the torus, the stress cancellation, and frequency estimates are separate
obligations.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.LocalizedPotential

open scoped BigOperators ContDiff

section DirectionalDerivative

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiation in a constant direction, using the actual Fréchet
derivative. Smoothness is imposed in the theorems below. -/
def directionalDerivative (v : E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x v

/-- Constant directional derivatives of smooth functions are smooth. -/
theorem directionalDerivative_contDiff {f : E → F}
    (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (directionalDerivative v f) := by
  exact (ContinuousLinearMap.apply ℝ F v).contDiff.comp
    (contDiff_infty_iff_fderiv.mp hf).2

/-- The derivative of a directional derivative is obtained by evaluating
the actual second derivative in the constant direction. -/
theorem directionalDerivative_hasFDerivAt {f : E → F}
    (hf : ContDiff ℝ ∞ f) (v x : E) :
    HasFDerivAt (directionalDerivative v f)
      ((ContinuousLinearMap.apply ℝ F v).comp
        (fderiv ℝ (fderiv ℝ f) x)) x := by
  exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x
    (((contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp)) x).hasFDerivAt

/-- Two constant directional derivatives commute for smooth functions.
The proof uses mathlib's real second-derivative symmetry theorem. -/
theorem directionalDerivative_commute {f : E → F}
    (hf : ContDiff ℝ ∞ f) (v w x : E) :
    directionalDerivative v (directionalDerivative w f) x =
      directionalDerivative w (directionalDerivative v f) x := by
  change (fderiv ℝ (directionalDerivative w f) x) v =
    (fderiv ℝ (directionalDerivative v f) x) w
  rw [(directionalDerivative_hasFDerivAt hf w x).fderiv,
    (directionalDerivative_hasFDerivAt hf v x).fderiv]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

end DirectionalDerivative

variable {d : ℕ}

/-- Euclidean divergence in the same standard-basis convention as the
descended torus divergence. -/
def divergence (v : SpatialVector d → SpatialVector d) (x : SpatialVector d) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))) i

/-- Divergence of a scalar function times a constant vector. -/
theorem divergence_smul_const {f : SpatialVector d → ℝ}
    {x : SpatialVector d} (hf : DifferentiableAt ℝ f x) (v : SpatialVector d) :
    divergence (fun y ↦ f y • v) x = fderiv ℝ f x v := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    simpa only [PiLp.basisFun_repr, PiLp.basisFun_apply] using
      ((PiLp.basisFun 2 ℝ (Fin d)).sum_repr v).symm
  unfold divergence
  rw [fderiv_smul_const hf v]
  change (∑ i : Fin d, (fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) * v i) =
    fderiv ℝ f x v
  calc
    _ = ∑ i : Fin d, v i * fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    _ = fderiv ℝ f x (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = fderiv ℝ f x v := congrArg (fderiv ℝ f x) hv.symm

/-- Divergence respects multiplication by a constant scalar. -/
theorem divergence_const_smul {v : SpatialVector d → SpatialVector d}
    {x : SpatialVector d} (hv : DifferentiableAt ℝ v x) (c : ℝ) :
    divergence (fun y ↦ c • v y) x = c * divergence v x := by
  unfold divergence
  rw [fderiv_fun_const_smul hv c]
  change (∑ i : Fin d,
    c * (fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))) i) =
      c * ∑ i : Fin d, (fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))) i
  rw [Finset.mul_sum]

/-- Divergence respects subtraction of differentiable vector fields. -/
theorem divergence_sub {v w : SpatialVector d → SpatialVector d}
    {x : SpatialVector d} (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    divergence (fun y ↦ v y - w y) x = divergence v x - divergence w x := by
  unfold divergence
  rw [fderiv_fun_sub hv hw]
  change (∑ i : Fin d,
    ((fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))) i -
      (fderiv ℝ w x (EuclideanSpace.single i (1 : ℝ))) i)) = _
  rw [Finset.sum_sub_distrib]

/-- The rank-two antisymmetric matrix applied to the scalar gradient,
written using its exact constant-direction formula. -/
def antisymmetricPotential (n k : SpatialVector d) (ψ : SpatialVector d → ℝ)
    (x : SpatialVector d) : SpatialVector d :=
  (1 / 2 : ℝ) •
    (directionalDerivative k ψ x • n - directionalDerivative n ψ x • k)

/-- The coordinate potential is exactly `[n ⊗ k]_asym ∇ψ` with the
normalization of the paper, not a surrogate differential expression. -/
theorem antisymmetricPotential_eq_matrix_gradient (n k : SpatialVector d)
    (ψ : SpatialVector d → ℝ) (x : SpatialVector d) :
    (antisymmetricPotential n k ψ x : Fin d → ℝ) =
      (PerpendicularDirection.antisymmOuter (n : Fin d → ℝ) (k : Fin d → ℝ)).mulVec
        (gradient (F := SpatialVector d) ψ x : Fin d → ℝ) := by
  have hdir (v : SpatialVector d) :
      dotProduct (v : Fin d → ℝ) (gradient (F := SpatialVector d) ψ x : Fin d → ℝ) =
        directionalDerivative v ψ x := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      directionalDerivative] using (inner_gradient_left (f := ψ) (x := x) (y := v))
  rw [PerpendicularDirection.antisymmOuter_mulVec, hdir k, hdir n]
  rfl

/-- The antisymmetric potential of a smooth scalar function is smooth. -/
theorem antisymmetricPotential_contDiff (n k : SpatialVector d)
    {ψ : SpatialVector d → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (antisymmetricPotential n k ψ) := by
  exact (((directionalDerivative_contDiff hψ k).smul_const n).sub
    ((directionalDerivative_contDiff hψ n).smul_const k)).const_smul (1 / 2 : ℝ)

/-- The antisymmetric gradient potential is divergence-free, by symmetry
of the genuine Hessian. -/
theorem antisymmetricPotential_divergence (n k : SpatialVector d)
    {ψ : SpatialVector d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : SpatialVector d) :
    divergence (antisymmetricPotential n k ψ) x = 0 := by
  have hk := ((directionalDerivative_contDiff hψ k).differentiable (by simp)) x
  have hn := ((directionalDerivative_contDiff hψ n).differentiable (by simp)) x
  have hsub : DifferentiableAt ℝ
      (fun y ↦ directionalDerivative k ψ y • n - directionalDerivative n ψ y • k) x :=
    (hk.smul_const n).sub (hn.smul_const k)
  unfold antisymmetricPotential
  rw [divergence_const_smul hsub,
    divergence_sub (hk.smul_const n) (hn.smul_const k),
    divergence_smul_const hk n, divergence_smul_const hn k]
  change (1 / 2 : ℝ) *
    (directionalDerivative n (directionalDerivative k ψ) x -
      directionalDerivative k (directionalDerivative n ψ) x) = 0
  rw [directionalDerivative_commute hψ n k x, sub_self, mul_zero]

/-- Differentiating the antisymmetric potential in a constant direction
equals forming the same potential from the differentiated scalar function.
The Hessian interchange is proved from smoothness. -/
theorem directionalDerivative_antisymmetricPotential (n k v : SpatialVector d)
    {ψ : SpatialVector d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : SpatialVector d) :
    directionalDerivative v (antisymmetricPotential n k ψ) x =
      antisymmetricPotential n k (directionalDerivative v ψ) x := by
  have hk := ((directionalDerivative_contDiff hψ k).differentiable (by simp)) x
  have hn := ((directionalDerivative_contDiff hψ n).differentiable (by simp)) x
  have hderiv := ((hk.hasFDerivAt.smul_const n).sub
    (hn.hasFDerivAt.smul_const k)).const_smul (1 / 2 : ℝ)
  change HasFDerivAt (fun y ↦ (1 / 2 : ℝ) •
    (directionalDerivative k ψ y • n - directionalDerivative n ψ y • k)) _ x at hderiv
  change (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) •
    (directionalDerivative k ψ y • n - directionalDerivative n ψ y • k)) x) v = _
  rw [hderiv.fderiv]
  change (1 / 2 : ℝ) •
    (directionalDerivative v (directionalDerivative k ψ) x • n -
      directionalDerivative v (directionalDerivative n ψ) x • k) = _
  rw [directionalDerivative_commute hψ v k x,
    directionalDerivative_commute hψ v n x]
  rfl

/-- The constant-direction derivative used to construct `z` is also
divergence-free. No third-derivative commutation is postulated. -/
theorem directional_antisymmetricPotential_divergence (n k v : SpatialVector d)
    {ψ : SpatialVector d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : SpatialVector d) :
    divergence (directionalDerivative v (antisymmetricPotential n k ψ)) x = 0 := by
  have heq : directionalDerivative v (antisymmetricPotential n k ψ) =
      antisymmetricPotential n k (directionalDerivative v ψ) := by
    funext y
    exact directionalDerivative_antisymmetricPotential n k v hψ y
  rw [heq]
  exact antisymmetricPotential_divergence n k
    (directionalDerivative_contDiff hψ v) x

/-- The paper's scalar normalization of the local potential, before
specializing the smooth scalar source to the cutoff times the plane wave. -/
def potential (ρ N : ℝ) (n k : SpatialVector d) (ψ : SpatialVector d → ℝ)
    (x : SpatialVector d) : SpatialVector d :=
  (-(2 * ρ) / N ^ 2) • antisymmetricPotential n k ψ x

/-- The normalized local potential is smooth. -/
theorem potential_contDiff (ρ N : ℝ) (n k : SpatialVector d)
    {ψ : SpatialVector d → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (potential ρ N n k ψ) :=
  (antisymmetricPotential_contDiff n k hψ).const_smul _

/-- The normalized local potential has zero spatial divergence. -/
theorem potential_divergence (ρ N : ℝ) (n k : SpatialVector d)
    {ψ : SpatialVector d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : SpatialVector d) :
    divergence (potential ρ N n k ψ) x = 0 := by
  unfold potential
  rw [divergence_const_smul
    (((antisymmetricPotential_contDiff n k hψ).differentiable (by simp)) x),
    antisymmetricPotential_divergence n k hψ x, mul_zero]

/-- The paper's `z = (k · ∇)Q` has zero spatial divergence. -/
theorem velocity_divergence (ρ N : ℝ) (n k : SpatialVector d)
    {ψ : SpatialVector d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : SpatialVector d) :
    divergence (directionalDerivative k (potential ρ N n k ψ)) x = 0 := by
  have hD := directionalDerivative_contDiff (antisymmetricPotential_contDiff n k hψ) k
  have heq : directionalDerivative k (potential ρ N n k ψ) =
      fun y ↦ (-(2 * ρ) / N ^ 2) •
        directionalDerivative k (antisymmetricPotential n k ψ) y := by
    funext y
    unfold directionalDerivative potential
    rw [fderiv_fun_const_smul
      (((antisymmetricPotential_contDiff n k hψ).differentiable (by simp)) y)]
    rfl
  rw [heq, divergence_const_smul
    ((hD.differentiable (by simp)) x),
    directional_antisymmetricPotential_divergence n k k hψ x, mul_zero]

end AdmissibleEuler.LocalizedPotential

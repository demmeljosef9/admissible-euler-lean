module

public import AdmissibleEuler.SpatialIntegrals
public import AdmissibleEuler.WeakPath
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak lower semicontinuity of localized directional energy

The positive defect in source Lemma 1 requires localized quadratic lower
bounds under weak L² convergence. For a nonnegative continuous torus weight
b and an actual Euclidean direction a, the integral of b times (a·u)² is
the squared norm of the genuine bounded linear L² operator
u ↦ sqrt(b) (a·u). Its representative and integral identities are proved
before weak lower semicontinuity is invoked.

This establishes the spatial lower semicontinuity input. Integrating in
time, comparing with the common moment limit, and obtaining a single
almost-everywhere positive matrix defect remain separate obligations.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.WeakQuadratic

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The supporting inner-product functional proves squared-norm lower
semicontinuity on any parameter space. -/
theorem norm_sq_lowerSemicontinuous_of_pairings
    {X : Type*} [TopologicalSpace X] (u : X → H)
    (hpair : ∀ y : H, Continuous (fun x => ⟪y, u x⟫_ℝ)) :
    LowerSemicontinuous (fun x => ‖u x‖ ^ 2) := by
  intro x b hb
  have hgap : (b + ‖u x‖ ^ 2) / 2 < ⟪u x, u x⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    linarith
  have hnear : ∀ᶠ z in 𝓝 x, (b + ‖u x‖ ^ 2) / 2 < ⟪u x, u z⟫_ℝ :=
    (hpair (u x)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgap)
  filter_upwards [hnear] with z hz
  have hs := sq_nonneg ‖u x - u z‖
  rw [norm_sub_sq_real] at hs
  nlinarith

/-- Squared norm is lower semicontinuous in the actual weak topology. -/
theorem norm_sq_lowerSemicontinuous_weak :
    LowerSemicontinuous (fun u : WeakSpace ℝ H =>
      ‖(toWeakSpace ℝ H).symm u‖ ^ 2) := by
  apply norm_sq_lowerSemicontinuous_of_pairings
  intro y
  exact WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ y)

/-- A genuine continuous linear map is weakly continuous, so its squared
target norm supplies a lower semicontinuous quadratic form. -/
theorem norm_sq_map_lowerSemicontinuous_weak
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (A : H →L[ℝ] G) :
    LowerSemicontinuous (fun u : WeakSpace ℝ H =>
      ‖A ((toWeakSpace ℝ H).symm u)‖ ^ 2) := by
  exact norm_sq_lowerSemicontinuous_weak.comp (WeakSpace.map A).continuous

section ScalarAction

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [CompleteSpace H]

/-- The actual L² map associated with an essentially bounded field of
scalar-valued functionals. -/
def scalarAction (A : X → H →L[ℝ] ℝ) (hA : MemLp A ⊤ μ) :
    Lp H 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ((ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)).holderL μ ⊤ 2 2) (hA.toLp A)

theorem scalarAction_coeFn_ae (A : X → H →L[ℝ] ℝ) (hA : MemLp A ⊤ μ)
    (u : Lp H 2 μ) :
    (scalarAction A hA u : X → ℝ) =ᵐ[μ] fun x => A x (u x) := by
  let B := ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)
  change (B.holder 2 (hA.toLp A) u : X → ℝ) =ᵐ[μ] fun x => A x (u x)
  filter_upwards [B.coeFn_holder (r := 2) (hA.toLp A) u, hA.coeFn_toLp]
    with x hx hAx
  simpa only [B, ContinuousLinearMap.id_apply, hAx] using hx

theorem scalarAction_square_integrable (A : X → H →L[ℝ] ℝ) (hA : MemLp A ⊤ μ)
    (u : Lp H 2 μ) : Integrable (fun x => (A x (u x)) ^ 2) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (scalarAction A hA u) (scalarAction A hA u)).congr
  filter_upwards [scalarAction_coeFn_ae A hA u] with x hx
  simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem scalarAction_norm_sq (A : X → H →L[ℝ] ℝ) (hA : MemLp A ⊤ μ)
    (u : Lp H 2 μ) :
    ‖scalarAction A hA u‖ ^ 2 = ∫ x, (A x (u x)) ^ 2 ∂μ := by
  calc
    ‖scalarAction A hA u‖ ^ 2 =
        ∫ x, ‖scalarAction A hA u x‖ ^ 2 ∂μ := by
      simpa only [real_inner_self_eq_norm_sq] using
        (L2.inner_def (𝕜 := ℝ) (scalarAction A hA u) (scalarAction A hA u))
    _ = ∫ x, (A x (u x)) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [scalarAction_coeFn_ae A hA u] with x hx
      simp only [hx, Real.norm_eq_abs, sq_abs]

end ScalarAction

section Torus

variable {d : ℕ}

/-- The pointwise functional whose square is the localized directional energy. -/
def weightedDirectionOperator (b : Torus d → ℝ) (a : SpatialVector d)
    (x : Torus d) : SpatialVector d →L[ℝ] ℝ :=
  Real.sqrt (b x) • innerSL ℝ a

private theorem weightedDirectionOperator_continuous (b : Torus d → ℝ)
    (hb : Continuous b) (a : SpatialVector d) :
    Continuous (weightedDirectionOperator b a) :=
  (Real.continuous_sqrt.comp hb).smul continuous_const

/-- Compactness makes the actual continuous functional field essentially bounded. -/
theorem weightedDirectionOperator_memLp (b : Torus d → ℝ)
    (hb : Continuous b) (a : SpatialVector d) :
    MemLp (weightedDirectionOperator b a) ⊤ (torusVolume d) :=
  ContinuousMap.memLp (μ := torusVolume d) (p := ⊤) ℝ
    (⟨weightedDirectionOperator b a, weightedDirectionOperator_continuous b hb a⟩ :
      C(Torus d, SpatialVector d →L[ℝ] ℝ))

/-- The actual localized scalar L² field sqrt(b) (a·u). -/
def weightedDirectionalL2 (b : Torus d → ℝ) (hb : Continuous b) (a : SpatialVector d) :
    VelocityL2 d →L[ℝ] Lp ℝ 2 (torusVolume d) :=
  scalarAction (weightedDirectionOperator b a) (weightedDirectionOperator_memLp b hb a)

private theorem weightedDirectionOperator_square (b : Torus d → ℝ)
    (hNonneg : ∀ x, 0 ≤ b x) (a : SpatialVector d) (x : Torus d) (z : SpatialVector d) :
    (weightedDirectionOperator b a x z) ^ 2 = b x * ⟪a, z⟫_ℝ ^ 2 := by
  change (Real.sqrt (b x) * ⟪a, z⟫_ℝ) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (hNonneg x)]

/-- The localized directional quadratic integrand is genuinely integrable.
Compactness supplies the operator bound. -/
theorem weighted_directional_integrable (b : Torus d → ℝ) (hb : Continuous b)
    (hNonneg : ∀ x, 0 ≤ b x) (a : SpatialVector d) (u : VelocityL2 d) :
    Integrable (fun x => b x * ⟪a, u x⟫_ℝ ^ 2) (torusVolume d) := by
  have h := scalarAction_square_integrable (weightedDirectionOperator b a)
    (weightedDirectionOperator_memLp b hb a) u
  simpa only [weightedDirectionOperator_square b hNonneg a] using h

/-- The localized integral is exactly the squared norm of one constructed
bounded L² operator, including the case of weights vanishing on a set. -/
theorem weightedDirectionalL2_norm_sq (b : Torus d → ℝ) (hb : Continuous b)
    (hNonneg : ∀ x, 0 ≤ b x) (a : SpatialVector d) (u : VelocityL2 d) :
    ‖weightedDirectionalL2 b hb a u‖ ^ 2 =
      ∫ x : Torus d, b x * ⟪a, u x⟫_ℝ ^ 2 ∂torusVolume d := by
  have h := scalarAction_norm_sq (weightedDirectionOperator b a)
    (weightedDirectionOperator_memLp b hb a) u
  simpa only [weightedDirectionalL2, weightedDirectionOperator_square b hNonneg a] using h

/-- The actual localized directional energy is lower semicontinuous for
weak convergence in the actual velocity L² space. -/
theorem weighted_directional_integral_lowerSemicontinuous
    (b : Torus d → ℝ) (hb : Continuous b) (hNonneg : ∀ x, 0 ≤ b x)
    (a : SpatialVector d) :
    LowerSemicontinuous (fun u : WeakSpace ℝ (VelocityL2 d) =>
      ∫ x : Torus d, b x *
        ⟪a, ((toWeakSpace ℝ (VelocityL2 d)).symm u) x⟫_ℝ ^ 2 ∂torusVolume d) := by
  simp_rw [← weightedDirectionalL2_norm_sq b hb hNonneg a]
  exact norm_sq_map_lowerSemicontinuous_weak (weightedDirectionalL2 b hb a)

end Torus

end AdmissibleEuler.WeakQuadratic

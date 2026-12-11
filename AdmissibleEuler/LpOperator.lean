module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Continuous linear and quadratic test integrals on genuine L² spaces

An essentially bounded, strongly measurable field of bounded operators acts
on an actual Bochner L² space by pointwise application. This constructs the
operator used in the local-time limit of the Euler quadratic term. The
representative and integral identities are proved before continuity is used.

The general hypotheses are discharged for the paper's smooth tests on a
finite time interval in the source-specific stability module. No weak
continuity of the quadratic functional is asserted.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.LpOperator

open MeasureTheory Filter
open scoped ENNReal Topology

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The actual L² multiplication operator associated with an L∞ field of
bounded operators. -/
def action (A : X → H →L[ℝ] H) (hA : MemLp A ⊤ μ) :
    Lp H 2 μ →L[ℝ] Lp H 2 μ :=
  ((ContinuousLinearMap.id ℝ (H →L[ℝ] H)).holderL μ ⊤ 2 2) (hA.toLp A)

/-- The bundled action agrees a.e. with pointwise operator application. -/
theorem action_coeFn_ae (A : X → H →L[ℝ] H) (hA : MemLp A ⊤ μ)
    (u : Lp H 2 μ) :
    (action A hA u : X → H) =ᵐ[μ] fun x => A x (u x) := by
  let B := ContinuousLinearMap.id ℝ (H →L[ℝ] H)
  change (B.holder 2 (hA.toLp A) u : X → H) =ᵐ[μ] fun x => A x (u x)
  filter_upwards [B.coeFn_holder (r := 2) (hA.toLp A) u, hA.coeFn_toLp]
    with x hx hAx
  simpa only [B, ContinuousLinearMap.id_apply, hAx] using hx

/-- The genuine quadratic integrand is integrable under the L∞ operator
bound and actual L² membership. -/
theorem quadratic_integrable (A : X → H →L[ℝ] H) (hA : MemLp A ⊤ μ)
    (u : Lp H 2 μ) :
    Integrable (fun x => inner ℝ (u x) (A x (u x))) μ := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u (action A hA u)).congr
  filter_upwards [action_coeFn_ae A hA u] with x hx
  rw [hx]

/-- The raw quadratic integral equals the Hilbert pairing with the actual
multiplication operator. -/
theorem quadratic_integral_eq_inner (A : X → H →L[ℝ] H) (hA : MemLp A ⊤ μ)
    (u : Lp H 2 μ) :
    (∫ x, inner ℝ (u x) (A x (u x)) ∂μ) = inner ℝ u (action A hA u) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [action_coeFn_ae A hA u] with x hx
  rw [hx]

/-- Strong L² continuity of the actual quadratic integral for a fixed
bounded measurable operator test. -/
theorem quadratic_integral_continuous (A : X → H →L[ℝ] H) (hA : MemLp A ⊤ μ) :
    Continuous (fun u : Lp H 2 μ => ∫ x, inner ℝ (u x) (A x (u x)) ∂μ) := by
  simp_rw [quadratic_integral_eq_inner A hA]
  exact continuous_id.inner (action A hA).continuous

/-- Strong L² convergence passes to the genuine quadratic test integral.
The measure need not be finite because operator boundedness is explicit. -/
theorem quadratic_integral_tendsto {ι : Type*} {l : Filter ι}
    (A : X → H →L[ℝ] H) (hA : MemLp A ⊤ μ)
    {u : ι → Lp H 2 μ} {v : Lp H 2 μ} (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun q => ∫ x, inner ℝ (u q x) (A x (u q x)) ∂μ) l
      (𝓝 (∫ x, inner ℝ (v x) (A x (v x)) ∂μ)) :=
  ((quadratic_integral_continuous A hA).tendsto v).comp hu

/-- An L² test field pairs integrably with any L² velocity. -/
theorem linear_integrable (b : X → H) (hb : MemLp b 2 μ) (u : Lp H 2 μ) :
    Integrable (fun x => inner ℝ (u x) (b x)) μ := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u (hb.toLp b)).congr
  filter_upwards [hb.coeFn_toLp] with x hx
  rw [hx]

/-- The genuine linear test integral equals the actual L² Hilbert pairing.
-/
theorem linear_integral_eq_inner (b : X → H) (hb : MemLp b 2 μ) (u : Lp H 2 μ) :
    (∫ x, inner ℝ (u x) (b x) ∂μ) = inner ℝ u (hb.toLp b) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hb.coeFn_toLp] with x hx
  rw [hx]

/-- Strong L² continuity of the actual linear test integral. -/
theorem linear_integral_continuous (b : X → H) (hb : MemLp b 2 μ) :
    Continuous (fun u : Lp H 2 μ => ∫ x, inner ℝ (u x) (b x) ∂μ) := by
  simp_rw [linear_integral_eq_inner b hb]
  exact continuous_id.inner continuous_const

end AdmissibleEuler.LpOperator

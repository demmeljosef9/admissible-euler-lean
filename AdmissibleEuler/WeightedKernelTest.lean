module

public import AdmissibleEuler.WeightedTimeTest
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Returning finite kernel tests to the unweighted source equation

A bounded continuous space-time test can be integrated against the actual
finite conditional kernels. If it agrees with `exp t` times the source test
on nonnegative times, the exponential time density cancels exactly. Both
the integral identity and the unweighted time integrability are proved.
Spatial measures are arbitrary finite kernel slices and may be singular.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory MeasureTheory

private theorem timeWeight_integral_weighted_test {d : ℕ}
    (κ : Kernel ℝ (Torus d))
    (g : BoundedContinuousFunction (ℝ × Torus d) ℝ)
    (f : ℝ × Torus d → ℝ)
    (hg : ∀ t, 0 ≤ t → ∀ x, g (t, x) = Real.exp t * f (t, x))
    (t : ℝ) (ht : 0 ≤ t) :
    timeWeight t * (∫ x, g (t, x) ∂κ t) = ∫ x, f (t, x) ∂κ t := by
  simp_rw [hg t ht]
  rw [integral_const_mul, timeWeight, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

/-- The actual weighted composition-product integral equals the source
unweighted iterated integral whenever the bounded test has the required
nonnegative-time values. No condition on negative-time values is imposed. -/
theorem integral_weightedKernel_test {d : ℕ}
    (κ : Kernel ℝ (Torus d)) [IsFiniteKernel κ]
    (g : BoundedContinuousFunction (ℝ × Torus d) ℝ)
    (f : ℝ × Torus d → ℝ)
    (hg : ∀ t, 0 ≤ t → ∀ x, g (t, x) = Real.exp t * f (t, x)) :
    (∫ p, g p ∂(weightedTimeVolume ⊗ₘ κ)) =
      ∫ t in Ici (0 : ℝ), ∫ x, f (t, x) ∂κ t := by
  have hI : Integrable g (weightedTimeVolume ⊗ₘ κ) := g.integrable _
  rw [Measure.integral_compProd hI, integral_weightedTimeVolume]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact timeWeight_integral_weighted_test κ g f hg t ht

/-- The same finite-kernel argument proves integrability of the source
time integrand before any finite sums or subtractions are integrated. -/
theorem integrable_weightedKernel_test {d : ℕ}
    (κ : Kernel ℝ (Torus d)) [IsFiniteKernel κ]
    (g : BoundedContinuousFunction (ℝ × Torus d) ℝ)
    (f : ℝ × Torus d → ℝ)
    (hg : ∀ t, 0 ≤ t → ∀ x, g (t, x) = Real.exp t * f (t, x)) :
    IntegrableOn (fun t => ∫ x, f (t, x) ∂κ t) (Ici (0 : ℝ)) := by
  have hI : Integrable g (weightedTimeVolume ⊗ₘ κ) := g.integrable _
  have hN : Integrable (fun t => ∫ x, ‖g (t, x)‖ ∂κ t) weightedTimeVolume :=
    ((Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI).2
  have hM : StronglyMeasurable (fun t => ∫ x, g (t, x) ∂κ t) :=
    g.continuous.stronglyMeasurable.integral_kernel_prod_right'
  have hG : Integrable (fun t => ∫ x, g (t, x) ∂κ t) weightedTimeVolume := by
    apply hN.mono hM.aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    calc
      ‖∫ x, g (t, x) ∂κ t‖ ≤ ∫ x, ‖g (t, x)‖ ∂κ t :=
        norm_integral_le_integral_norm _
      _ ≤ ‖∫ x, ‖g (t, x)‖ ∂κ t‖ := by
        simpa only [Real.norm_eq_abs] using
          le_abs_self (∫ x, ‖g (t, x)‖ ∂κ t)
  apply ((integrable_weightedTimeVolume_iff _).mp hG).congr
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact timeWeight_integral_weighted_test κ g f hg t ht

end AdmissibleEuler

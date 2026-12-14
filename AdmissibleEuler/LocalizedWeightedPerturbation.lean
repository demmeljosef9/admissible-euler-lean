module

public import AdmissibleEuler.SmoothSubsolutionPerturbation
public import AdmissibleEuler.WaveNormBridge
public import AdmissibleEuler.WeightedPairing
public import AdmissibleEuler.GeometricIteration
import Mathlib.Tactic.Linarith

/-!
# The local oscillation in the actual weighted Hilbert space

The genuine product integrability delivered by Lemma 4 gives membership
of its same smooth L² path in the exponentially weighted space. The exact
norm and cross-pairing identities connect the local oscillation estimates
to the source iteration estimates. Addition agrees with the canonical
weighted class of the actual successor subsolution.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.LocalizedWeightedPerturbation

open MeasureTheory Filter Set Function SmoothLinearWeakEquation

variable {d : ℕ}

/-- Genuine space-time weighted energy integrability implies membership
of the same smooth spatial L² path in the source weighted Hilbert space. -/
theorem smoothTestL2_memLp
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (hi : Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) * ‖z p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d))) :
    MemLp (smoothTestL2 z hz) 2 weightedTimeVolume := by
  apply (memLp_weightedTimeVolume_iff _
    (smoothTestL2_continuous z hz).aestronglyMeasurable).mpr
  apply hi.integral_prod_left.integrableOn.congr
  filter_upwards with t
  rw [WaveNormBridge.smoothTestL2_norm_sq]
  exact integral_const_mul _ _

/-- The literal weighted class of the same oscillation; its membership
is obtained from the construction's product-integrability conclusion. -/
def weightedOscillation
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (hi : Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) * ‖z p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d))) : WeightedVelocityL2 d :=
  weightedPathL2 (smoothTestL2 z hz) (smoothTestL2_memLp z hz hi)

/-- The Lemma 4 weighted energy is exactly the squared norm used by the
later Hilbert-space iteration, with the same actual velocity. -/
theorem weightedOscillation_norm_sq
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (hi : Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) * ‖z p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d))) :
    ‖weightedOscillation z hz hi‖ ^ 2 = weightedNormSq (smoothTestL2 z hz) :=
  weightedPathL2_norm_sq _ _

private theorem smoothPath_zero_of_notMem
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (I : Set ℝ)
    (hs : tsupport (fun p : ℝ × Torus d => z p.1 p.2) ⊆ Prod.fst ⁻¹' I)
    (t : ℝ) (ht : t ∉ I) : smoothTestL2 z hz t = 0 := by
  have hzero : (timeVectorField z hz.continuous t) = 0 := by
    apply ContinuousMap.ext
    intro x
    by_contra hn
    exact ht (hs (subset_tsupport _ hn))
  change ContinuousMap.toLp 2 (torusVolume d) ℝ (timeVectorField z hz.continuous t) = 0
  rw [hzero, map_zero]

/-- The actual weighted Hilbert pairing is precisely the source local
cross integral. Only the displayed local representative of the background
is required; there is no global pointwise regularity assumption. -/
theorem weightedOscillation_inner
    (u : ℝ → VelocityL2 d) (hu : MemLp u 2 weightedTimeVolume)
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (hi : Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) * ‖z p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d)))
    (a c : ℝ) (ha : 0 < a)
    (hs : tsupport (fun p : ℝ × Torus d => z p.1 p.2) ⊆ Prod.fst ⁻¹' Ioo a c)
    (f : ℝ → Torus d → SpatialVector d)
    (hrep : ∀ t ∈ Icc a c, (u t : Torus d → SpatialVector d) =ᵐ[torusVolume d] f t) :
    inner ℝ (weightedPathL2 u hu) (weightedOscillation z hz hi) =
      ∫ t in Icc a c, ∫ x : Torus d,
        Real.exp (-t) * inner ℝ (f t x) (z t x) ∂torusVolume d := by
  rw [weightedOscillation, weightedPathL2_inner_eq_integral]
  let F : ℝ → ℝ := fun t => timeWeight t * inner ℝ (u t) (smoothTestL2 z hz t)
  have hout (t : ℝ) (ht : t ∉ Ioo a c) : F t = 0 := by
    simp only [F, smoothPath_zero_of_notMem z hz (Ioo a c) hs t ht,
      inner_zero_right, mul_zero]
  have hhalf : (∫ t in Ici (0 : ℝ), F t) = ∫ t : ℝ, F t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply hout
    intro hm
    exact ht (ha.le.trans hm.1.le)
  have hlocal : (∫ t in Icc a c, F t) = ∫ t : ℝ, F t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    exact hout t (fun hm => ht ⟨hm.1.le, hm.2.le⟩)
  change (∫ t in Ici (0 : ℝ), F t) = _
  rw [hhalf, ← hlocal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change timeWeight t * inner ℝ (u t)
    (continuousFieldL2 (z t) (timeVectorField z hz.continuous t).continuous) = _
  rw [inner_continuousFieldL2_eq_integral (u t) (z t)
    (timeVectorField z hz.continuous t).continuous, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hrep t ht] with x hx
  rw [hx]
  rfl

/-- The canonical weighted successor is the sum of the same background
class and actual smooth oscillation class. -/
theorem weightedVelocity_add
    {u₀ : SolenoidalL2 d} {E : ℝ} {v : ℝ → SolenoidalL2 d}
    {V : ℝ → MatrixSignedMeasure d} (hV : IsSubsolution u₀ E v V)
    (z : ℝ → Torus d → SpatialVector d) (hz : IsSmoothSpaceTime z)
    (hi : Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) * ‖z p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d)))
    (hdiv : ∀ t y, spatialDivergence (z t) y = 0)
    (W : ℝ → MatrixSignedMeasure d)
    (hw : IsSubsolution u₀ E (fun t => v t + velocityPath z hz hdiv t) W) :
    hw.weightedVelocity = hV.weightedVelocity + weightedOscillation z hz hi := by
  exact weightedPathL2_add (fun t => (v t : VelocityL2 d)) (smoothTestL2 z hz)
    (memLp_weightedTimeVolume_of_bound _
      (solenoidal_weak_continuousOn_inclusion hV.weakly_continuous) hV.kineticEnergy_le)
    (smoothTestL2_memLp z hz hi)

/-- Exact local conversion from Reynolds trace to the kinetic-energy
deficit, for the same actual L2 velocity and continuous representative. -/
theorem reynolds_trace_integral_eq_deficit
    (u : VelocityL2 d) (f : Torus d → SpatialVector d) (hf : Continuous f)
    (hrep : (u : Torus d → SpatialVector d) =ᵐ[torusVolume d] f)
    (A : Torus d → Matrix (Fin d) (Fin d) ℝ) (hA : Continuous A) (E : ℝ)
    (htrace : (1 / 2 : ℝ) * (∫ x : Torus d, Matrix.trace (A x) ∂torusVolume d) = E) :
    (∫ x : Torus d,
      Matrix.trace (MatrixPerturbation.reynoldsStress (fun i => f x i) (A x))
      ∂torusVolume d) = 2 * (E - kineticEnergy u) := by
  have hnorm : (∫ x : Torus d, ‖f x‖ ^ 2 ∂torusVolume d) = 2 * kineticEnergy u := by
    have he := kineticEnergy_eq_integral u
    have hr : (∫ x : Torus d, ‖u x‖ ^ 2 ∂torusVolume d) =
        ∫ x : Torus d, ‖f x‖ ^ 2 ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards [hrep] with x hx
      rw [hx]
    rw [hr] at he
    linarith
  calc
    _ = (∫ x : Torus d, Matrix.trace (A x) ∂torusVolume d) -
        ∫ x : Torus d, ‖f x‖ ^ 2 ∂torusVolume d := by
      simp only [MatrixPerturbation.reynoldsStress, Matrix.trace_sub,
        MatrixPerturbation.trace_outer_self, ← EuclideanSpace.real_norm_sq_eq]
      exact integral_sub (continuous_torus_integrable _ hA.matrix_trace)
        (continuous_torus_integrable _ (hf.norm.pow 2))
    _ = 2 * (E - kineticEnergy u) := by rw [hnorm]; linarith

end AdmissibleEuler.LocalizedWeightedPerturbation

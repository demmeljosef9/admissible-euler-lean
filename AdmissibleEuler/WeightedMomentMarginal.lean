module

public import AdmissibleEuler.WeightedMomentTightness
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The exact joint trace budget of the weighted moment limit

The diagonal directional measures are summed before taking the limit.
Their density is exactly the squared Euclidean norm, so their time
marginal is bounded by `2 * initialEnergy * weightedTimeVolume`, with no
dimension factor. Domination is preserved under weak convergence of
genuine finite measures by bounded continuous tests, closed-set
approximation, and weak regularity.

The conclusions concern the same positive measures from the common
Galerkin extraction. Every polarization direction is dominated by four
times that single trace measure. Consequently every directional time
marginal is absolutely continuous with respect to the actual exponential
time measure. These are prerequisites for disintegration; no spatial
absolute continuity or density of the limiting measures is asserted.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology MeasureTheory

/-- Domination survives simultaneous weak convergence of two sequences
of actual finite Borel measures. The proof tests first against bounded
nonnegative continuous functions, then closed sets, then measurable sets.
-/
theorem finiteMeasure_le_of_weak_limits
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μs νs : ℕ → FiniteMeasure X) (μ ν : FiniteMeasure X)
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hle : ∀ n, (μs n : Measure X) ≤ (νs n : Measure X)) :
    (μ : Measure X) ≤ (ν : Measure X) := by
  have htest (g : BoundedContinuousFunction X ℝ≥0) :
      (∫⁻ x, (g x : ℝ≥0∞) ∂(μ : Measure X)) ≤
        ∫⁻ x, (g x : ℝ≥0∞) ∂(ν : Measure X) :=
    le_of_tendsto_of_tendsto
      (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ g)
      (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hν g)
      (Eventually.of_forall fun n => lintegral_mono' (hle n) le_rfl)
  have hclosed (K : Set X) (hK : IsClosed K) :
      (μ : Measure X) K ≤ (ν : Measure X) K :=
    le_of_tendsto_of_tendsto
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK (μ : Measure X))
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK (ν : Measure X))
      (Eventually.of_forall fun n => htest (hK.apprSeq n))
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top (μ : Measure X) s)]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => ?_
  exact (hclosed K hK).trans (measure_mono hKs)

/-- The actual weighted space-time trace density. -/
def weightedTraceMeasure {d : ℕ} (f : ℝ × Torus d → SpatialVector d) :
    Measure (ℝ × Torus d) :=
  (weightedTimeVolume.prod (torusVolume d)).withDensity
    (fun p => ENNReal.ofReal (‖f p‖ ^ 2))

/-- The sum of coordinate moments is exactly the trace density, rather
than a sum of independent upper bounds. -/
theorem weightedTraceMeasure_eq_sum {d : ℕ}
    (f : ℝ × Torus d → SpatialVector d)
    (hf : AEStronglyMeasurable f (weightedTimeVolume.prod (torusVolume d))) :
    weightedTraceMeasure f = ∑ i : Fin d,
      weightedDirectionalMeasure f (EuclideanSpace.single i 1) := by
  have hdensity (i : Fin d) : AEMeasurable
      (fun p => ENNReal.ofReal ((inner ℝ (EuclideanSpace.single i 1) (f p)) ^ 2))
      (weightedTimeVolume.prod (torusVolume d)) := by
    have hi : AEStronglyMeasurable (fun p => inner ℝ (EuclideanSpace.single i 1) (f p))
        (weightedTimeVolume.prod (torusVolume d)) :=
      aestronglyMeasurable_const.inner hf
    simpa only [Pi.mul_def, pow_two] using (hi.mul hi).aemeasurable.ennreal_ofReal
  apply Measure.ext
  intro s hs
  rw [weightedTraceMeasure, withDensity_apply _ hs, Measure.finsetSum_apply]
  simp_rw [weightedDirectionalMeasure, withDensity_apply _ hs]
  rw [← lintegral_finsetSum' Finset.univ (fun i _ => (hdensity i).restrict)]
  apply lintegral_congr_ae
  filter_upwards with p
  have hnorm : ‖f p‖ ^ 2 = ∑ i : Fin d,
      (inner ℝ (EuclideanSpace.single i 1) (f p)) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_single_left]
  rw [hnorm, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]

/-- The source energy ceiling controls the joint trace on every time
cylinder by exactly twice the energy, independently of dimension. -/
theorem weightedTraceMeasure_cylinder_le {d : ℕ}
    (u : ℝ → VelocityL2 d) (f : ℝ × Torus d → SpatialVector d) (E : ℝ≥0)
    (hf : AEStronglyMeasurable f (weightedTimeVolume.prod (torusVolume d)))
    (hrep : ∀ᵐ t ∂weightedTimeVolume,
      (fun x : Torus d => f (t, x)) =ᵐ[torusVolume d] (u t : Torus d → SpatialVector d))
    (hE : ∀ᵐ t ∂weightedTimeVolume, kineticEnergy (u t) ≤ (E : ℝ))
    {s : Set ℝ} (hs : MeasurableSet s) :
    weightedTraceMeasure f (s ×ˢ (Set.univ : Set (Torus d))) ≤
      ((2 * E : ℝ≥0) : ℝ≥0∞) * weightedTimeVolume s := by
  have hdensity : AEMeasurable (fun p => ENNReal.ofReal (‖f p‖ ^ 2))
      (weightedTimeVolume.prod (torusVolume d)) := by
    simpa only [Pi.mul_def, pow_two] using (hf.norm.mul hf.norm).aemeasurable.ennreal_ofReal
  have hslice : ∀ᵐ t ∂weightedTimeVolume,
      (∫⁻ x : Torus d, ENNReal.ofReal (‖f (t, x)‖ ^ 2) ∂torusVolume d) ≤
        ((2 * E : ℝ≥0) : ℝ≥0∞) := by
    filter_upwards [hrep, hE] with t ht htE
    have hnorm : (∫ x : Torus d, ‖u t x‖ ^ 2 ∂torusVolume d) =
        2 * kineticEnergy (u t) := by
      rw [kineticEnergy_eq_integral]
      ring
    calc
      (∫⁻ x : Torus d, ENNReal.ofReal (‖f (t, x)‖ ^ 2) ∂torusVolume d) =
          ∫⁻ x : Torus d, ENNReal.ofReal (‖u t x‖ ^ 2) ∂torusVolume d :=
        lintegral_congr_ae (ht.fun_comp (fun v => ENNReal.ofReal (‖v‖ ^ 2)))
      _ = ENNReal.ofReal (∫ x : Torus d, ‖u t x‖ ^ 2 ∂torusVolume d) :=
        (ofReal_integral_eq_lintegral_ofReal (velocity_integrable_norm_sq (u t))
          (Eventually.of_forall fun x => sq_nonneg ‖u t x‖)).symm
      _ = ENNReal.ofReal (2 * kineticEnergy (u t)) := by rw [hnorm]
      _ ≤ ENNReal.ofReal (2 * (E : ℝ)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htE (by norm_num))
      _ = ((2 * E : ℝ≥0) : ℝ≥0∞) := by
        have hreal : ((2 * E : ℝ≥0) : ℝ) = 2 * (E : ℝ) := by simp
        rw [← hreal, ENNReal.ofReal_coe_nnreal]
  rw [weightedTraceMeasure, withDensity_apply _ (hs.prod MeasurableSet.univ),
    setLIntegral_prod _ hdensity.restrict]
  simp only [Measure.restrict_univ]
  calc
    (∫⁻ t in s, ∫⁻ x : Torus d, ENNReal.ofReal (‖f (t, x)‖ ^ 2)
        ∂torusVolume d ∂weightedTimeVolume) ≤
        ∫⁻ _t in s, ((2 * E : ℝ≥0) : ℝ≥0∞) ∂weightedTimeVolume :=
      lintegral_mono_ae (ae_restrict_of_ae hslice)
    _ = _ := by simp

/-- Every directional moment is dominated by the same trace measure.
The coefficient is the actual squared Euclidean norm of the direction. -/
theorem weightedDirectionalMeasure_le_weightedTrace {d : ℕ}
    (f : ℝ × Torus d → SpatialVector d) (a : SpatialVector d) :
    weightedDirectionalMeasure f a ≤ (‖a‖₊ ^ 2 : ℝ≥0) • weightedTraceMeasure f := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [weightedDirectionalMeasure, withDensity_apply _ hs,
    Measure.coe_nnreal_smul_apply, weightedTraceMeasure, withDensity_apply _ hs]
  calc
    (∫⁻ p in s, ENNReal.ofReal ((inner ℝ a (f p)) ^ 2)
        ∂weightedTimeVolume.prod (torusVolume d)) ≤
        ∫⁻ p in s, ENNReal.ofReal (‖a‖ ^ 2) * ENNReal.ofReal (‖f p‖ ^ 2)
          ∂weightedTimeVolume.prod (torusVolume d) := by
      apply lintegral_mono
      intro p
      change ENNReal.ofReal ((inner ℝ a (f p)) ^ 2) ≤
        ENNReal.ofReal (‖a‖ ^ 2) * ENNReal.ofReal (‖f p‖ ^ 2)
      rw [← ENNReal.ofReal_mul (sq_nonneg ‖a‖)]
      apply ENNReal.ofReal_le_ofReal
      have hsq := (sq_le_sq₀ (norm_nonneg (inner ℝ a (f p)))
        (mul_nonneg (norm_nonneg a) (norm_nonneg (f p)))).mpr
          (norm_inner_le_norm a (f p))
      simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hsq
    _ = ENNReal.ofReal (‖a‖ ^ 2) *
        ∫⁻ p in s, ENNReal.ofReal (‖f p‖ ^ 2)
          ∂weightedTimeVolume.prod (torusVolume d) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      have hreal : ((‖a‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖a‖ ^ 2 := by simp
      rw [← hreal, ENNReal.ofReal_coe_nnreal]

private theorem spatialPolarizationDirection_norm_sq_le_four {d : ℕ}
    (i : MatrixPolarizationIndex d) : ‖spatialPolarizationDirection i‖ ^ 2 ≤ 4 := by
  cases i with
  | inl i => simp [spatialPolarizationDirection]
  | inr p =>
    change ‖EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 1‖ ^ 2 ≤ 4
    have hnorm : ‖EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 1‖ ≤ 2 := by
      calc
        _ ≤ ‖EuclideanSpace.single p.1 (1 : ℝ)‖ + ‖EuclideanSpace.single p.2 (1 : ℝ)‖ :=
          norm_add_le _ _
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 1)]

/-- The complete finite polarization family is dominated by four times
one trace measure, also when the two pair indices coincide. -/
theorem weightedPolarizationMeasure_le_four_trace {d : ℕ}
    (f : ℝ × Torus d → SpatialVector d) (i : MatrixPolarizationIndex d) :
    weightedDirectionalMeasure f (spatialPolarizationDirection i) ≤
      (4 : ℝ≥0) • weightedTraceMeasure f := by
  apply (weightedDirectionalMeasure_le_weightedTrace f (spatialPolarizationDirection i)).trans
  have hC : (‖spatialPolarizationDirection i‖₊ ^ 2 : ℝ≥0) ≤ 4 := by
    exact_mod_cast spatialPolarizationDirection_norm_sq_le_four i
  apply Measure.le_iff.mpr
  intro s _hs
  simp only [Measure.coe_nnreal_smul_apply]
  exact mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr hC) bot_le

/-- The single positive trace measure associated with all diagonal
members of the common polarization family. -/
def polarizationTraceMoment {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) :
    FiniteMeasure (ℝ × Torus d) :=
  ∑ i : Fin d, ν (Sum.inl i)

private theorem galerkinTraceMoment_toMeasure (d N : ℕ) (u₀ : SolenoidalL2 d) :
    (polarizationTraceMoment (fun i => galerkinDirectionalMoment d N u₀
      (spatialPolarizationDirection i)) : Measure (ℝ × Torus d)) =
      weightedTraceMeasure (fun p => galerkinField d N u₀ p.1 p.2) := by
  simp only [polarizationTraceMoment, FiniteMeasure.toMeasure_sum]
  change (∑ i : Fin d, weightedDirectionalMeasure
    (fun p => galerkinField d N u₀ p.1 p.2) (EuclideanSpace.single i 1)) = _
  exact (weightedTraceMeasure_eq_sum _
    (galerkinField_joint_continuous d N u₀).aestronglyMeasurable).symm

/-- The actual Galerkin trace has the exact source time-marginal ceiling.
All diagonal components share the one energy budget before any limit. -/
theorem galerkinTraceMoment_marginal_le (d N : ℕ) (u₀ : SolenoidalL2 d) :
    Measure.map Prod.fst
      (polarizationTraceMoment (fun i => galerkinDirectionalMoment d N u₀
        (spatialPolarizationDirection i)) : Measure (ℝ × Torus d)) ≤
      (2 * ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩ : ℝ≥0) •
        weightedTimeVolume := by
  rw [galerkinTraceMoment_toMeasure]
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply measurable_fst hs, Measure.coe_nnreal_smul_apply]
  have hpre : (Prod.fst ⁻¹' s : Set (ℝ × Torus d)) = s ×ˢ Set.univ := by
    ext p
    simp
  rw [hpre]
  exact weightedTraceMeasure_cylinder_le
    (fun t => (galerkinVelocity d N u₀ t : VelocityL2 d))
    (fun p => galerkinField d N u₀ p.1 p.2)
    ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    (galerkinField_joint_continuous d N u₀).aestronglyMeasurable
    (Eventually.of_forall fun t => galerkinField_coeFn_ae d N u₀ t)
    (Eventually.of_forall fun t => galerkinVelocity_energy_le d N u₀ t) hs

private theorem polarizationTraceMoment_tendsto {d : ℕ}
    (μ : ℕ → MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hlim : ∀ i, Tendsto (fun n => μ n i) atTop (𝓝 (ν i))) :
    Tendsto (fun n => polarizationTraceMoment (μ n)) atTop
      (𝓝 (polarizationTraceMoment ν)) := by
  exact tendsto_finsetSum Finset.univ (fun i _ => hlim (Sum.inl i))

section CommonLimit

variable {d : ℕ} (u₀ : SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hlim : ∀ i, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection i)) atTop (𝓝 (ν i)))

include hlim

/-- The same common positive moment limit retains the exact trace
marginal bound. In particular there is no dimension factor in its energy
budget. -/
theorem polarizationLimit_trace_marginal_le :
    Measure.map Prod.fst (polarizationTraceMoment ν : Measure (ℝ × Torus d)) ≤
      (2 * ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩ : ℝ≥0) •
        weightedTimeVolume := by
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  let μ : ℕ → FiniteMeasure (ℝ × Torus d) := fun n =>
    polarizationTraceMoment (fun i => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection i))
  let ρ : FiniteMeasure ℝ := (2 * E) • ⟨weightedTimeVolume, inferInstance⟩
  have htrace : Tendsto μ atTop (𝓝 (polarizationTraceMoment ν)) :=
    polarizationTraceMoment_tendsto _ ν hlim
  have hmap := FiniteMeasure.tendsto_map_of_tendsto_of_continuous
    μ (polarizationTraceMoment ν) htrace (f := Prod.fst) continuous_fst
  have horder (n : ℕ) : ((μ n).map Prod.fst : Measure ℝ) ≤ (ρ : Measure ℝ) := by
    change Measure.map Prod.fst (μ n : Measure (ℝ × Torus d)) ≤
      (2 * E) • weightedTimeVolume
    exact galerkinTraceMoment_marginal_le d (η n) u₀
  have h := finiteMeasure_le_of_weak_limits
    (fun n => (μ n).map Prod.fst) (fun _ => ρ)
    ((polarizationTraceMoment ν).map Prod.fst) ρ
    hmap tendsto_const_nhds horder
  exact h

/-- Every member of the same common positive limit is dominated by four
times the single limiting trace measure. Singular spatial parts are retained.
-/
theorem polarizationLimit_le_four_trace (i : MatrixPolarizationIndex d) :
    (ν i : Measure (ℝ × Torus d)) ≤
      (4 : ℝ≥0) • (polarizationTraceMoment ν : Measure (ℝ × Torus d)) := by
  let μ : ℕ → FiniteMeasure (ℝ × Torus d) := fun n =>
    polarizationTraceMoment (fun j => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection j))
  have htrace : Tendsto μ atTop (𝓝 (polarizationTraceMoment ν)) :=
    polarizationTraceMoment_tendsto _ ν hlim
  have hscale : Tendsto (fun n => (4 : ℝ≥0) • μ n) atTop
      (𝓝 ((4 : ℝ≥0) • polarizationTraceMoment ν)) := htrace.const_smul 4
  have horder (n : ℕ) :
      (galerkinDirectionalMoment d (η n) u₀ (spatialPolarizationDirection i) :
        Measure (ℝ × Torus d)) ≤ ((4 : ℝ≥0) • μ n : FiniteMeasure (ℝ × Torus d)) := by
    rw [FiniteMeasure.toMeasure_smul]
    change weightedDirectionalMeasure (fun p => galerkinField d (η n) u₀ p.1 p.2)
      (spatialPolarizationDirection i) ≤
        (4 : ℝ≥0) • (μ n : Measure (ℝ × Torus d))
    rw [show (μ n : Measure (ℝ × Torus d)) =
      weightedTraceMeasure (fun p => galerkinField d (η n) u₀ p.1 p.2) from
        galerkinTraceMoment_toMeasure d (η n) u₀]
    exact weightedPolarizationMeasure_le_four_trace _ i
  have h := finiteMeasure_le_of_weak_limits
    (fun n => galerkinDirectionalMoment d (η n) u₀ (spatialPolarizationDirection i))
    (fun n => (4 : ℝ≥0) • μ n) (ν i) ((4 : ℝ≥0) • polarizationTraceMoment ν)
    (hlim i) hscale horder
  simpa only [FiniteMeasure.toMeasure_smul] using h

/-- The actual time marginal of every limiting positive directional
measure is absolutely continuous with respect to the source exponential
time measure. This is derived from the exact trace budget and does not
assert absolute continuity in space. -/
theorem polarizationLimit_time_marginal_absolutelyContinuous (i : MatrixPolarizationIndex d) :
    Measure.map Prod.fst (ν i : Measure (ℝ × Torus d)) ≪ weightedTimeVolume := by
  have htrace : Measure.map Prod.fst
      (polarizationTraceMoment ν : Measure (ℝ × Torus d)) ≪ weightedTimeVolume :=
    (polarizationLimit_trace_marginal_le u₀ η ν hlim).absolutelyContinuous.trans
      (Measure.AbsolutelyContinuous.rfl.smul_left
        (2 * ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩ : ℝ≥0))
  have hdir : (ν i : Measure (ℝ × Torus d)) ≪
      (polarizationTraceMoment ν : Measure (ℝ × Torus d)) :=
    (polarizationLimit_le_four_trace u₀ η ν hlim i).absolutelyContinuous.trans
      (Measure.AbsolutelyContinuous.rfl.smul_left (4 : ℝ≥0))
  exact (hdir.map measurable_fst).trans htrace

end CommonLimit

end AdmissibleEuler

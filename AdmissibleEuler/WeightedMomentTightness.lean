module

public import AdmissibleEuler.WeightedSpace
public import AdmissibleEuler.MatrixMeasureExtraction
public import AdmissibleEuler.GalerkinTrajectories
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tightness of the actual weighted space-time velocity moments

The positive directional measures have the genuine density
`exp (-t) * ⟪a, f(t,x)⟫²` on nonnegative time and the actual normalized
torus. A jointly measurable field is supplied explicitly, together with
its almost-everywhere identification with the spatial L² velocity. This
does not assert joint measurability of arbitrary nested L² representatives.
The continuous representatives of the constructed Galerkin trajectories
provide exactly these inputs.

The source energy ceiling derives the mass bound and the uniform
exponential tail bound. Thus tightness is proved on the noncompact
space-time domain, not assumed. The finite-family theorem then extracts
one subsequence for every positive polarization direction at once. The
limiting measures are genuine finite measures and are allowed to have
singular parts. Reconstructing and disintegrating their signed matrix
combination remains separate work.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Positive weighted directional moment on the actual space-time domain.
The base time measure is supported on the source half-line. -/
def weightedDirectionalMeasure {d : ℕ}
    (f : ℝ × Torus d → SpatialVector d) (a : SpatialVector d) :
    Measure (ℝ × Torus d) :=
  (weightedTimeVolume.prod (torusVolume d)).withDensity
    (fun p => ENNReal.ofReal ((inner ℝ a (f p)) ^ 2))

/-- Cauchy--Schwarz controls the genuine directional square integral by
the actual spatial kinetic energy. Both integrands are integrable. -/
theorem velocity_directional_square_integral_le {d : ℕ}
    (u : VelocityL2 d) (a : SpatialVector d) :
    (∫ x : Torus d, (inner ℝ a (u x)) ^ 2 ∂torusVolume d) ≤
      2 * kineticEnergy u * ‖a‖ ^ 2 := by
  have hm := MemLp.const_inner (𝕜 := ℝ) a (Lp.memLp u)
  have hi : Integrable (fun x : Torus d => (inner ℝ a (u x)) ^ 2)
      (torusVolume d) := by
    simpa only [Pi.mul_def, pow_two] using hm.integrable_mul hm
  have hpoint (x : Torus d) :
      (inner ℝ a (u x)) ^ 2 ≤ ‖a‖ ^ 2 * ‖u x‖ ^ 2 := by
    have hsq := (sq_le_sq₀ (norm_nonneg (inner ℝ a (u x)))
      (mul_nonneg (norm_nonneg a) (norm_nonneg (u x)))).mpr
        (norm_inner_le_norm a (u x))
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hsq
  have hnorm : (∫ x : Torus d, ‖u x‖ ^ 2 ∂torusVolume d) = ‖u‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using
      (MeasureTheory.L2.inner_def (𝕜 := ℝ) u u).symm
  calc
    (∫ x : Torus d, (inner ℝ a (u x)) ^ 2 ∂torusVolume d) ≤
        ∫ x : Torus d, ‖a‖ ^ 2 * ‖u x‖ ^ 2 ∂torusVolume d :=
      integral_mono hi ((velocity_integrable_norm_sq u).const_mul _) hpoint
    _ = ‖a‖ ^ 2 * ‖u‖ ^ 2 := by rw [integral_const_mul, hnorm]
    _ = 2 * kineticEnergy u * ‖a‖ ^ 2 := by unfold kineticEnergy; ring

section EnergyCeiling

variable {d : ℕ}
    (u : ℝ → VelocityL2 d) (f : ℝ × Torus d → SpatialVector d) (E : ℝ≥0)
    (hf : AEStronglyMeasurable f (weightedTimeVolume.prod (torusVolume d)))
    (hrep : ∀ᵐ t ∂weightedTimeVolume,
      (fun x : Torus d => f (t, x)) =ᵐ[torusVolume d] (u t : Torus d → SpatialVector d))
    (hE : ∀ᵐ t ∂weightedTimeVolume, kineticEnergy (u t) ≤ (E : ℝ))

include hf hrep hE

/-- Every measurable time cylinder has mass bounded by its exponential
time mass times the source energy ceiling. This retains arbitrary spatial
concentration and does not impose a pointwise velocity bound. -/
theorem weightedDirectionalMeasure_cylinder_le (a : SpatialVector d)
    {s : Set ℝ} (hs : MeasurableSet s) :
    weightedDirectionalMeasure f a (s ×ˢ (Set.univ : Set (Torus d))) ≤
      ((2 * E * ‖a‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) * weightedTimeVolume s := by
  have hi : AEStronglyMeasurable (fun p => inner ℝ a (f p))
      (weightedTimeVolume.prod (torusVolume d)) :=
    aestronglyMeasurable_const.inner hf
  have hdensity : AEMeasurable (fun p => ENNReal.ofReal ((inner ℝ a (f p)) ^ 2))
      (weightedTimeVolume.prod (torusVolume d)) := by
    simpa only [Pi.mul_def, pow_two] using (hi.mul hi).aemeasurable.ennreal_ofReal
  have hslice : ∀ᵐ t ∂weightedTimeVolume,
      (∫⁻ x : Torus d, ENNReal.ofReal ((inner ℝ a (f (t, x))) ^ 2) ∂torusVolume d) ≤
        ((2 * E * ‖a‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    filter_upwards [hrep, hE] with t ht htE
    have hm := MemLp.const_inner (𝕜 := ℝ) a (Lp.memLp (u t))
    have hint : Integrable (fun x : Torus d => (inner ℝ a (u t x)) ^ 2)
        (torusVolume d) := by
      simpa only [Pi.mul_def, pow_two] using hm.integrable_mul hm
    calc
      (∫⁻ x : Torus d, ENNReal.ofReal ((inner ℝ a (f (t, x))) ^ 2) ∂torusVolume d) =
          ∫⁻ x : Torus d, ENNReal.ofReal ((inner ℝ a (u t x)) ^ 2) ∂torusVolume d :=
        lintegral_congr_ae (ht.fun_comp (fun v => ENNReal.ofReal ((inner ℝ a v) ^ 2)))
      _ = ENNReal.ofReal (∫ x : Torus d, (inner ℝ a (u t x)) ^ 2 ∂torusVolume d) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => sq_nonneg (inner ℝ a (u t x)))).symm
      _ ≤ ENNReal.ofReal (2 * kineticEnergy (u t) * ‖a‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (velocity_directional_square_integral_le (u t) a)
      _ ≤ ENNReal.ofReal (2 * (E : ℝ) * ‖a‖ ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htE (by norm_num)) (sq_nonneg ‖a‖)
      _ = ((2 * E * ‖a‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
        have hreal : ((2 * E * ‖a‖₊ ^ 2 : ℝ≥0) : ℝ) =
            2 * (E : ℝ) * ‖a‖ ^ 2 := by simp
        rw [← hreal, ENNReal.ofReal_coe_nnreal]
  rw [weightedDirectionalMeasure, withDensity_apply _ (hs.prod MeasurableSet.univ),
    setLIntegral_prod _ hdensity.restrict]
  simp only [Measure.restrict_univ]
  calc
    (∫⁻ t in s, ∫⁻ x : Torus d,
        ENNReal.ofReal ((inner ℝ a (f (t, x))) ^ 2) ∂torusVolume d ∂weightedTimeVolume) ≤
        ∫⁻ _t in s, ((2 * E * ‖a‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ∂weightedTimeVolume :=
      lintegral_mono_ae (ae_restrict_of_ae hslice)
    _ = _ := by simp

/-- The actual directional density is genuinely integrable on the full
weighted space-time domain. Thus no totalized integral or nonmeasurable
representative is used in the moment construction. -/
theorem weightedDirectional_square_integrable (a : SpatialVector d) :
    Integrable (fun p : ℝ × Torus d => (inner ℝ a (f p)) ^ 2)
      (weightedTimeVolume.prod (torusVolume d)) := by
  have hi : AEStronglyMeasurable (fun p => inner ℝ a (f p))
      (weightedTimeVolume.prod (torusVolume d)) :=
    aestronglyMeasurable_const.inner hf
  have hsquare : AEStronglyMeasurable (fun p => (inner ℝ a (f p)) ^ 2)
      (weightedTimeVolume.prod (torusVolume d)) := by
    simpa only [Pi.mul_def, pow_two] using hi.mul hi
  apply (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hsquare
    (Eventually.of_forall fun p => sq_nonneg (inner ℝ a (f p)))).mp
  have hbound := weightedDirectionalMeasure_cylinder_le u f E hf hrep hE a
    MeasurableSet.univ
  simp only [Set.univ_prod_univ, weightedTimeVolume_univ, mul_one] at hbound
  rw [weightedDirectionalMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hbound
  exact (hbound.trans_lt ENNReal.coe_lt_top).ne

theorem weightedDirectionalMeasure_finite (a : SpatialVector d) :
    IsFiniteMeasure (weightedDirectionalMeasure f a) := by
  have hbound := weightedDirectionalMeasure_cylinder_le u f E hf hrep hE a
    MeasurableSet.univ
  simp only [Set.univ_prod_univ, weightedTimeVolume_univ, mul_one] at hbound
  exact ⟨hbound.trans_lt ENNReal.coe_lt_top⟩

/-- The same directional measure bundled as a genuine finite measure;
its finiteness is derived from the source energy ceiling. -/
def weightedDirectionalFiniteMeasure (a : SpatialVector d) : FiniteMeasure (ℝ × Torus d) :=
  ⟨weightedDirectionalMeasure f a, weightedDirectionalMeasure_finite u f E hf hrep hE a⟩

/-- The exact energy-derived mass bound for the bundled measure. -/
theorem weightedDirectionalFiniteMeasure_mass_le (a : SpatialVector d) :
    (weightedDirectionalFiniteMeasure u f E hf hrep hE a).mass ≤ 2 * E * ‖a‖₊ ^ 2 := by
  apply ENNReal.coe_le_coe.mp
  rw [FiniteMeasure.ennreal_mass, weightedDirectionalFiniteMeasure,
    FiniteMeasure.toMeasure_mk]
  have hbound := weightedDirectionalMeasure_cylinder_le u f E hf hrep hE a
    MeasurableSet.univ
  simpa only [Set.univ_prod_univ, weightedTimeVolume_univ, mul_one] using hbound

end EnergyCeiling

/-- The complement of a compact source-time interval has exactly the
exponential tail mass. The negative-time component contributes zero. -/
theorem weightedTimeVolume_compl_Icc {T : ℝ} (hT : 0 ≤ T) :
    weightedTimeVolume (Icc (0 : ℝ) T)ᶜ = ENNReal.ofReal (Real.exp (-T)) := by
  have hset : (Icc (0 : ℝ) T)ᶜ ∩ Ici (0 : ℝ) = Ioi T := by
    ext t
    simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_Ici, mem_Ioi]
    constructor
    · rintro ⟨ht, ht0⟩
      exact lt_of_not_ge (fun htT => ht ⟨ht0, htT⟩)
    · intro ht
      exact ⟨fun h => (not_lt_of_ge h.2) ht, hT.trans ht.le⟩
  rw [weightedTimeVolume, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, hset]
  calc
    (∫⁻ t in Ioi T, ENNReal.ofReal (timeWeight t)) =
        ENNReal.ofReal (∫ t in Ioi T, Real.exp (-t)) :=
      (ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi T)
        (Eventually.of_forall fun t => (Real.exp_pos (-t)).le)).symm
    _ = _ := by rw [integral_exp_neg_Ioi]

/-- The energy ceiling gives a uniform exponential tail on compact
space-time cylinders, including the same initial endpoint as the source. -/
theorem weightedDirectionalMeasure_tail_le {d : ℕ}
    (u : ℝ → VelocityL2 d) (f : ℝ × Torus d → SpatialVector d) (E : ℝ≥0)
    (hf : AEStronglyMeasurable f (weightedTimeVolume.prod (torusVolume d)))
    (hrep : ∀ᵐ t ∂weightedTimeVolume,
      (fun x : Torus d => f (t, x)) =ᵐ[torusVolume d] (u t : Torus d → SpatialVector d))
    (hE : ∀ᵐ t ∂weightedTimeVolume, kineticEnergy (u t) ≤ (E : ℝ))
    (a : SpatialVector d) {T : ℝ} (hT : 0 ≤ T) :
    weightedDirectionalMeasure f a (Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Torus d)))ᶜ ≤
      ((2 * E * ‖a‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-T)) := by
  have hset : (Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Torus d)))ᶜ =
      (Icc (0 : ℝ) T)ᶜ ×ˢ (Set.univ : Set (Torus d)) := by
    ext p
    simp
  rw [hset, ← weightedTimeVolume_compl_Icc hT]
  exact weightedDirectionalMeasure_cylinder_le u f E hf hrep hE a measurableSet_Icc.compl

/-- Actual tightness on the noncompact half-line times the compact torus,
derived from the uniform source energy ceiling and the exponential tails.
No spatial pointwise bound or compact support is assumed. -/
theorem weightedDirectionalMeasures_isTight {d : ℕ}
    (u : ℕ → ℝ → VelocityL2 d) (f : ℕ → ℝ × Torus d → SpatialVector d) (E : ℝ≥0)
    (hf : ∀ n, AEStronglyMeasurable (f n) (weightedTimeVolume.prod (torusVolume d)))
    (hrep : ∀ n, ∀ᵐ t ∂weightedTimeVolume,
      (fun x : Torus d => f n (t, x)) =ᵐ[torusVolume d]
        (u n t : Torus d → SpatialVector d))
    (hE : ∀ n, ∀ᵐ t ∂weightedTimeVolume, kineticEnergy (u n t) ≤ (E : ℝ))
    (a : SpatialVector d) :
    IsTightMeasureSet (range (fun n => weightedDirectionalMeasure (f n) a)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hεtop : ε = ∞
  · subst ε
    exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  let C : ℝ≥0 := 2 * E * ‖a‖₊ ^ 2
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  have hlim : Tendsto (fun T : ℝ => (C : ℝ) * Real.exp (-T)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C : ℝ)
  have hsmall : ∀ᶠ T : ℝ in atTop, (C : ℝ) * Real.exp (-T) < ε.toReal :=
    hlim.eventually (gt_mem_nhds hεreal)
  obtain ⟨T, hT, hTsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and hsmall).exists
  refine ⟨Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Torus d)),
    isCompact_Icc.prod isCompact_univ, ?_⟩
  rintro μ ⟨n, rfl⟩
  calc
    weightedDirectionalMeasure (f n) a
        (Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Torus d)))ᶜ ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-T)) :=
      weightedDirectionalMeasure_tail_le (u n) (f n) E (hf n) (hrep n) (hE n) a hT
    _ = ENNReal.ofReal ((C : ℝ) * Real.exp (-T)) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using
        (ENNReal.ofReal_mul (p := (C : ℝ)) (q := Real.exp (-T)) C.property).symm
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hTsmall.le
    _ = ε := ENNReal.ofReal_toReal hεtop

/-- Any finite list of genuine directional velocity measures converges
along one common subsequence. Tightness and each mass bound are derived
from the actual energy ceiling; neither is an input to this theorem. -/
theorem exists_common_subsequence_weightedDirectionalMeasures {d : ℕ}
    {ι : Type*} [Fintype ι] (a : ι → SpatialVector d)
    (u : ℕ → ℝ → VelocityL2 d) (f : ℕ → ℝ × Torus d → SpatialVector d) (E : ℝ≥0)
    (hf : ∀ n, AEStronglyMeasurable (f n) (weightedTimeVolume.prod (torusVolume d)))
    (hrep : ∀ n, ∀ᵐ t ∂weightedTimeVolume,
      (fun x : Torus d => f n (t, x)) =ᵐ[torusVolume d]
        (u n t : Torus d → SpatialVector d))
    (hE : ∀ n, ∀ᵐ t ∂weightedTimeVolume, kineticEnergy (u n t) ≤ (E : ℝ)) :
    ∃ ν : ι → FiniteMeasure (ℝ × Torus d),
      (∀ i, (ν i).mass ≤ 2 * E * ‖a i‖₊ ^ 2) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i,
        Tendsto (fun n => weightedDirectionalFiniteMeasure
          (u (φ n)) (f (φ n)) E (hf (φ n)) (hrep (φ n)) (hE (φ n)) (a i))
          atTop (𝓝 (ν i)) := by
  let μ : ι → ℕ → FiniteMeasure (ℝ × Torus d) := fun i n =>
    weightedDirectionalFiniteMeasure (u n) (f n) E (hf n) (hrep n) (hE n) (a i)
  have hMass : ∀ i n, (μ i n).mass ≤ 2 * E * ‖a i‖₊ ^ 2 := fun i n =>
    weightedDirectionalFiniteMeasure_mass_le (u n) (f n) E (hf n) (hrep n) (hE n) (a i)
  have hTight : ∀ i, IsTightMeasureSet (range (fun n => (μ i n : Measure (ℝ × Torus d)))) :=
    fun i => weightedDirectionalMeasures_isTight u f E hf hrep hE (a i)
  obtain ⟨ν, hνMass, φ, hφ, hlim⟩ :=
    exists_common_subsequence_tendsto_finiteMeasures μ (fun i => 2 * E * ‖a i‖₊ ^ 2)
      hMass hTight
  refine ⟨ν, hνMass, φ, hφ, ?_⟩
  intro i
  change Tendsto (μ i ∘ φ) atTop (𝓝 (ν i))
  exact hlim i

/-- The actual Euclidean coordinate and pair-sum directions needed for
the matrix polarization identity, with the zero spatial mode retained. -/
def spatialPolarizationDirection {d : ℕ} : MatrixPolarizationIndex d → SpatialVector d
  | Sum.inl i => EuclideanSpace.single i 1
  | Sum.inr p => EuclideanSpace.single p.1 1 + EuclideanSpace.single p.2 1

/-- The common subsequence simultaneously carries all positive measures
needed to recover every matrix entry by polarization. -/
theorem exists_common_subsequence_weightedPolarizationMeasures {d : ℕ}
    (u : ℕ → ℝ → VelocityL2 d) (f : ℕ → ℝ × Torus d → SpatialVector d) (E : ℝ≥0)
    (hf : ∀ n, AEStronglyMeasurable (f n) (weightedTimeVolume.prod (torusVolume d)))
    (hrep : ∀ n, ∀ᵐ t ∂weightedTimeVolume,
      (fun x : Torus d => f n (t, x)) =ᵐ[torusVolume d]
        (u n t : Torus d → SpatialVector d))
    (hE : ∀ n, ∀ᵐ t ∂weightedTimeVolume, kineticEnergy (u n t) ≤ (E : ℝ)) :
    ∃ ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d),
      (∀ i, (ν i).mass ≤ 2 * E * ‖spatialPolarizationDirection i‖₊ ^ 2) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i,
        Tendsto (fun n => weightedDirectionalFiniteMeasure
          (u (φ n)) (f (φ n)) E (hf (φ n)) (hrep (φ n)) (hE (φ n))
            (spatialPolarizationDirection i)) atTop (𝓝 (ν i)) :=
  exists_common_subsequence_weightedDirectionalMeasures spatialPolarizationDirection
    u f E hf hrep hE

/-- The actual weighted directional moment of the chosen global Galerkin
trajectory. Every representation and energy input is derived from that
same trajectory and its unique continuous spatial representative. -/
def galerkinDirectionalMoment (d N : ℕ) (u₀ : SolenoidalL2 d)
    (a : SpatialVector d) : FiniteMeasure (ℝ × Torus d) :=
  weightedDirectionalFiniteMeasure
    (fun t => (galerkinVelocity d N u₀ t : VelocityL2 d))
    (fun p => galerkinField d N u₀ p.1 p.2)
    ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    (galerkinField_joint_continuous d N u₀).aestronglyMeasurable
    (Eventually.of_forall fun t => galerkinField_coeFn_ae d N u₀ t)
    (Eventually.of_forall fun t => galerkinVelocity_energy_le d N u₀ t) a

/-- Actual Galerkin moment extraction, with no measurability, tightness,
or energy assumption added to the initial datum. The input index map can
already be the subsequence chosen for velocity convergence. The new
strictly increasing map refines it, preserving a common witness for all
matrix directions and the subsequent velocity-and-moment construction. -/
theorem exists_common_subsequence_galerkinMoments (d : ℕ) (u₀ : SolenoidalL2 d)
    (η : ℕ → ℕ) :
    ∃ ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d),
      (∀ i, ((ν i).mass : ℝ) ≤
        2 * kineticEnergy (u₀ : VelocityL2 d) * ‖spatialPolarizationDirection i‖ ^ 2) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i,
        Tendsto (fun n => galerkinDirectionalMoment d (η (ψ n)) u₀
          (spatialPolarizationDirection i)) atTop (𝓝 (ν i)) := by
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  let u : ℕ → ℝ → VelocityL2 d := fun n t => (galerkinVelocity d (η n) u₀ t : VelocityL2 d)
  let f : ℕ → ℝ × Torus d → SpatialVector d :=
    fun n p => galerkinField d (η n) u₀ p.1 p.2
  have hf (n : ℕ) : AEStronglyMeasurable (f n)
      (weightedTimeVolume.prod (torusVolume d)) :=
    (galerkinField_joint_continuous d (η n) u₀).aestronglyMeasurable
  have hrep (n : ℕ) : ∀ᵐ t ∂weightedTimeVolume,
      (fun x : Torus d => f n (t, x)) =ᵐ[torusVolume d]
        (u n t : Torus d → SpatialVector d) :=
    Eventually.of_forall fun t => galerkinField_coeFn_ae d (η n) u₀ t
  have hE (n : ℕ) : ∀ᵐ t ∂weightedTimeVolume, kineticEnergy (u n t) ≤ (E : ℝ) :=
    Eventually.of_forall fun t => galerkinVelocity_energy_le d (η n) u₀ t
  obtain ⟨ν, hMass, ψ, hψ, hlim⟩ :=
    exists_common_subsequence_weightedPolarizationMeasures u f E hf hrep hE
  refine ⟨ν, ?_, ψ, hψ, ?_⟩
  · intro i
    have h : ((ν i).mass : ℝ) ≤ ((2 * E * ‖spatialPolarizationDirection i‖₊ ^ 2 : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr (hMass i)
    simp only [NNReal.coe_mul, NNReal.coe_pow] at h
    change ((ν i).mass : ℝ) ≤
      2 * kineticEnergy (u₀ : VelocityL2 d) * ‖spatialPolarizationDirection i‖ ^ 2 at h
    exact h
  · intro i
    change Tendsto (fun n => weightedDirectionalFiniteMeasure
      (u (ψ n)) (f (ψ n)) E (hf (ψ n)) (hrep (ψ n)) (hE (ψ n))
        (spatialPolarizationDirection i)) atTop (𝓝 (ν i))
    exact hlim i

end AdmissibleEuler

module

public import AdmissibleEuler.VelocityMomentKernel
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Localized lower bounds for the same Galerkin velocity limit

The lower-semicontinuity step in source Lemma 1 is first proved on each
spatial slice and then integrated against the exponential time measure by
Fatou's lemma. The limiting velocity enters through its genuine directional
kernel. Only the approximating Galerkin fields use a joint representative,
whose continuity and equality to each actual L² slice are already proved.

The conclusion compares the velocity-kernel integral with the liminf of the
actual Galerkin directional moments along the supplied common index map.
It neither chooses another subsequence nor assumes convergence of arbitrary
directional moment measures. Comparison with the finite polarization limits
and almost-everywhere matrix-defect positivity remain separate steps.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Topology ProbabilityTheory MeasureTheory

/-- A nonnegative continuous spatial test against the genuine velocity
directional measure equals the localized quadratic L² integral. Only
almost-everywhere measurability of the spatial representative is used. -/
theorem velocityDirectionalMeasure_lintegral_continuous
    {d : ℕ} (u : VelocityL2 d) (a : SpatialVector d)
    (b : C(Torus d, ℝ≥0)) :
    (∫⁻ x, (b x : ℝ≥0∞) ∂velocityDirectionalMeasure u a) =
      ENNReal.ofReal (∫ x : Torus d,
        (b x : ℝ) * (inner ℝ a (u x)) ^ 2 ∂torusVolume d) := by
  have hb : Continuous (fun x : Torus d => (b x : ℝ)) :=
    NNReal.continuous_coe.comp b.continuous
  have hbENN : Measurable (fun x : Torus d => (b x : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp b.continuous).measurable
  have hsquare : Integrable (fun x : Torus d => (inner ℝ a (u x)) ^ 2)
      (torusVolume d) := by
    have hm := MemLp.const_inner (𝕜 := ℝ) a (Lp.memLp u)
    simpa only [Pi.mul_def, pow_two] using hm.integrable_mul hm
  have hdensity : AEMeasurable
      (fun x : Torus d => ENNReal.ofReal ((inner ℝ a (u x)) ^ 2))
      (torusVolume d) :=
    hsquare.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hint : Integrable
      (fun x : Torus d => (b x : ℝ) * (inner ℝ a (u x)) ^ 2)
      (torusVolume d) :=
    WeakQuadratic.weighted_directional_integrable
      (fun x => (b x : ℝ)) hb (fun x => (b x).property) a u
  rw [velocityDirectionalMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ hdensity hbENN.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => mul_nonneg (b x).property (sq_nonneg _))]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal ((inner ℝ a (u x)) ^ 2) * (b x : ℝ≥0∞) =
    ENNReal.ofReal ((b x : ℝ) * (inner ℝ a (u x)) ^ 2)
  have hmul (c : ℝ≥0) (r : ℝ) :
      (c : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal ((c : ℝ) * r) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (ENNReal.ofReal_mul (p := (c : ℝ)) (q := r) c.property).symm
  exact (mul_comm _ _).trans (hmul (b x) _)

/-- For the same weakly continuous Galerkin velocity limit and the same
index map, every bounded nonnegative continuous space-time test satisfies
the localized time-integrated lower bound. The hypotheses are supplied by
the common velocity/moment construction; no directional weak-limit premise
or joint representative of the limiting velocity is added. -/
theorem galerkin_velocityDirectional_lintegral_le_liminf
    {d : ℕ} (u₀ : SolenoidalL2 d)
    (v : ℝ → SolenoidalL2 d) (φ : ℕ → ℕ)
    (hv : Continuous (fun t => toWeakSpace ℝ (SolenoidalL2 d) (v t)))
    (hE : ∀ t, kineticEnergy (v t : VelocityL2 d) ≤
      kineticEnergy (u₀ : VelocityL2 d))
    (hweak : ∀ t, Tendsto (fun n =>
      toWeakSpace ℝ (SolenoidalL2 d) (galerkinVelocity d (φ n) u₀ t)) atTop
        (𝓝 (toWeakSpace ℝ (SolenoidalL2 d) (v t))))
    (a : SpatialVector d) (g : BoundedContinuousFunction (ℝ × Torus d) ℝ≥0) :
    (∫⁻ p, (g p : ℝ≥0∞)
      ∂(weightedTimeVolume ⊗ₘ velocityDirectionalKernel v hv a)) ≤
      Filter.liminf (fun n => ∫⁻ p, (g p : ℝ≥0∞)
        ∂(galerkinDirectionalMoment d (φ n) u₀ a : Measure (ℝ × Torus d))) atTop := by
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  let κ : Kernel ℝ (Torus d) := velocityDirectionalKernel v hv a
  letI : IsFiniteKernel κ := velocityDirectionalKernel_isFinite v hv a E hE
  have hg : Measurable (fun p : ℝ × Torus d => (g p : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp g.continuous).measurable
  let f : ℕ → ℝ × Torus d → ℝ≥0∞ := fun n p =>
    ENNReal.ofReal ((inner ℝ a (galerkinField d (φ n) u₀ p.1 p.2)) ^ 2)
  have hf (n : ℕ) : Measurable (f n) := by
    have hc : Continuous (fun p : ℝ × Torus d =>
        (inner ℝ a (galerkinField d (φ n) u₀ p.1 p.2)) ^ 2) :=
      (continuous_const.inner (galerkinField_joint_continuous d (φ n) u₀)).pow 2
    exact hc.measurable.ennreal_ofReal
  let F : ℕ → ℝ → ℝ≥0∞ := fun n t =>
    ∫⁻ x : Torus d, (g (t, x) : ℝ≥0∞) * f n (t, x) ∂torusVolume d
  have hF (n : ℕ) : Measurable (F n) :=
    (hg.mul (hf n)).lintegral_prod_right'
  have hpoint (t : ℝ) :
      (∫⁻ x : Torus d, (g (t, x) : ℝ≥0∞) ∂κ t) ≤
        Filter.liminf (fun n => F n t) atTop := by
    let b : C(Torus d, ℝ≥0) :=
      ⟨fun x => g (t, x),
        g.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hb : Continuous (fun x : Torus d => (b x : ℝ)) :=
      NNReal.continuous_coe.comp b.continuous
    let Q : WeakSpace ℝ (VelocityL2 d) → ℝ := fun w =>
      ∫ x : Torus d, (b x : ℝ) *
        (inner ℝ a (((toWeakSpace ℝ (VelocityL2 d)).symm w) x)) ^ 2
        ∂torusVolume d
    have hQ : LowerSemicontinuous Q :=
      WeakQuadratic.weighted_directional_integral_lowerSemicontinuous
        (fun x => (b x : ℝ)) hb (fun x => (b x).property) a
    have hQe : LowerSemicontinuous
        (fun w : WeakSpace ℝ (VelocityL2 d) => ENNReal.ofReal (Q w)) :=
      ENNReal.continuous_ofReal.comp_lowerSemicontinuous hQ ENNReal.ofReal_mono
    have hw : Tendsto (fun n => toWeakSpace ℝ (VelocityL2 d)
        (galerkinVelocity d (φ n) u₀ t : VelocityL2 d)) atTop
        (𝓝 (toWeakSpace ℝ (VelocityL2 d) (v t : VelocityL2 d))) :=
      (((solenoidalWeakInclusion d).continuous.tendsto
        (toWeakSpace ℝ (SolenoidalL2 d) (v t))).comp (hweak t) :)
    have hliminf :
        ENNReal.ofReal (Q (toWeakSpace ℝ (VelocityL2 d) (v t : VelocityL2 d))) ≤
          Filter.liminf (fun n => ENNReal.ofReal (Q (toWeakSpace ℝ (VelocityL2 d)
            (galerkinVelocity d (φ n) u₀ t : VelocityL2 d)))) atTop :=
      (hQe.le_liminf _).trans
        (hw.liminf_le_liminf_comp (u := fun w => ENNReal.ofReal (Q w)))
    have hleft :
        (∫⁻ x : Torus d, (g (t, x) : ℝ≥0∞) ∂κ t) =
          ENNReal.ofReal (Q (toWeakSpace ℝ (VelocityL2 d) (v t : VelocityL2 d))) :=
      velocityDirectionalMeasure_lintegral_continuous (v t : VelocityL2 d) a b
    have hright (n : ℕ) : F n t =
        ENNReal.ofReal (Q (toWeakSpace ℝ (VelocityL2 d)
          (galerkinVelocity d (φ n) u₀ t : VelocityL2 d))) := by
      have hint : Integrable (fun x : Torus d => (b x : ℝ) *
          (inner ℝ a ((galerkinVelocity d (φ n) u₀ t : VelocityL2 d) x)) ^ 2)
          (torusVolume d) :=
        WeakQuadratic.weighted_directional_integrable
          (fun x => (b x : ℝ)) hb (fun x => (b x).property) a
          (galerkinVelocity d (φ n) u₀ t : VelocityL2 d)
      change (∫⁻ x : Torus d, (g (t, x) : ℝ≥0∞) *
          ENNReal.ofReal ((inner ℝ a (galerkinField d (φ n) u₀ t x)) ^ 2)
          ∂torusVolume d) =
        ENNReal.ofReal (∫ x : Torus d, (b x : ℝ) *
          (inner ℝ a ((galerkinVelocity d (φ n) u₀ t : VelocityL2 d) x)) ^ 2
          ∂torusVolume d)
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun x => mul_nonneg (b x).property (sq_nonneg _))]
      apply lintegral_congr_ae
      filter_upwards [galerkinField_coeFn_ae d (φ n) u₀ t] with x hx
      change (b x : ℝ≥0∞) *
          ENNReal.ofReal ((inner ℝ a (galerkinField d (φ n) u₀ t x)) ^ 2) =
        ENNReal.ofReal ((b x : ℝ) *
          (inner ℝ a ((galerkinVelocity d (φ n) u₀ t : VelocityL2 d) x)) ^ 2)
      rw [hx]
      have hmul (c : ℝ≥0) (r : ℝ) :
          (c : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal ((c : ℝ) * r) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using
          (ENNReal.ofReal_mul (p := (c : ℝ)) (q := r) c.property).symm
      exact hmul (b x) _
    rw [hleft]
    simp_rw [hright]
    exact hliminf
  have hprod (n : ℕ) :
      (∫⁻ p, (g p : ℝ≥0∞)
        ∂(galerkinDirectionalMoment d (φ n) u₀ a : Measure (ℝ × Torus d))) =
      ∫⁻ t, F n t ∂weightedTimeVolume := by
    change (∫⁻ p, (g p : ℝ≥0∞)
      ∂(weightedTimeVolume.prod (torusVolume d)).withDensity (f n)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ (hf n) hg]
    calc
      (∫⁻ p, (f n * fun p => (g p : ℝ≥0∞)) p
          ∂weightedTimeVolume.prod (torusVolume d)) =
          ∫⁻ p, (g p : ℝ≥0∞) * f n p
            ∂weightedTimeVolume.prod (torusVolume d) :=
        lintegral_congr fun p => mul_comm (f n p) (g p : ℝ≥0∞)
      _ = ∫⁻ t, F n t ∂weightedTimeVolume :=
        lintegral_prod _ (hg.mul (hf n)).aemeasurable
  change (∫⁻ p, (g p : ℝ≥0∞) ∂(weightedTimeVolume ⊗ₘ κ)) ≤ _
  calc
    (∫⁻ p, (g p : ℝ≥0∞) ∂(weightedTimeVolume ⊗ₘ κ)) =
        ∫⁻ t, ∫⁻ x : Torus d, (g (t, x) : ℝ≥0∞) ∂κ t ∂weightedTimeVolume :=
      Measure.lintegral_compProd hg
    _ ≤ ∫⁻ t, Filter.liminf (fun n => F n t) atTop ∂weightedTimeVolume :=
      lintegral_mono hpoint
    _ ≤ Filter.liminf (fun n => ∫⁻ t, F n t ∂weightedTimeVolume) atTop :=
      lintegral_liminf_le hF
    _ = Filter.liminf (fun n => ∫⁻ p, (g p : ℝ≥0∞)
        ∂(galerkinDirectionalMoment d (φ n) u₀ a : Measure (ℝ × Torus d))) atTop := by
      simp_rw [← hprod]

end AdmissibleEuler

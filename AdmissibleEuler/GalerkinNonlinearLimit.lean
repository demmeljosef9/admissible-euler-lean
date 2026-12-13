module

public import AdmissibleEuler.MatrixMomentLimit
public import AdmissibleEuler.MomentTimeIntegrals
public import AdmissibleEuler.WeightedKernelTest
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Passage from the actual Galerkin quadratic term to the same moments

Bounded continuous exponentially weighted tests identify the limit of each
positive directional pairing along the already supplied common Galerkin
indices. The actual density formula and Fubini identify the approximating
integrals; the exact conditional-kernel reconstruction identifies the
limits. The time weight cancels on the source half-line.

Symmetric one-quarter polarization then gives every signed matrix entry.
All spatial and temporal integrability is established before distributing
the integrals over those combinations or the finite matrix contraction.
The final test is the original spatial derivative, including time zero.
No spatial absolute continuity or matrix positivity is required of the
limiting moment, and no new subsequence is selected.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace ProbabilityTheory MeasureTheory

private theorem integral_quarter_combination
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A B C D : X → ℝ) (hA : Integrable A μ) (hB : Integrable B μ)
    (hC : Integrable C μ) (hD : Integrable D μ) :
    (∫ x, (1 / 4 : ℝ) * (A x + B x - 2 * C x - 2 * D x) ∂μ) =
      (1 / 4 : ℝ) * ((∫ x, A x ∂μ) + (∫ x, B x ∂μ) -
        2 * (∫ x, C x ∂μ) - 2 * (∫ x, D x ∂μ)) := by
  have hAB : Integrable (fun x => A x + B x) μ := hA.add hB
  have hABC : Integrable (fun x => A x + B x - 2 * C x) μ :=
    hAB.sub (hC.const_mul 2)
  rw [integral_const_mul,
    integral_sub hABC (hD.const_mul 2),
    integral_sub hAB (hC.const_mul 2), integral_add hA hB]
  simp only [integral_const_mul]

private theorem directional_test_integrable {d : ℕ} (u : VelocityL2 d)
    (a : SpatialVector d) (b : C(Torus d, ℝ)) :
    Integrable (fun x => b x * (inner ℝ a (u x)) ^ 2) (torusVolume d) := by
  have hm := MemLp.const_inner (𝕜 := ℝ) a (Lp.memLp u)
  have hi : Integrable (fun x => (inner ℝ a (u x)) ^ 2) (torusVolume d) := by
    simpa only [Pi.mul_def, pow_two] using hm.integrable_mul hm
  exact continuousTest_mul_density_integrable hi b

private theorem coordinate_pairing_polarization {d : ℕ} (u : VelocityL2 d)
    (b : C(Torus d, ℝ)) (i j : Fin d) :
    (∫ x, b x * (u x i * u x j) ∂torusVolume d) =
      (1 / 4 : ℝ) *
        ((∫ x, b x * (inner ℝ (spatialPolarizationDirection (Sum.inr (i, j))) (u x)) ^ 2
            ∂torusVolume d) +
          (∫ x, b x * (inner ℝ (spatialPolarizationDirection (Sum.inr (j, i))) (u x)) ^ 2
            ∂torusVolume d) -
          2 * (∫ x, b x * (inner ℝ (spatialPolarizationDirection (Sum.inl i)) (u x)) ^ 2
            ∂torusVolume d) -
          2 * (∫ x, b x * (inner ℝ (spatialPolarizationDirection (Sum.inl j)) (u x)) ^ 2
            ∂torusVolume d)) := by
  let q : MatrixPolarizationIndex d → Torus d → ℝ :=
    fun k x => b x * (inner ℝ (spatialPolarizationDirection k) (u x)) ^ 2
  have hq (k : MatrixPolarizationIndex d) : Integrable (q k) (torusVolume d) :=
    directional_test_integrable u (spatialPolarizationDirection k) b
  have hpoint (x : Torus d) : b x * (u x i * u x j) =
      (1 / 4 : ℝ) * (q (Sum.inr (i, j)) x + q (Sum.inr (j, i)) x -
        2 * q (Sum.inl i) x - 2 * q (Sum.inl j) x) := by
    have hsingle (k : Fin d) : inner ℝ (EuclideanSpace.single k 1) (u x) = u x k := by
      simp [EuclideanSpace.inner_single_left]
    simp only [q, spatialPolarizationDirection, inner_add_left, hsingle]
    ring
  calc
    _ = ∫ x, (1 / 4 : ℝ) * (q (Sum.inr (i, j)) x + q (Sum.inr (j, i)) x -
        2 * q (Sum.inl i) x - 2 * q (Sum.inl j) x) ∂torusVolume d :=
      integral_congr_ae (Eventually.of_forall hpoint)
    _ = _ := integral_quarter_combination _ _ _ _
      (hq (Sum.inr (i, j))) (hq (Sum.inr (j, i))) (hq (Sum.inl i)) (hq (Sum.inl j))

private theorem signed_pairing_sub {d : ℕ}
    (σ τ : SignedMeasure (Torus d)) (b : C(Torus d, ℝ)) :
    signedMeasurePairing (σ - τ) b = signedMeasurePairing σ b - signedMeasurePairing τ b := by
  exact VectorMeasure.integral_sub_vectorMeasure
    (continuousTest_signedMeasure_integrable σ b)
    (continuousTest_signedMeasure_integrable τ b)

private theorem limit_entry_pairing_polarization {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0)
    (t : ℝ) (i j : Fin d) (b : C(Torus d, ℝ)) :
    signedMeasurePairing (limitMatrixMoment ν E t i j) b =
      (1 / 4 : ℝ) *
        ((∫ x, b x ∂limitPolarizationKernel ν E (Sum.inr (i, j)) t) +
          (∫ x, b x ∂limitPolarizationKernel ν E (Sum.inr (j, i)) t) -
          2 * (∫ x, b x ∂limitPolarizationKernel ν E (Sum.inl i) t) -
          2 * (∫ x, b x ∂limitPolarizationKernel ν E (Sum.inl j) t)) := by
  simp only [limitMatrixMoment, signedMeasurePairing_smul_measure,
    signed_pairing_sub, signedMeasurePairing_add_measure,
    signedMeasurePairing_toSignedMeasure]

private theorem galerkin_directional_time_pairing (d N : ℕ) (u₀ : SolenoidalL2 d)
    (a : SpatialVector d) (b : C(ℝ, C(Torus d, ℝ)))
    (g : BoundedContinuousFunction (ℝ × Torus d) ℝ)
    (hg : ∀ t, 0 ≤ t → ∀ x, g (t, x) = Real.exp t * b t x) :
    IntegrableOn (fun t => ∫ x, b t x *
      (inner ℝ a ((galerkinVelocity d N u₀ t : VelocityL2 d) x)) ^ 2 ∂torusVolume d)
      (Ici (0 : ℝ)) ∧
    (∫ p, g p ∂(galerkinDirectionalMoment d N u₀ a : Measure (ℝ × Torus d))) =
      ∫ t in Ici (0 : ℝ), ∫ x, b t x *
        (inner ℝ a ((galerkinVelocity d N u₀ t : VelocityL2 d) x)) ^ 2 ∂torusVolume d := by
  let μ : Measure (ℝ × Torus d) := weightedTimeVolume.prod (torusVolume d)
  let q : ℝ × Torus d → ℝ :=
    fun p => (inner ℝ a (galerkinField d N u₀ p.1 p.2)) ^ 2
  have hq0 (p : ℝ × Torus d) : 0 ≤ q p :=
    sq_nonneg (inner ℝ a (galerkinField d N u₀ p.1 p.2))
  have hq : Integrable q μ :=
    weightedDirectional_square_integrable
      (fun t => (galerkinVelocity d N u₀ t : VelocityL2 d))
      (fun p => galerkinField d N u₀ p.1 p.2)
      ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
      (galerkinField_joint_continuous d N u₀).aestronglyMeasurable
      (Eventually.of_forall fun t => galerkinField_coeFn_ae d N u₀ t)
      (Eventually.of_forall fun t => galerkinVelocity_energy_le d N u₀ t) a
  have hprod : Integrable (fun p => g p * q p) μ :=
    hq.bdd_mul g.continuous.aestronglyMeasurable
      (Eventually.of_forall fun p => g.norm_coe_le_norm p)
  have hI : Integrable
      (fun t => ∫ x, g (t, x) * q (t, x) ∂torusVolume d) weightedTimeVolume :=
    hprod.integral_prod_left
  have hweight (t : ℝ) : timeWeight t * Real.exp t = 1 := by
    rw [timeWeight, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hcancel (t : ℝ) (ht : 0 ≤ t) :
      timeWeight t * (∫ x, g (t, x) * q (t, x) ∂torusVolume d) =
        ∫ x, b t x * (inner ℝ a ((galerkinVelocity d N u₀ t : VelocityL2 d) x)) ^ 2
          ∂torusVolume d := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [galerkinField_coeFn_ae d N u₀ t] with x hx
    dsimp only [q]
    rw [hg t ht x, hx]
    calc
      _ = (timeWeight t * Real.exp t) *
          (b t x * (inner ℝ a ((galerkinVelocity d N u₀ t : VelocityL2 d) x)) ^ 2) := by
        ring
      _ = _ := by rw [hweight, one_mul]
  have hunweighted : IntegrableOn (fun t => ∫ x, b t x *
      (inner ℝ a ((galerkinVelocity d N u₀ t : VelocityL2 d) x)) ^ 2 ∂torusVolume d)
      (Ici (0 : ℝ)) :=
    ((integrable_weightedTimeVolume_iff _).mp hI).congr_fun
      (fun t ht => hcancel t ht) measurableSet_Ici
  refine ⟨hunweighted, ?_⟩
  have hdensity : Measurable (fun p => ENNReal.ofReal (q p)) :=
    ((continuous_const.inner (galerkinField_joint_continuous d N u₀)).pow 2).measurable.ennreal_ofReal
  have hmeasure :
      (∫ p, g p ∂(galerkinDirectionalMoment d N u₀ a : Measure (ℝ × Torus d))) =
        ∫ p, g p * q p ∂μ := by
    change (∫ p, g p ∂μ.withDensity (fun p => ENNReal.ofReal (q p))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hdensity
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with p
    change (ENNReal.ofReal (q p)).toReal * g p = g p * q p
    rw [ENNReal.toReal_ofReal (hq0 p)]
    exact mul_comm _ _
  calc
    _ = ∫ p, g p * q p ∂μ := hmeasure
    _ = ∫ t, ∫ x, g (t, x) * q (t, x) ∂torusVolume d ∂weightedTimeVolume :=
      integral_prod _ hprod
    _ = ∫ t in Ici (0 : ℝ),
        timeWeight t * (∫ x, g (t, x) * q (t, x) ∂torusVolume d) :=
      integral_weightedTimeVolume _
    _ = _ := setIntegral_congr_fun measurableSet_Ici (fun t ht => hcancel t ht)

private theorem directional_pairing_limit {d : ℕ}
    (u₀ : SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hlim : ∀ k, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection k)) atTop (𝓝 (ν k)))
    (b : C(ℝ, C(Torus d, ℝ))) (T : ℝ) (hT : 0 ≤ T)
    (hzero : ∀ t, T ≤ t → ∀ x, b t x = 0) (k : MatrixPolarizationIndex d) :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    (∀ n, IntegrableOn (fun t => ∫ x, b t x *
      (inner ℝ (spatialPolarizationDirection k)
        ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x)) ^ 2 ∂torusVolume d)
      (Ici (0 : ℝ))) ∧
    IntegrableOn (fun t => ∫ x, b t x ∂limitPolarizationKernel ν E k t)
      (Ici (0 : ℝ)) ∧
    Tendsto (fun n => ∫ t in Ici (0 : ℝ), ∫ x, b t x *
      (inner ℝ (spatialPolarizationDirection k)
        ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x)) ^ 2 ∂torusVolume d)
      atTop (𝓝 (∫ t in Ici (0 : ℝ), ∫ x, b t x ∂limitPolarizationKernel ν E k t)) := by
  dsimp only
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  obtain ⟨g, hg⟩ := exists_boundedContinuous_weighted_test
    (fun p : ℝ × Torus d => b p.1 p.2) b.uncurry.continuous T hT hzero
  have hN (n : ℕ) := galerkin_directional_time_pairing d (η n) u₀
    (spatialPolarizationDirection k) b g hg
  have hdis : weightedTimeVolume ⊗ₘ limitPolarizationKernel ν E k =
      (ν k : Measure (ℝ × Torus d)) :=
    (polarizationLimit_disintegration u₀ η ν hlim).2.2.1 k
  have htarget : IntegrableOn (fun t => ∫ x, b t x ∂limitPolarizationKernel ν E k t)
      (Ici (0 : ℝ)) :=
    integrable_weightedKernel_test (limitPolarizationKernel ν E k) g
      (fun p => b p.1 p.2) hg
  have htargetEq : (∫ p, g p ∂(ν k : Measure (ℝ × Torus d))) =
      ∫ t in Ici (0 : ℝ), ∫ x, b t x ∂limitPolarizationKernel ν E k t := by
    rw [← hdis]
    exact integral_weightedKernel_test (limitPolarizationKernel ν E k) g
      (fun p => b p.1 p.2) hg
  refine ⟨fun n => (hN n).1, htarget, ?_⟩
  have hN_eq (n : ℕ) := (hN n).2
  have hconv := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hlim k)) g
  simpa only [hN_eq, htargetEq] using hconv

private theorem matrix_entry_pairing_limit {d : ℕ}
    (u₀ : SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hlim : ∀ k, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection k)) atTop (𝓝 (ν k)))
    (b : C(ℝ, C(Torus d, ℝ))) (T : ℝ) (hT : 0 ≤ T)
    (hzero : ∀ t, T ≤ t → ∀ x, b t x = 0) (i j : Fin d) :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    (∀ n, IntegrableOn (fun t => ∫ x, b t x *
      (((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x) i *
        ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x) j) ∂torusVolume d)
      (Ici (0 : ℝ))) ∧
    IntegrableOn (fun t => signedMeasurePairing (limitMatrixMoment ν E t i j) (b t))
      (Ici (0 : ℝ)) ∧
    Tendsto (fun n => ∫ t in Ici (0 : ℝ), ∫ x, b t x *
      (((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x) i *
        ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x) j) ∂torusVolume d)
      atTop (𝓝 (∫ t in Ici (0 : ℝ),
        signedMeasurePairing (limitMatrixMoment ν E t i j) (b t))) := by
  dsimp only
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  let P : ℕ → MatrixPolarizationIndex d → ℝ → ℝ := fun n k t =>
    ∫ x, b t x * (inner ℝ (spatialPolarizationDirection k)
      ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x)) ^ 2 ∂torusVolume d
  let Q : MatrixPolarizationIndex d → ℝ → ℝ := fun k t =>
    ∫ x, b t x ∂limitPolarizationKernel ν E k t
  have hdir (k : MatrixPolarizationIndex d) :=
    directional_pairing_limit u₀ η ν hlim b T hT hzero k
  have hP (n : ℕ) (k : MatrixPolarizationIndex d) :
      IntegrableOn (P n k) (Ici (0 : ℝ)) := (hdir k).1 n
  have hQ (k : MatrixPolarizationIndex d) :
      IntegrableOn (Q k) (Ici (0 : ℝ)) := (hdir k).2.1
  have hconv (k : MatrixPolarizationIndex d) :
      Tendsto (fun n => ∫ t in Ici (0 : ℝ), P n k t) atTop
        (𝓝 (∫ t in Ici (0 : ℝ), Q k t)) := (hdir k).2.2
  have hNformula (n : ℕ) (t : ℝ) :
      (∫ x, b t x *
        (((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x) i *
          ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x) j) ∂torusVolume d) =
        (1 / 4 : ℝ) * (P n (Sum.inr (i, j)) t + P n (Sum.inr (j, i)) t -
          2 * P n (Sum.inl i) t - 2 * P n (Sum.inl j) t) :=
    coordinate_pairing_polarization (galerkinVelocity d (η n) u₀ t : VelocityL2 d) (b t) i j
  have hVformula (t : ℝ) :
      signedMeasurePairing (limitMatrixMoment ν E t i j) (b t) =
        (1 / 4 : ℝ) * (Q (Sum.inr (i, j)) t + Q (Sum.inr (j, i)) t -
          2 * Q (Sum.inl i) t - 2 * Q (Sum.inl j) t) :=
    limit_entry_pairing_polarization ν E t i j (b t)
  have hNint (n : ℕ) : IntegrableOn (fun t => ∫ x, b t x *
      (((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x) i *
        ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x) j) ∂torusVolume d)
      (Ici (0 : ℝ)) := by
    have hsum := (hP n (Sum.inr (i, j))).add (hP n (Sum.inr (j, i)))
    have hsub := hsum.sub ((hP n (Sum.inl i)).const_mul 2)
    have h := hsub.sub ((hP n (Sum.inl j)).const_mul 2)
    exact (h.const_mul (1 / 4 : ℝ)).congr
      (Eventually.of_forall fun t => (hNformula n t).symm)
  have hVint : IntegrableOn
      (fun t => signedMeasurePairing (limitMatrixMoment ν E t i j) (b t))
      (Ici (0 : ℝ)) := by
    have hsum := (hQ (Sum.inr (i, j))).add (hQ (Sum.inr (j, i)))
    have hsub := hsum.sub ((hQ (Sum.inl i)).const_mul 2)
    have h := hsub.sub ((hQ (Sum.inl j)).const_mul 2)
    exact (h.const_mul (1 / 4 : ℝ)).congr
      (Eventually.of_forall fun t => (hVformula t).symm)
  have hNintegral (n : ℕ) :
      (∫ t in Ici (0 : ℝ), ∫ x, b t x *
        (((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x) i *
          ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x) j) ∂torusVolume d) =
        (1 / 4 : ℝ) *
          ((∫ t in Ici (0 : ℝ), P n (Sum.inr (i, j)) t) +
            (∫ t in Ici (0 : ℝ), P n (Sum.inr (j, i)) t) -
            2 * (∫ t in Ici (0 : ℝ), P n (Sum.inl i) t) -
            2 * (∫ t in Ici (0 : ℝ), P n (Sum.inl j) t)) := by
    simp_rw [hNformula n]
    exact integral_quarter_combination _ _ _ _
      (hP n (Sum.inr (i, j))) (hP n (Sum.inr (j, i)))
      (hP n (Sum.inl i)) (hP n (Sum.inl j))
  have hVintegral :
      (∫ t in Ici (0 : ℝ), signedMeasurePairing (limitMatrixMoment ν E t i j) (b t)) =
        (1 / 4 : ℝ) *
          ((∫ t in Ici (0 : ℝ), Q (Sum.inr (i, j)) t) +
            (∫ t in Ici (0 : ℝ), Q (Sum.inr (j, i)) t) -
            2 * (∫ t in Ici (0 : ℝ), Q (Sum.inl i) t) -
            2 * (∫ t in Ici (0 : ℝ), Q (Sum.inl j) t)) := by
    simp_rw [hVformula]
    exact integral_quarter_combination _ _ _ _
      (hQ (Sum.inr (i, j))) (hQ (Sum.inr (j, i)))
      (hQ (Sum.inl i)) (hQ (Sum.inl j))
  refine ⟨hNint, hVint, ?_⟩
  have hsum := (hconv (Sum.inr (i, j))).add (hconv (Sum.inr (j, i)))
  have hsub := hsum.sub ((hconv (Sum.inl i)).const_mul 2)
  have h := (hsub.sub ((hconv (Sum.inl j)).const_mul 2)).const_mul (1 / 4 : ℝ)
  rw [← hVintegral] at h
  simpa only [hNintegral] using h

private theorem nonlinear_pairing_limit {d : ℕ}
    (u₀ : SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hlim : ∀ k, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection k)) atTop (𝓝 (ν k)))
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    IntegrableOn (fun t => matrixMeasurePairing (limitMatrixMoment ν E t)
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))))
      (Ici (0 : ℝ)) ∧
    Tendsto (fun n => ∫ t in Ici (0 : ℝ), ∫ x : Torus d,
      inner ℝ ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x)
        (spatialDerivative (φ t) x ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x))
        ∂torusVolume d)
      atTop (𝓝 (∫ t in Ici (0 : ℝ), matrixMeasurePairing (limitMatrixMoment ν E t)
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))))) := by
  dsimp only
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  let b : Fin d → Fin d → C(ℝ, C(Torus d, ℝ)) := fun i j =>
    ⟨fun t => operatorTestField (spatialDerivative (φ t))
      (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)) i j,
      spatialDerivative_testField_time_continuous φ hφ.1 i j⟩
  obtain ⟨T, hT, hzero⟩ := hφ.2.spatialDerivative
  have hcut (i j : Fin d) : ∀ t, T ≤ t → ∀ x, b i j t x = 0 := by
    intro t ht x
    change operatorTestField (spatialDerivative (φ t))
      (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)) i j x = 0
    have hz : spatialDerivative (φ t) x = 0 := hzero t ht x
    rw [operatorTestField_apply, hz]
    simp
  let P : ℕ → Fin d → Fin d → ℝ → ℝ := fun n i j t =>
    ∫ x, b i j t x *
      (((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x) i *
        ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x) j) ∂torusVolume d
  let Q : Fin d → Fin d → ℝ → ℝ := fun i j t =>
    signedMeasurePairing (limitMatrixMoment ν E t i j) (b i j t)
  have hentry (i j : Fin d) :=
    matrix_entry_pairing_limit u₀ η ν hlim (b i j) T hT.le (hcut i j) i j
  have hP (n : ℕ) (i j : Fin d) : IntegrableOn (P n i j) (Ici (0 : ℝ)) :=
    (hentry i j).1 n
  have hQ (i j : Fin d) : IntegrableOn (Q i j) (Ici (0 : ℝ)) :=
    (hentry i j).2.1
  have hconv (i j : Fin d) :
      Tendsto (fun n => ∫ t in Ici (0 : ℝ), P n i j t) atTop
        (𝓝 (∫ t in Ici (0 : ℝ), Q i j t)) := (hentry i j).2.2
  have hspatial (n : ℕ) (t : ℝ) :
      (∫ x : Torus d,
        inner ℝ ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x)
          (spatialDerivative (φ t) x ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x))
          ∂torusVolume d) = ∑ i : Fin d, ∑ j : Fin d, P n i j t := by
    calc
      _ = matrixMeasurePairing (velocityMoment (galerkinVelocity d (η n) u₀ t : VelocityL2 d))
          (operatorTestField (spatialDerivative (φ t))
            (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))) :=
        (matrixMeasurePairing_velocityMoment (galerkinVelocity d (η n) u₀ t : VelocityL2 d)
          (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))).symm
      _ = _ := by
        unfold matrixMeasurePairing
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact signedMeasurePairing_withDensity
          (velocity_component_mul_integrable (galerkinVelocity d (η n) u₀ t : VelocityL2 d) i j)
          (b i j t)
  have hmoment (t : ℝ) :
      matrixMeasurePairing (limitMatrixMoment ν E t)
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))) =
        ∑ i : Fin d, ∑ j : Fin d, Q i j t := rfl
  have htarget : IntegrableOn (fun t => matrixMeasurePairing (limitMatrixMoment ν E t)
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))))
      (Ici (0 : ℝ)) := by
    simp_rw [hmoment]
    exact integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hQ i j
  have hNintegral (n : ℕ) :
      (∫ t in Ici (0 : ℝ), ∫ x : Torus d,
        inner ℝ ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x)
          (spatialDerivative (φ t) x ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x))
          ∂torusVolume d) =
        ∑ i : Fin d, ∑ j : Fin d, ∫ t in Ici (0 : ℝ), P n i j t := by
    simp_rw [hspatial n]
    rw [integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hP n i j))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum Finset.univ (fun j _ => hP n i j)
  have hVintegral :
      (∫ t in Ici (0 : ℝ), matrixMeasurePairing (limitMatrixMoment ν E t)
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t)))) =
        ∑ i : Fin d, ∑ j : Fin d, ∫ t in Ici (0 : ℝ), Q i j t := by
    simp_rw [hmoment]
    rw [integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hQ i j))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum Finset.univ (fun j _ => hQ i j)
  refine ⟨htarget, ?_⟩
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hconv i j
  rw [← hVintegral] at h
  simpa only [hNintegral] using h

/-- The actual reconstructed moment has an integrable source nonlinear
test pairing. This is obtained directly from its finite conditional
polarization kernels, with no positive-defect premise. -/
theorem limitMatrixMoment_spatialDerivative_time_integrable {d : ℕ}
    (u₀ : SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hlim : ∀ k, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection k)) atTop (𝓝 (ν k)))
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    IntegrableOn (fun t => matrixMeasurePairing (limitMatrixMoment ν E t)
      (operatorTestField (spatialDerivative (φ t))
        (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))))
      (Ici (0 : ℝ)) :=
  (nonlinear_pairing_limit u₀ η ν hlim φ hφ).1

/-- The genuine quadratic Galerkin term converges to the signed-moment
contraction for the same common index map and polarization limits, tested
against the original source spatial derivative. All time integrals are
unweighted and include the source endpoint zero. -/
theorem galerkin_nonlinear_pairing_tendsto {d : ℕ}
    (u₀ : SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hlim : ∀ k, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection k)) atTop (𝓝 (ν k)))
    (φ : ℝ → Torus d → SpatialVector d) (hφ : IsSmoothVectorTest φ) :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    Tendsto (fun n => ∫ t in Ici (0 : ℝ), ∫ x : Torus d,
      inner ℝ ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x)
        (spatialDerivative (φ t) x ((galerkinVelocity d (η n) u₀ t : VelocityL2 d) x))
        ∂torusVolume d)
      atTop (𝓝 (∫ t in Ici (0 : ℝ), matrixMeasurePairing (limitMatrixMoment ν E t)
        (operatorTestField (spatialDerivative (φ t))
          (spatialDerivative_continuous (φ t) (hφ.1.contDiff_space t))))) :=
  (nonlinear_pairing_limit u₀ η ν hlim φ hφ).2

end AdmissibleEuler

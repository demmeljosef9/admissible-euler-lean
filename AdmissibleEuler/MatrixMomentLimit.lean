module

public import AdmissibleEuler.MomentDisintegration
public import AdmissibleEuler.MeasureDensityPairing
public import AdmissibleEuler.SubsolutionBlend
public import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A genuine signed matrix family from the common moment limits

Every entry is reconstructed from the same finite positive conditional
measures by symmetric polarization. The explicit symmetrization makes
the matrix symmetric at every time. Its continuous-test pairings are
measurable because they are finite linear combinations of genuine kernel
integrals on the compact torus.

The pair direction `e_i + e_i` has exactly four times the coordinate
measure before extraction. Weak convergence preserves this identity, and
uniqueness of finite-kernel disintegration transports it to one a.e.
identity of full spatial measures. Together with the already established
diagonal sum, this gives the source's exact half-trace ceiling.

All moment measures may have singular spatial parts. The construction
uses the source exponential time measure and then its proved equivalence
of null sets with Lebesgue measure on the nonnegative half-line.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory MeasureTheory

/-- Doubling a genuine Euclidean direction multiplies its actual
positive space-time moment measure by four. -/
theorem weightedDirectionalMeasure_double {d : ℕ}
    (f : ℝ × Torus d → SpatialVector d) (a : SpatialVector d) :
    weightedDirectionalMeasure f (a + a) = (4 : ℝ≥0) • weightedDirectionalMeasure f a := by
  have hdensity :
      (fun p : ℝ × Torus d => ENNReal.ofReal ((inner ℝ (a + a) (f p)) ^ 2)) =
        (4 : ℝ≥0∞) • (fun p => ENNReal.ofReal ((inner ℝ a (f p)) ^ 2)) := by
    funext p
    simp only [inner_add_left, Pi.smul_apply, smul_eq_mul]
    rw [show (inner ℝ a (f p) + inner ℝ a (f p)) ^ 2 =
      4 * (inner ℝ a (f p)) ^ 2 by ring, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [weightedDirectionalMeasure, hdensity,
    withDensity_smul' (4 : ℝ≥0∞) _ (by norm_num)]
  rfl

/-- Symmetric polarization of the same conditional moment family. Its
coefficients are real scalars multiplying actual finite signed measures.
-/
def limitMatrixMoment {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0)
    (t : ℝ) : MatrixSignedMeasure d :=
  fun i j => (1 / 4 : ℝ) •
    ((limitPolarizationKernel ν E (Sum.inr (i, j)) t).toSignedMeasure +
      (limitPolarizationKernel ν E (Sum.inr (j, i)) t).toSignedMeasure -
      (2 : ℝ) • (limitPolarizationKernel ν E (Sum.inl i) t).toSignedMeasure -
      (2 : ℝ) • (limitPolarizationKernel ν E (Sum.inl j) t).toSignedMeasure)

/-- Symmetry holds at every time, including exceptional times for the
disintegration identities. -/
theorem limitMatrixMoment_symmetric {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0)
    (t : ℝ) (i j : Fin d) :
    limitMatrixMoment ν E t i j = limitMatrixMoment ν E t j i := by
  unfold limitMatrixMoment
  congr 1
  abel

private theorem signedMeasurePairing_sub_measure {d : ℕ}
    (σ τ : SignedMeasure (Torus d)) (f : C(Torus d, ℝ)) :
    signedMeasurePairing (σ - τ) f = signedMeasurePairing σ f - signedMeasurePairing τ f := by
  exact VectorMeasure.integral_sub_vectorMeasure
    (continuousTest_signedMeasure_integrable σ f)
    (continuousTest_signedMeasure_integrable τ f)

/-- Each actual continuous-test pairing of the reconstructed moment
entry is measurable on the whole real time line. The finite positive
kernel integrals agree with their signed-measure pairings. -/
theorem limitMatrixMoment_pairing_measurable {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0)
    (i j : Fin d) (f : C(Torus d, ℝ)) :
    Measurable (fun t => signedMeasurePairing (limitMatrixMoment ν E t i j) f) := by
  let I : MatrixPolarizationIndex d → ℝ → ℝ :=
    fun k t => ∫ x : Torus d, f x ∂limitPolarizationKernel ν E k t
  have hI (k : MatrixPolarizationIndex d) : Measurable (I k) :=
    f.continuous.stronglyMeasurable.integral_kernel.measurable
  have hformula (t : ℝ) :
      signedMeasurePairing (limitMatrixMoment ν E t i j) f =
        (1 / 4 : ℝ) * (I (Sum.inr (i, j)) t + I (Sum.inr (j, i)) t -
          2 * I (Sum.inl i) t - 2 * I (Sum.inl j) t) := by
    simp only [limitMatrixMoment, signedMeasurePairing_smul_measure,
      signedMeasurePairing_sub_measure, signedMeasurePairing_add_measure,
      signedMeasurePairing_toSignedMeasure, I]
  simp_rw [hformula]
  have hsum := ((hI (Sum.inr (i, j))).add (hI (Sum.inr (j, i)))).sub
    ((hI (Sum.inl i)).const_mul 2)
  exact (hsum.sub ((hI (Sum.inl j)).const_mul 2)).const_mul (1 / 4)

/-- The source weak-measurability condition follows for the same actual
matrix of finite signed measures, without a separate measurability premise.
-/
theorem limitMatrixMoment_weaklyMeasurable {d : ℕ}
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d)) (E : ℝ≥0) :
    IsWeaklyMeasurableMoment (limitMatrixMoment ν E) :=
  fun i j f => (limitMatrixMoment_pairing_measurable ν E i j f).aemeasurable

private theorem kernel_ae_eq_four {d : ℕ}
    (κ η : Kernel ℝ (Torus d)) [IsFiniteKernel κ] [IsFiniteKernel η]
    (h : weightedTimeVolume ⊗ₘ κ = (4 : ℝ≥0) • (weightedTimeVolume ⊗ₘ η)) :
    ∀ᵐ t ∂weightedTimeVolume, κ t = (4 : ℝ≥0) • η t := by
  let ξ : Kernel ℝ (Torus d) := η.withDensity (fun _ _ => (4 : ℝ≥0∞))
  letI : IsFiniteKernel ξ := Kernel.isFiniteKernel_withDensity_of_bounded η
    (B := (4 : ℝ≥0∞)) (by norm_num) (fun _ _ => le_rfl)
  have hξ : weightedTimeVolume ⊗ₘ ξ = (4 : ℝ≥0) • (weightedTimeVolume ⊗ₘ η) := by
    calc
      weightedTimeVolume ⊗ₘ ξ =
          (weightedTimeVolume ⊗ₘ η).withDensity (fun _ => (4 : ℝ≥0∞)) :=
        Measure.compProd_withDensity measurable_const
      _ = (4 : ℝ≥0) • (weightedTimeVolume ⊗ₘ η) := by
        rw [withDensity_const]
        simpa only [ENNReal.coe_ofNat] using
          (Measure.coe_nnreal_smul (4 : ℝ≥0) (weightedTimeVolume ⊗ₘ η))
  have hae := Kernel.ae_eq_of_compProd_eq (h.trans hξ.symm)
  filter_upwards [hae] with t ht
  calc
    κ t = ξ t := ht
    _ = (4 : ℝ≥0) • η t := by
      dsimp only [ξ]
      rw [Kernel.withDensity_apply (f := fun _ _ => (4 : ℝ≥0∞)) η measurable_const,
        withDensity_const]
      simpa only [ENNReal.coe_ofNat] using (Measure.coe_nnreal_smul (4 : ℝ≥0) (η t))

section CommonLimit

variable {d : ℕ} (u₀ : SolenoidalL2 d) (η : ℕ → ℕ)
    (ν : MatrixPolarizationIndex d → FiniteMeasure (ℝ × Torus d))
    (hlim : ∀ i, Tendsto (fun n => galerkinDirectionalMoment d (η n) u₀
      (spatialPolarizationDirection i)) atTop (𝓝 (ν i)))

include hlim

/-- The diagonal pair-direction identity survives in the same common
family of genuine weak finite-measure limits. -/
theorem polarizationLimit_pair_diagonal (i : Fin d) :
    ν (Sum.inr (i, i)) = (4 : ℝ≥0) • ν (Sum.inl i) := by
  have hseq (n : ℕ) :
      galerkinDirectionalMoment d (η n) u₀ (spatialPolarizationDirection (Sum.inr (i, i))) =
        (4 : ℝ≥0) •
          galerkinDirectionalMoment d (η n) u₀ (spatialPolarizationDirection (Sum.inl i)) := by
    apply FiniteMeasure.toMeasure_injective
    change weightedDirectionalMeasure (fun p => galerkinField d (η n) u₀ p.1 p.2)
      (EuclideanSpace.single i 1 + EuclideanSpace.single i 1) =
        (4 : ℝ≥0) • weightedDirectionalMeasure
          (fun p => galerkinField d (η n) u₀ p.1 p.2) (EuclideanSpace.single i 1)
    exact weightedDirectionalMeasure_double _ _
  have hscaled := (hlim (Sum.inl i)).const_smul (4 : ℝ≥0)
  have hpair := hlim (Sum.inr (i, i))
  simp_rw [hseq] at hpair
  exact tendsto_nhds_unique hpair hscaled

/-- The preserved diagonal identity becomes an a.e. equality of full
conditional spatial measures, rather than a family of setwise null sets.
-/
theorem limitPolarizationKernel_pair_diagonal_ae (i : Fin d) :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    ∀ᵐ t ∂weightedTimeVolume,
      limitPolarizationKernel ν E (Sum.inr (i, i)) t =
        (4 : ℝ≥0) • limitPolarizationKernel ν E (Sum.inl i) t := by
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  have hdis := (polarizationLimit_disintegration u₀ η ν hlim).2.2.1
  apply kernel_ae_eq_four
  calc
    weightedTimeVolume ⊗ₘ limitPolarizationKernel ν E (Sum.inr (i, i)) =
        (ν (Sum.inr (i, i)) : Measure (ℝ × Torus d)) := hdis _
    _ = (4 : ℝ≥0) • (ν (Sum.inl i) : Measure (ℝ × Torus d)) := by
      rw [polarizationLimit_pair_diagonal u₀ η ν hlim i, FiniteMeasure.toMeasure_smul]
    _ = (4 : ℝ≥0) • (weightedTimeVolume ⊗ₘ limitPolarizationKernel ν E (Sum.inl i)) :=
      congrArg (fun μ : Measure (ℝ × Torus d) => (4 : ℝ≥0) • μ) (hdis (Sum.inl i)).symm

/-- Each diagonal entry of the reconstructed signed matrix is the
corresponding positive conditional coordinate measure almost everywhere.
-/
theorem limitMatrixMoment_diagonal_ae (i : Fin d) :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    ∀ᵐ t ∂weightedTimeVolume,
      limitMatrixMoment ν E t i i =
        (limitPolarizationKernel ν E (Sum.inl i) t).toSignedMeasure := by
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  filter_upwards [limitPolarizationKernel_pair_diagonal_ae u₀ η ν hlim i] with t ht
  ext s hs
  simp only [limitMatrixMoment, _root_.smul_apply, _root_.add_apply, _root_.sub_apply,
    smul_eq_mul, Measure.toSignedMeasure_apply_measurable hs]
  simp_rw [ht, measureReal_nnreal_smul_apply]
  norm_num <;> ring

/-- The actual matrix family has the manuscript's exact a.e. half-trace
ceiling with respect to Lebesgue measure on the nonnegative half-line.
The diagonal measures are summed before applying the trace bound. -/
theorem limitMatrixMoment_trace_bound :
    let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
    ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      (1 / 2 : ℝ) * (∑ i : Fin d, limitMatrixMoment ν E t i i Set.univ) ≤
        kineticEnergy (u₀ : VelocityL2 d) := by
  let E : ℝ≥0 := ⟨kineticEnergy (u₀ : VelocityL2 d), kineticEnergy_nonneg _⟩
  have hdiag : ∀ᵐ t ∂weightedTimeVolume, ∀ i : Fin d,
      limitMatrixMoment ν E t i i =
        (limitPolarizationKernel ν E (Sum.inl i) t).toSignedMeasure :=
    ae_all_iff.mpr (fun i => limitMatrixMoment_diagonal_ae u₀ η ν hlim i)
  obtain ⟨_hdis, hmass, _hdirs, _hdom, hsum⟩ :=
    polarizationLimit_disintegration u₀ η ν hlim
  apply weightedTimeVolume_ae_iff.mp
  filter_upwards [hdiag, hsum] with t ht htsum
  have htrace : (∑ i : Fin d, limitMatrixMoment ν E t i i Set.univ) =
      (limitTraceKernel ν E t).real Set.univ := by
    simp_rw [ht, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
    have hmasssum := congrArg (fun μ : Measure (Torus d) => μ Set.univ) htsum
    rw [Measure.finsetSum_apply] at hmasssum
    have hreal := congrArg ENNReal.toReal hmasssum
    rw [ENNReal.toReal_sum (fun i _ => measure_ne_top
      (limitPolarizationKernel ν E (Sum.inl i) t) Set.univ)] at hreal
    exact hreal
  have hmassreal : (limitTraceKernel ν E t).real Set.univ ≤ 2 * (E : ℝ) := by
    change (limitTraceKernel ν E t Set.univ).toReal ≤ 2 * (E : ℝ)
    calc
      _ ≤ ((2 * E : ℝ≥0) : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono ENNReal.coe_ne_top (hmass t)
      _ = 2 * (E : ℝ) := by
        rw [ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_ofNat]
  rw [htrace]
  change (1 / 2 : ℝ) * (limitTraceKernel ν E t).real Set.univ ≤ (E : ℝ)
  linarith

end CommonLimit

end AdmissibleEuler

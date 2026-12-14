module

public import AdmissibleEuler.GalerkinTestFunctions
public import AdmissibleEuler.PeriodizedWaveCrossTerm
public import AdmissibleEuler.WeightedSpace

/-!
# The actual wave energy and the source weighted Hilbert norm

The smooth velocity is embedded into the existing torus L² space, using
its actual continuous representative at every time. Its squared L² norm
is the spatial energy integral. When its support lies in nonnegative time,
the whole-real-time wave energy is exactly the source weighted norm square.

The interval versions of energy and the background cross pairing use the
same actual support. Product integrability is required and used before
Fubini; it is supplied by the actual finite-wave construction. These
identities connect the finite-wave estimates of Lemma 4 to the weighted
velocity space used in the subsequent subsolution iteration.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.WaveNormBridge

open MeasureTheory Filter Set Function

variable {d : ℕ}

/-- The existing smooth-field L² embedding has exactly the spatial
Euclidean squared-norm integral, at every real time. -/
theorem smoothTestL2_norm_sq
    (v : ℝ → Torus d → SpatialVector d) (hv : IsSmoothSpaceTime v) (t : ℝ) :
    ‖smoothTestL2 v hv t‖ ^ 2 = ∫ y : Torus d, ‖v t y‖ ^ 2 ∂torusVolume d := by
  have hrep : (smoothTestL2 v hv t : Torus d → SpatialVector d) =ᵐ[torusVolume d] v t :=
    continuousFieldL2_coeFn_ae (v t) (timeVectorField v hv.continuous t).continuous
  calc
    _ = ∫ y : Torus d, ‖(smoothTestL2 v hv t : Torus d → SpatialVector d) y‖ ^ 2
        ∂torusVolume d := by
      simpa only [real_inner_self_eq_norm_sq] using
        (MeasureTheory.L2.inner_def (𝕜 := ℝ) (smoothTestL2 v hv t) (smoothTestL2 v hv t))
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hrep] with y hy
      rw [hy]

/-- The genuine whole-time wave energy equals its integral over any set
containing the actual time support. -/
theorem weightedEnergy_eq_integral_on_time
    (v : ℝ → Torus d → SpatialVector d)
    (hi : Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) * ‖v p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d)))
    (I : Set ℝ)
    (hI : tsupport (fun p : ℝ × Torus d => v p.1 p.2) ⊆ Prod.fst ⁻¹' I) :
    PeriodizedWaveEnergy.weightedEnergy v =
      ∫ t in I, ∫ y : Torus d, Real.exp (-t) * ‖v t y‖ ^ 2 ∂torusVolume d := by
  rw [PeriodizedWaveEnergy.weightedEnergy_eq_iterated hi]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hz (y : Torus d) : v t y = 0 := by
    by_contra hne
    have hm : (t, y) ∈ Function.support (fun p : ℝ × Torus d => v p.1 p.2) := hne
    exact ht (hI (subset_tsupport _ hm))
  simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, integral_zero]

/-- For an actual smooth wave supported in nonnegative time, the whole-time
wave energy is precisely the squared source weighted norm of the same L² path. -/
theorem weightedEnergy_eq_weightedNormSq
    (v : ℝ → Torus d → SpatialVector d) (hv : IsSmoothSpaceTime v)
    (hi : Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) * ‖v p.1 p.2‖ ^ 2)
      ((volume : Measure ℝ).prod (torusVolume d)))
    (hI : tsupport (fun p : ℝ × Torus d => v p.1 p.2) ⊆
      Prod.fst ⁻¹' Ici (0 : ℝ)) :
    PeriodizedWaveEnergy.weightedEnergy v = weightedNormSq (smoothTestL2 v hv) := by
  rw [weightedEnergy_eq_integral_on_time v hi (Ici (0 : ℝ)) hI]
  unfold weightedNormSq
  apply integral_congr_ae
  filter_upwards with t
  rw [smoothTestL2_norm_sq]
  exact integral_const_mul _ _

/-- The cross pairing is likewise the source interval integral once the
actual wave support is contained there. No global background regularity
is imposed; genuine integrability is the supplied analytical input. -/
theorem weightedCrossPairing_eq_integral_on_time
    (b : ℝ × Torus d → SpatialVector d) (v : ℝ → Torus d → SpatialVector d)
    (hi : Integrable (fun p : ℝ × Torus d =>
      Real.exp (-p.1) * inner ℝ (b p) (v p.1 p.2))
      ((volume : Measure ℝ).prod (torusVolume d)))
    (I : Set ℝ)
    (hI : tsupport (fun p : ℝ × Torus d => v p.1 p.2) ⊆ Prod.fst ⁻¹' I) :
    PeriodizedWaveCrossTerm.weightedCrossPairing b v =
      ∫ t in I, ∫ y : Torus d,
        Real.exp (-t) * inner ℝ (b (t, y)) (v t y) ∂torusVolume d := by
  unfold PeriodizedWaveCrossTerm.weightedCrossPairing
  rw [integral_prod _ hi]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hz (y : Torus d) : v t y = 0 := by
    by_contra hne
    have hm : (t, y) ∈ Function.support (fun p : ℝ × Torus d => v p.1 p.2) := hne
    exact ht (hI (subset_tsupport _ hm))
  simp only [hz, inner_zero_right, mul_zero, integral_zero]

end AdmissibleEuler.WaveNormBridge

module

public import AdmissibleEuler.LocalOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local oscillations with an arbitrarily small continuous pairing

The local oscillation construction admits one further test against any
vector field continuous on its closed time cylinder. Its weighted pairing
with the actual finite-wave velocity tends to zero as the common frequency
tends to infinity. Choosing that same frequency for positivity, energy gain,
the source relative cross bound, and the extra pairing bound preserves all
conclusions and constants of the local oscillation theorem.

The extra pairing is integrable on the actual product space, and the compact
time support identifies it with the displayed iterated cylinder integral.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set Function MatrixPerturbation SpaceTimeCoordinates
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The source local oscillation conclusions, with the same witnesses and
constants, together with an arbitrarily small weighted pairing against any
additional vector field continuous on the closed time cylinder. -/
theorem exists_local_oscillation_pairing_small
    (hd : 1 < d) (a c : ℝ) (ha : 0 < a) (hac : a < c)
    (w : ℝ × Torus d → SpatialVector d)
    (hw : ContinuousOn w (Icc a c ×ˢ (univ : Set (Torus d))))
    (W : ℝ × Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hW : ContinuousOn W (Icc a c ×ˢ (univ : Set (Torus d))))
    (hsym : ∀ p ∈ Icc a c ×ˢ (univ : Set (Torus d)), (W p).transpose = W p)
    (hR : ∀ p ∈ Icc a c ×ˢ (univ : Set (Torus d)),
      (reynoldsStress (fun i => w p i) (W p)).PosDef)
    (g : ℝ × Torus d → SpatialVector d)
    (hg : ContinuousOn g (Icc a c ×ˢ (univ : Set (Torus d))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : ℝ → Torus d → SpatialVector d)
      (Z : ℝ → Torus d → Matrix (Fin d) (Fin d) ℝ)
      (hz : IsSmoothSpaceTime z),
      IsSmoothSpaceTime Z ∧
      HasCompactSupport (fun p : ℝ × Torus d => z p.1 p.2) ∧
      HasCompactSupport (fun p : ℝ × Torus d => Z p.1 p.2) ∧
      tsupport (fun p : ℝ × Torus d => z p.1 p.2) ⊆ Prod.fst ⁻¹' Ioo a c ∧
      tsupport (fun p : ℝ × Torus d => Z p.1 p.2) ⊆ Prod.fst ⁻¹' Ioo a c ∧
      (∀ t y, (Z t y).transpose = Z t y) ∧
      (∀ t y, spatialDivergence (z t) y = 0) ∧
      (∀ t y, timeDerivative z t y + PeriodizedWave.matrixDivergence (Z t) y = 0) ∧
      (∀ t, (∫ y : Torus d, Matrix.trace (Z t y) ∂torusVolume d) = 0) ∧
      (∀ p ∈ Icc a c ×ˢ (univ : Set (Torus d)),
        (reynoldsStress (fun i => (w p + z p.1 p.2) i) (W p + Z p.1 p.2)).PosDef) ∧
      Integrable (fun p : ℝ × Torus d => Real.exp (-p.1) * ‖z p.1 p.2‖ ^ 2)
        ((volume : Measure ℝ).prod (torusVolume d)) ∧
      (1 / (32 * (d : ℝ))) *
        (∫ t in Icc a c, ∫ y : Torus d,
          Real.exp (-t) * Matrix.trace (reynoldsStress (fun i => w (t, y) i) (W (t, y)))
          ∂torusVolume d) ≤ weightedNormSq (smoothTestL2 z hz) ∧
      |∫ t in Icc a c, ∫ y : Torus d,
        Real.exp (-t) * inner ℝ (w (t, y)) (z t y) ∂torusVolume d| ≤
        (1 / 8 : ℝ) * weightedNormSq (smoothTestL2 z hz) ∧
      |∫ t in Icc a c, ∫ y : Torus d,
        Real.exp (-t) * inner ℝ (g (t, y)) (z t y) ∂torusVolume d| ≤ ε := by
  classical
  have hd0 : 0 < d := lt_trans Nat.zero_lt_one hd
  letI : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨π, n, k, wbar, Rbar, eigenvalue, ρ, hpart, _hHenstock, hdata,
      hlocal, _hgeom, _hdisjoint, _hcover⟩ :=
    AdaptedSpectralPartition.exists_adapted_spectral_partition hd a c hac w hw W hW hR
  obtain ⟨χ, hχ, hs, hsupport, hrange, hdisjoint, hchart, htime, _hχint, hhalf⟩ :=
    PartitionCutoffs.exists_cutoffs π hpart
  have hRbar (i : ↑π.boxes) : (Rbar i).PosDef := (hdata i).2.2.1
  have hn (i : ↑π.boxes) : ‖n i‖ = 1 := (hdata i).2.2.2.1
  have hk (i : ↑π.boxes) : ‖k i‖ = 1 := (hdata i).2.2.2.2.1
  have hnk (i : ↑π.boxes) : inner ℝ (n i) (k i) = 0 := (hdata i).2.2.2.2.2.1
  have hEigenNonneg (i : ↑π.boxes) : 0 ≤ eigenvalue i := (hdata i).2.2.2.2.2.2.2.1.le
  have htrace (i : ↑π.boxes) : Matrix.trace (Rbar i) / (d : ℝ) ≤ eigenvalue i :=
    (hdata i).2.2.2.2.2.2.2.2.1
  have hρ (i : ↑π.boxes) : 0 ≤ ρ i := (hdata i).2.2.2.2.2.2.2.2.2.1.le
  have hρsq (i : ↑π.boxes) : (ρ i) ^ 2 = eigenvalue i / 2 :=
    (hdata i).2.2.2.2.2.2.2.2.2.2
  let F (p : ℝ × Torus d) : ℝ :=
    Matrix.trace (reynoldsStress (fun i => w p i) (W p))
  have hcoe : Continuous (fun ξ : SpatialVector d => (ξ : Fin d → ℝ)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).continuous
  have htraceMap : Continuous (fun p : SpatialVector d × Matrix (Fin d) (Fin d) ℝ =>
      Matrix.trace (reynoldsStress (p.1 : Fin d → ℝ) p.2)) :=
    (continuous_snd.sub
      ((hcoe.comp continuous_fst).matrix_vecMulVec (hcoe.comp continuous_fst))).matrix_trace
  have hF : ContinuousOn F (Icc a c ×ˢ (univ : Set (Torus d))) :=
    htraceMap.comp_continuousOn (hw.prodMk hW)
  have hFpos (p : ℝ × Torus d) (hp : p ∈ Icc a c ×ˢ (univ : Set (Torus d))) :
      0 < F p := (hR p hp).trace_pos
  have hcompare (i : ↑π.boxes) (p : LocalizedStress.SpaceTime d)
      (hp : p ∈ closedCell i.val) :
      (1 / 2 : ℝ) * F (p.1, torusProjection d p.2) ≤ Matrix.trace (Rbar i) :=
    (hlocal i p hp).2
  have hmass := PartitionTraceMass.cutoffMass_ge_traceIntegral hd0 π hpart F hF
    (fun i => Matrix.trace (Rbar i)) eigenvalue ρ hEigenNonneg htrace hρsq χ hχ hs
    hsupport hhalf hcompare
  have hmassPos := PartitionTraceMass.cutoffMass_pos hd0 π hpart F hF
    (fun i => Matrix.trace (Rbar i)) eigenvalue ρ hEigenNonneg htrace hρsq χ hχ hs
    hsupport hhalf hcompare hFpos
  have hclosed (i : ↑π.boxes) {p : LocalizedStress.SpaceTime d}
      (hp : p ∈ tsupport (χ i)) : p ∈ closedCell i.val := by
    rw [← (openCell_properties i.val).2.1]
    exact subset_closure (hsupport i hp)
  have hcut (i : ↑π.boxes) (p : LocalizedStress.SpaceTime d) : |χ i p| ≤ 1 := by
    rw [abs_of_nonneg (hrange i p).1]
    exact (hrange i p).2
  have hI (i : ↑π.boxes) (p : LocalizedStress.SpaceTime d)
      (hp : p ∈ tsupport (χ i)) : p.1 ∈ Icc a c :=
    ⟨(htime i p hp).1.le, (htime i p hp).2.le⟩
  have hS (i : ↑π.boxes) : PeriodizedWaveEnergy.cutoffImage (χ i) ⊆
      Icc a c ×ˢ (univ : Set (Torus d)) := by
    rintro p ⟨q, hq, rfl⟩
    exact ⟨hI i q hq, mem_univ _⟩
  have hmargin (i : ↑π.boxes) (p : ℝ × Torus d)
      (hp : p ∈ PeriodizedWaveEnergy.cutoffImage (χ i)) :
      ∀ r : ℝ, |r| ≤ ρ i → ∀ ξ : SpatialVector d,
        (1 / 4 : ℝ) * dotProduct ξ ((Rbar i).mulVec ξ) ≤
          dotProduct ξ ((reynoldsStress
            ((fun j => w p j) + velocityIncrement (fun j => n i j) r)
            (W p + momentIncrement (fun j => wbar i j) (fun j => n i j) r)).mulVec ξ) := by
    obtain ⟨q, hq, rfl⟩ := hp
    exact (hlocal i q (hclosed i hq)).1
  obtain ⟨N₀, _hN₀, hpositive⟩ :=
    FiniteWavePositivity.exists_frequency_reynolds_posDef_of_amplitude_margins
      hχ hs hchart hcut hdisjoint ρ hρ n k wbar hn hk hnk
      (Icc a c ×ˢ (univ : Set (Torus d))) hS w hw W hsym hR Rbar hRbar hmargin
  have hgainCross := FiniteWaveGain.eventually_energy_gain_and_cross_bound
    a c hac.le w hw hχ hs hI hchart hdisjoint ρ n k wbar hn hk hnk hmassPos
  have hpairLimit := FiniteWaveGain.tendsto_weightedCrossPairing_velocity
    a c hac.le g hg hχ hs hI hchart ρ n k wbar hn hk hnk
  have habs : Tendsto (fun N : ℝ =>
      |PeriodizedWaveCrossTerm.weightedCrossPairing g
        (FiniteWaveAssembly.velocity χ ρ N n k wbar)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hpairLimit.abs
  have hsmall := (tendsto_order.mp habs).2 ε hε
  obtain ⟨N, hN, ⟨hgain, hcross⟩, hsmallN⟩ :=
    ((eventually_ge_atTop N₀).and (hgainCross.and hsmall)).exists
  let z := FiniteWaveAssembly.velocity χ ρ N n k wbar
  let Z := FiniteWaveAssembly.stress χ ρ N n k wbar
  have hz : IsSmoothSpaceTime z := FiniteWaveAssembly.velocity_isSmoothSpaceTime
    hχ hs ρ N n k wbar
  have hZ : IsSmoothSpaceTime Z := FiniteWaveAssembly.stress_isSmoothSpaceTime
    hχ hs ρ N n k wbar
  have hsupports := FiniteWavePositivity.fields_tsupport_time hs (Ioo a c) htime ρ N n k wbar
  have hsupport0 : tsupport (fun p : ℝ × Torus d => z p.1 p.2) ⊆
      Prod.fst ⁻¹' Ici (0 : ℝ) := by
    intro p hp
    exact ha.le.trans (hsupports.1 hp).1.le
  have hsupportI : tsupport (fun p : ℝ × Torus d => z p.1 p.2) ⊆
      Prod.fst ⁻¹' Icc a c := by
    intro p hp
    exact ⟨(hsupports.1 hp).1.le, (hsupports.1 hp).2.le⟩
  have hi := FiniteWaveAssembly.velocity_weighted_integrable hχ hs ρ N n k wbar
  have hnorm := WaveNormBridge.weightedEnergy_eq_weightedNormSq z hz hi hsupport0
  have hcrossInt : Integrable (fun p : ℝ × Torus d =>
      Real.exp (-p.1) * inner ℝ (w p) (z p.1 p.2))
      ((volume : Measure ℝ).prod (torusVolume d)) := by
    have hsum := integrable_finsetSum Finset.univ (fun i _ =>
      PeriodizedWaveCrossTerm.velocity_weightedCross_integrable_of_continuousOn
        a c hac.le w hw (hχ i) (hs i) (hI i) (ρ i) N (n i) (k i) (wbar i))
    simpa only [z, FiniteWaveAssembly.velocity, inner_sum, Finset.mul_sum] using hsum
  have hcrossEq := WaveNormBridge.weightedCrossPairing_eq_integral_on_time
    w z hcrossInt (Icc a c) hsupportI
  have hpairInt : Integrable (fun p : ℝ × Torus d =>
      Real.exp (-p.1) * inner ℝ (g p) (z p.1 p.2))
      ((volume : Measure ℝ).prod (torusVolume d)) := by
    have hsum := integrable_finsetSum Finset.univ (fun i _ =>
      PeriodizedWaveCrossTerm.velocity_weightedCross_integrable_of_continuousOn
        a c hac.le g hg (hχ i) (hs i) (hI i) (ρ i) N (n i) (k i) (wbar i))
    simpa only [z, FiniteWaveAssembly.velocity, inner_sum, Finset.mul_sum] using hsum
  have hpairEq := WaveNormBridge.weightedCrossPairing_eq_integral_on_time
    g z hpairInt (Icc a c) hsupportI
  refine ⟨z, Z, hz, hZ,
    FiniteWaveAssembly.velocity_hasCompactSupport hs ρ N n k wbar,
    FiniteWaveAssembly.stress_hasCompactSupport hs ρ N n k wbar,
    hsupports.1, hsupports.2,
    FiniteWaveAssembly.stress_symmetric hs ρ N n k wbar,
    FiniteWaveAssembly.velocity_spatialDivergence_eq_zero hχ hs ρ N n k wbar,
    FiniteWaveAssembly.linear_momentum_eq_zero hχ hs ρ N n k wbar,
    FiniteWaveAssembly.stress_integral_trace_eq_zero hχ hs ρ N n k wbar,
    hpositive N hN, hi, ?_, ?_, ?_⟩
  · rw [← hnorm]
    calc
      _ = (1 / 4 : ℝ) * ((1 / (8 * (d : ℝ))) *
          (∫ t in Icc a c, ∫ y : Torus d, Real.exp (-t) * F (t, y) ∂torusVolume d)) := by
        dsimp only [F]
        field_simp [hdR.ne'] <;> ring
      _ ≤ (1 / 4 : ℝ) * FiniteWaveGain.cutoffMass χ ρ :=
        mul_le_mul_of_nonneg_left hmass (by norm_num)
      _ ≤ _ := hgain
  · rw [← hcrossEq, ← hnorm]
    exact hcross
  · rw [← hpairEq]
    exact hsmallN.le

end AdmissibleEuler

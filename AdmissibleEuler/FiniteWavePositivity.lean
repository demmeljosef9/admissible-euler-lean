module

public import AdmissibleEuler.FiniteWaveAssembly
public import AdmissibleEuler.PeriodizedWavePositivity
public import Mathlib.Order.Filter.Finite

/-!
# Support and strict positivity for the actual finite wave family

Both components of each actual localized wave vanish off its cutoff support.
Consequently one active cutoff, including points where its velocity happens
to vanish, identifies the same velocity and stress summands. This gives
strict positivity of the assembled Reynolds stress from the actual
single-wave positivity and the original background off all cutoffs.

The final theorem derives one threshold for every member of the finite
family from the checked amplitude-margin theorem. The cutoffs, directions,
frozen stresses and margins are fixed before that common frequency. Their
joint selection from source cuboids is a separate construction step.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.FiniteWavePositivity

open Filter Function Set MatrixPerturbation
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The actual Euclidean stress, including its material-derivative part,
has topological support inside the same cutoff as the velocity. -/
theorem euclideanStress_tsupport_subset_cutoff
    (χ : LocalizedStress.SpaceTime d → ℝ) (ρ N : ℝ) (n k w : SpatialVector d) :
    tsupport (PeriodizedWave.euclideanStress χ ρ N n k w) ⊆ tsupport χ := by
  have hsource : tsupport (WaveProfile.scalarSource χ N k w) ⊆ tsupport χ :=
    tsupport_mul_subset_left
  exact (PeriodizedWave.stress_tsupport_subset w k
    (PeriodizedWave.euclideanPotential χ ρ N n k w)).trans
      ((PeriodizedWave.potential_tsupport_subset ρ N n k
        (WaveProfile.scalarSource χ N k w)).trans hsource)

/-- On the fixed chart the actual descended stress equals its Euclidean
construction, with every other spatial translate zero. -/
theorem stress_projection_eq
    {χ : LocalizedStress.SpaceTime d → ℝ}
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ N : ℝ) (n k w : SpatialVector d) (t : ℝ) (x : SpatialVector d)
    (hx : x ∈ SpaceTimePeriodization.spatialChart (0 : SpatialVector d)) :
    PeriodizedWave.stress χ ρ N n k w t (torusProjection d x) =
      PeriodizedWave.euclideanStress χ ρ N n k w (t, x) :=
  SpaceTimePeriodization.periodize_projection_eq_of_support_in_chart
    ((subset_tsupport _).trans
      ((euclideanStress_tsupport_subset_cutoff χ ρ N n k w).trans hchart)) hx t

/-- Off the cutoff at the canonical representative, both actual torus
fields vanish. This statement does not infer stress support from velocity. -/
theorem fields_zero_off_cutoff_at_representative
    {χ : LocalizedStress.SpaceTime d → ℝ}
    (hchart : tsupport χ ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ N : ℝ) (n k w : SpatialVector d) (t : ℝ) (y : Torus d)
    (hout : (t, torusRepresentative y) ∉ tsupport χ) :
    PeriodizedWave.velocity χ ρ N n k w t y = 0 ∧
      PeriodizedWave.stress χ ρ N n k w t y = 0 := by
  have hv : PeriodizedWave.velocity χ ρ N n k w t y =
      PeriodizedWave.euclideanVelocity χ ρ N n k w (t, torusRepresentative y) := by
    simpa only [torusProjection_representative] using
      PeriodizedWaveEstimates.velocity_projection_eq hchart ρ N n k w t
        (torusRepresentative y) (PeriodizedWaveEstimates.representative_mem_spatialChart y)
  have hZ : PeriodizedWave.stress χ ρ N n k w t y =
      PeriodizedWave.euclideanStress χ ρ N n k w (t, torusRepresentative y) := by
    simpa only [torusProjection_representative] using
      stress_projection_eq hchart ρ N n k w t
        (torusRepresentative y) (PeriodizedWaveEstimates.representative_mem_spatialChart y)
  constructor
  · rw [hv]
    by_contra hne
    exact hout (PeriodizedWaveEstimates.euclideanVelocity_tsupport_subset_cutoff
      χ ρ N n k w (subset_tsupport _ hne))
  · rw [hZ]
    by_contra hne
    exact hout (euclideanStress_tsupport_subset_cutoff χ ρ N n k w
      (subset_tsupport _ hne))

/-- A cutoff index identifies both actual summands simultaneously,
including points where its actual velocity is zero. -/
theorem fields_eq_single_of_mem_cutoff
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hchart : ∀ i, tsupport (χ i) ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (hdisjoint : Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d)
    (t : ℝ) (y : Torus d) (i : ι)
    (hi : (t, torusRepresentative y) ∈ tsupport (χ i)) :
    FiniteWaveAssembly.velocity χ ρ N n k w t y =
        PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i) t y ∧
      FiniteWaveAssembly.stress χ ρ N n k w t y =
        PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) t y := by
  classical
  have hz (j : ι) (hji : j ≠ i) :
      PeriodizedWave.velocity (χ j) (ρ j) N (n j) (k j) (w j) t y = 0 ∧
        PeriodizedWave.stress (χ j) (ρ j) N (n j) (k j) (w j) t y = 0 := by
    apply fields_zero_off_cutoff_at_representative (hchart j) (ρ j) N (n j) (k j) (w j)
    intro hj
    exact Set.disjoint_left.mp (hdisjoint hji.symm) hi hj
  constructor
  · apply Finset.sum_eq_single i
    · intro j _ hji
      exact (hz j hji).1
    · simp
  · apply Finset.sum_eq_single i
    · intro j _ hji
      exact (hz j hji).2
    · simp

/-- The actual finite pair is zero where all its cutoffs are absent. -/
theorem fields_zero_off_all_cutoffs
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hchart : ∀ i, tsupport (χ i) ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d)
    (t : ℝ) (y : Torus d)
    (hout : ∀ i, (t, torusRepresentative y) ∉ tsupport (χ i)) :
    FiniteWaveAssembly.velocity χ ρ N n k w t y = 0 ∧
      FiniteWaveAssembly.stress χ ρ N n k w t y = 0 := by
  classical
  constructor
  · apply Finset.sum_eq_zero
    intro i _
    exact (fields_zero_off_cutoff_at_representative
      (hchart i) (ρ i) N (n i) (k i) (w i) t y (hout i)).1
  · apply Finset.sum_eq_zero
    intro i _
    exact (fields_zero_off_cutoff_at_representative
      (hchart i) (ρ i) N (n i) (k i) (w i) t y (hout i)).2

private theorem tsupport_sum_subset_closed_union
    {X F : Type*} [TopologicalSpace X] [AddCommMonoid F]
    (f : ι → X → F) (s : ι → Set X) (hclosed : ∀ i, IsClosed (s i))
    (hf : ∀ i, tsupport (f i) ⊆ s i) :
    tsupport (fun x => ∑ i, f i x) ⊆ ⋃ i, s i := by
  classical
  apply closure_minimal ?_ (isClosed_iUnion_of_finite hclosed)
  intro x hx
  by_contra hout
  apply hx
  apply Finset.sum_eq_zero
  intro i _
  by_contra hne
  exact hout (Set.mem_iUnion.mpr ⟨i, hf i (subset_tsupport _ hne)⟩)

/-- Both assembled topological supports lie in the same fixed finite
union of compact quotient images, for every common frequency. -/
theorem fields_tsupport_subset_cutoff_union
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hs : ∀ i, HasCompactSupport (χ i))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) :
    tsupport (fun p : ℝ × Torus d => FiniteWaveAssembly.velocity χ ρ N n k w p.1 p.2) ⊆
        (⋃ i, PeriodizedWaveEnergy.cutoffImage (χ i)) ∧
      tsupport (fun p : ℝ × Torus d => FiniteWaveAssembly.stress χ ρ N n k w p.1 p.2) ⊆
        (⋃ i, PeriodizedWaveEnergy.cutoffImage (χ i)) := by
  constructor
  · exact tsupport_sum_subset_closed_union _ _
      (fun i => (PeriodizedWaveEnergy.cutoffImage_isCompact (hs i)).isClosed)
      (fun i => PeriodizedWave.velocity_tsupport_subset_cutoff
        (hs i) (ρ i) N (n i) (k i) (w i))
  · exact tsupport_sum_subset_closed_union _ _
      (fun i => (PeriodizedWaveEnergy.cutoffImage_isCompact (hs i)).isClosed)
      (fun i => PeriodizedWave.stress_tsupport_subset_cutoff
        (hs i) (ρ i) N (n i) (k i) (w i))

/-- A common time set containing the actual cutoff supports contains both
assembled topological supports. In particular this applies to the source
open interval, without replacing it by a closed interval. -/
theorem fields_tsupport_time
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hs : ∀ i, HasCompactSupport (χ i))
    (I : Set ℝ) (hI : ∀ i p, p ∈ tsupport (χ i) → p.1 ∈ I)
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d) :
    tsupport (fun p : ℝ × Torus d => FiniteWaveAssembly.velocity χ ρ N n k w p.1 p.2) ⊆
        Prod.fst ⁻¹' I ∧
      tsupport (fun p : ℝ × Torus d => FiniteWaveAssembly.stress χ ρ N n k w p.1 p.2) ⊆
        Prod.fst ⁻¹' I := by
  have hU : (⋃ i, PeriodizedWaveEnergy.cutoffImage (χ i)) ⊆
      (Prod.fst ⁻¹' I : Set (ℝ × Torus d)) := by
    intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨q, hq, rfl⟩ := hi
    exact hI i q hq
  have hsupport := fields_tsupport_subset_cutoff_union hs ρ N n k w
  exact ⟨hsupport.1.trans hU, hsupport.2.trans hU⟩

/-- At a fixed frequency, the original positive background off all
cutoffs and the actual one-wave positivity on each active cutoff imply
strict positivity of the same assembled velocity-stress pair. -/
theorem reynolds_posDef_of_one_wave
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hchart : ∀ i, tsupport (χ i) ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (hdisjoint : Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))))
    (ρ : ι → ℝ) (N : ℝ) (n k w : ι → SpatialVector d)
    (S : Set (ℝ × Torus d)) (b : ℝ × Torus d → SpatialVector d)
    (W : ℝ × Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hOutside : ∀ p ∈ S, (∀ i, (p.1, torusRepresentative p.2) ∉ tsupport (χ i)) →
      (reynoldsStress (fun a => b p a) (W p)).PosDef)
    (hEach : ∀ i p, p ∈ S → (p.1, torusRepresentative p.2) ∈ tsupport (χ i) →
      (reynoldsStress
        (fun a => (b p + PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i) p.1 p.2) a)
        (W p + PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) p.1 p.2)).PosDef) :
    ∀ p ∈ S, (reynoldsStress
      (fun a => (b p + FiniteWaveAssembly.velocity χ ρ N n k w p.1 p.2) a)
      (W p + FiniteWaveAssembly.stress χ ρ N n k w p.1 p.2)).PosDef := by
  classical
  intro p hp
  by_cases hex : ∃ i, (p.1, torusRepresentative p.2) ∈ tsupport (χ i)
  · obtain ⟨i, hi⟩ := hex
    obtain ⟨hv, hZ⟩ := fields_eq_single_of_mem_cutoff
      hchart hdisjoint ρ N n k w p.1 p.2 i hi
    rw [hv, hZ]
    exact hEach i p hp hi
  · have hout : ∀ i, (p.1, torusRepresentative p.2) ∉ tsupport (χ i) := by
      intro i hi
      exact hex ⟨i, hi⟩
    obtain ⟨hv, hZ⟩ := fields_zero_off_all_cutoffs hchart ρ N n k w p.1 p.2 hout
    simpa only [hv, hZ, add_zero] using hOutside p hp hout

/-- The source amplitude margins and the actual inverse-frequency error
bounds give one threshold for the entire fixed finite family. Positivity
holds for every larger common frequency, for the same actual sums. -/
theorem exists_frequency_reynolds_posDef_of_amplitude_margins
    {χ : ι → LocalizedStress.SpaceTime d → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hs : ∀ i, HasCompactSupport (χ i))
    (hchart : ∀ i, tsupport (χ i) ⊆
      Prod.snd ⁻¹' SpaceTimePeriodization.spatialChart (0 : SpatialVector d))
    (hcut : ∀ i p, |χ i p| ≤ 1)
    (hdisjoint : Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))))
    (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (n k w : ι → SpatialVector d)
    (hn : ∀ i, ‖n i‖ = 1) (hk : ∀ i, ‖k i‖ = 1)
    (hnk : ∀ i, inner ℝ (n i) (k i) = 0)
    (S : Set (ℝ × Torus d)) (hS : ∀ i, PeriodizedWaveEnergy.cutoffImage (χ i) ⊆ S)
    (b : ℝ × Torus d → SpatialVector d) (hb : ContinuousOn b S)
    (W : ℝ × Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ p ∈ S, (W p).transpose = W p)
    (hR : ∀ p ∈ S, (reynoldsStress (fun a => b p a) (W p)).PosDef)
    (Rbar : ι → Matrix (Fin d) (Fin d) ℝ) (hRbar : ∀ i, (Rbar i).PosDef)
    (hmargin : ∀ i p, p ∈ PeriodizedWaveEnergy.cutoffImage (χ i) →
      ∀ r : ℝ, |r| ≤ ρ i → ∀ ξ : SpatialVector d,
        (1 / 4 : ℝ) * dotProduct ξ ((Rbar i).mulVec ξ) ≤
          dotProduct ξ ((reynoldsStress
            ((fun a => b p a) + velocityIncrement (fun a => n i a) r)
            (W p + momentIncrement (fun a => w i a) (fun a => n i a) r)).mulVec ξ)) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ (N : ℝ), N₀ ≤ N → ∀ p ∈ S,
      (reynoldsStress
        (fun a => (b p + FiniteWaveAssembly.velocity χ ρ N n k w p.1 p.2) a)
        (W p + FiniteWaveAssembly.stress χ ρ N n k w p.1 p.2)).PosDef := by
  classical
  have hfreq (i : ι) : ∃ Ni : ℝ, 1 ≤ Ni ∧ ∀ (N : ℝ), Ni ≤ N →
      ∀ p ∈ PeriodizedWaveEnergy.cutoffImage (χ i),
        (reynoldsStress
          (fun a => (b p + PeriodizedWave.velocity (χ i) (ρ i) N (n i) (k i) (w i) p.1 p.2) a)
          (W p + PeriodizedWave.stress (χ i) (ρ i) N (n i) (k i) (w i) p.1 p.2)).PosDef := by
    obtain ⟨Ni, hNi, hpos⟩ :=
      PeriodizedWavePositivity.exists_frequency_reynolds_posDef_of_amplitude_margin
        (hχ i) (hs i) (hchart i) (hcut i) (ρ i) (hρ i)
        (n i) (k i) (w i) (hn i) (hk i) (hnk i)
        (PeriodizedWaveEnergy.cutoffImage (χ i))
        (PeriodizedWaveEnergy.cutoffImage_isCompact (hs i)) b (hb.mono (hS i)) W
        (fun p hp => hW p (hS i hp)) (Rbar i) (hRbar i) (hmargin i)
    exact ⟨Ni, hNi, fun N hN p hp => (hpos N hN p hp).2⟩
  choose Ni hNi hpos using hfreq
  have hevent : ∀ᶠ N : ℝ in atTop, 1 ≤ N ∧ ∀ i, Ni i ≤ N :=
    (eventually_ge_atTop (1 : ℝ)).and
      (Filter.eventually_all.mpr fun i => eventually_ge_atTop (Ni i))
  obtain ⟨N₀, hN₀⟩ := hevent.exists
  refine ⟨N₀, hN₀.1, ?_⟩
  intro N hN
  apply reynolds_posDef_of_one_wave hchart hdisjoint ρ N n k w S b W
  · intro p hp _
    exact hR p hp
  · intro i p _hp hi
    have hpK : p ∈ PeriodizedWaveEnergy.cutoffImage (χ i) := by
      refine ⟨(p.1, torusRepresentative p.2), hi, ?_⟩
      simp only [torusProjection_representative, Prod.eta]
    exact hpos i N ((hN₀.2 i).trans hN) p hpK

end AdmissibleEuler.FiniteWavePositivity

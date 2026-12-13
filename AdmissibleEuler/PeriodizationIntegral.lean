module

public import AdmissibleEuler.ChartVolume
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Tactic.Linarith

/-!
# Integration of compactly supported periodizations

The smoothing radius in source Lemma 3 is `h (t-a)`, so its support need
not remain within one spatial chart on the infinite time interval. The
integral of an actual periodized continuous compactly supported field is its
whole Euclidean integral, even when integer translates overlap.

We use the genuine coordinate Lebesgue measure, its fundamental cube,
and the already proved Euclidean volume normalization. Compactness of
the closed cube and local finiteness of translated supports reduce the
sum to one finite set throughout the cube. The integer translates of
the half-open cube are a fundamental domain decomposition. No restriction
on the diameter of the support and no assumed normalization is imposed.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.PeriodizationIntegral

open MeasureTheory Set Function TorusPeriodization
open scoped BigOperators ContDiff

variable {d : ℕ}

private instance coordinateIntegerAction : AddAction (Fin d → ℤ) (Fin d → ℝ) where
  vadd n x := fun i => (n i : ℝ) + x i
  zero_vadd x := by
    funext i
    change (↑(0 : ℤ) : ℝ) + x i = x i
    rw [Int.cast_zero, zero_add]
  add_vadd n m x := by
    funext i
    change (↑(n i + m i) : ℝ) + x i = (n i : ℝ) + ((m i : ℝ) + x i)
    rw [Int.cast_add, add_assoc]

private instance coordinateIntegerMeasurable :
    MeasurableConstVAdd (Fin d → ℤ) (Fin d → ℝ) where
  measurable_const_vadd n := measurable_const.add measurable_id

private instance coordinateIntegerVolume :
    VAddInvariantMeasure (Fin d → ℤ) (Fin d → ℝ) (coordinateVolume d) where
  measure_preimage_vadd n s hs := by
    change (volume : Measure (Fin d → ℝ))
        ((fun x : Fin d → ℝ => (fun i => (n i : ℝ)) + x) ⁻¹' s) = volume s
    exact Measure.measure_preimage_of_map_eq_self
      (map_add_left_eq_self (volume : Measure (Fin d → ℝ)) (fun i => (n i : ℝ)))
      (measurable_const.add measurable_id).aemeasurable hs.nullMeasurableSet

private theorem cube_isFundamentalDomain (d : ℕ) :
    IsAddFundamentalDomain (Fin d → ℤ) (fundamentalCube d) (coordinateVolume d) := by
  apply IsAddFundamentalDomain.mk' (fundamentalCube_measurableSet d).nullMeasurableSet
  intro x
  refine ⟨fun i => -⌊x i⌋, ?_, ?_⟩
  · intro i _hi
    change (↑(-⌊x i⌋) : ℝ) + x i ∈ Ico (0 : ℝ) 1
    rw [Int.cast_neg]
    constructor
    · linarith [Int.floor_le (x i)]
    · linarith [Int.lt_floor_add_one (x i)]
  · intro n hn
    funext i
    have hni : (n i : ℝ) + x i ∈ Ico (0 : ℝ) 1 := hn i (mem_univ i)
    have hfloor : ⌊x i⌋ = -n i := by
      apply Int.floor_eq_iff.mpr
      rw [Int.cast_neg]
      constructor <;> linarith [hni.1, hni.2]
    rw [hfloor, neg_neg]

private theorem coordinate_add_integer (x : Fin d → ℝ) (n : Fin d → ℤ) :
    WithLp.toLp 2 (n +ᵥ x) = WithLp.toLp 2 x + integerShift d n := by
  ext i
  change (n i : ℝ) + x i = x i + (n i : ℝ)
  exact add_comm _ _

private theorem closedCube_compact (d : ℕ) :
    IsCompact ((WithLp.toLp 2 : (Fin d → ℝ) → SpatialVector d) ''
      Icc (0 : Fin d → ℝ) (fun _ => 1)) :=
  isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))

private theorem cube_mem_closedCube {x : Fin d → ℝ} (hx : x ∈ fundamentalCube d) :
    WithLp.toLp 2 x ∈ (WithLp.toLp 2 : (Fin d → ℝ) → SpatialVector d) ''
      Icc (0 : Fin d → ℝ) (fun _ => 1) := by
  refine ⟨x, ⟨?_, ?_⟩, rfl⟩
  · exact fun i => (hx i (mem_univ i)).1
  · exact fun i => (hx i (mem_univ i)).2.le

section Integrals

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Local finiteness makes the actual lattice sum continuous already for
continuous compactly supported input. No differentiability is needed. -/
theorem periodicSum_continuous {f : SpatialVector d → F}
    (hf : Continuous f) (hs : HasCompactSupport f) : Continuous (periodicSum f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨S, heq⟩ := finsum_eventually_eq_sum (translated_support_locallyFinite hs) x
  have hsum : Continuous (fun y : SpatialVector d =>
      ∑ n ∈ S, f (y + integerShift d n)) :=
    continuous_finsetSum S (fun n _ => hf.comp (continuous_id.add continuous_const))
  exact hsum.continuousAt.congr_of_eventuallyEq heq

/-- The continuous lattice sum descends through the actual open quotient;
no continuity of the chosen representative is required. -/
theorem periodize_continuous_of_continuous {f : SpatialVector d → F}
    (hf : Continuous f) (hs : HasCompactSupport f) : Continuous (periodize f) := by
  apply (torusProjection_isOpenQuotientMap d).continuous_comp_iff.mp
  simpa only [Function.comp_def, periodize_projection] using periodicSum_continuous hf hs

/-- Continuous compactly supported input has a genuinely integrable torus
periodization, including Hilbert-valued translation averages. -/
theorem integrable_periodize_of_continuous {f : SpatialVector d → F}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (periodize f) (torusVolume d) := by
  exact integrableOn_univ.mp
    ((periodize_continuous_of_continuous hf hs).continuousOn.integrableOn_compact isCompact_univ)

/-- The actual descended field is genuinely integrable on the compact
torus. Its support is allowed to meet arbitrarily many lattice cells. -/
theorem integrable_periodize {f : SpatialVector d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Integrable (periodize f) (torusVolume d) := by
  exact integrableOn_univ.mp
    ((periodize_continuous hf hs).continuousOn.integrableOn_compact isCompact_univ)

private theorem integral_periodicSum_cube {f : SpatialVector d → F}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ x in fundamentalCube d, periodicSum f (WithLp.toLp 2 x) ∂coordinateVolume d) =
      ∫ x : Fin d → ℝ, f (WithLp.toLp 2 x) ∂coordinateVolume d := by
  classical
  let K : Set (SpatialVector d) :=
    (WithLp.toLp 2 : (Fin d → ℝ) → SpatialVector d) ''
      Icc (0 : Fin d → ℝ) (fun _ => 1)
  have hfinite : {n : Fin d → ℤ |
      (Function.support (fun x : SpatialVector d => f (x + integerShift d n)) ∩ K).Nonempty}.Finite :=
    (translated_support_locallyFinite hs).finite_nonempty_inter_compact (closedCube_compact d)
  let S : Finset (Fin d → ℤ) := hfinite.toFinset
  have hzero (n : Fin d → ℤ) (hn : n ∉ S) (x : Fin d → ℝ)
      (hx : x ∈ fundamentalCube d) : f (WithLp.toLp 2 x + integerShift d n) = 0 := by
    by_contra hne
    apply hn
    exact hfinite.mem_toFinset.mpr ⟨WithLp.toLp 2 x, hne, cube_mem_closedCube hx⟩
  have hsum (x : Fin d → ℝ) (hx : x ∈ fundamentalCube d) :
      periodicSum f (WithLp.toLp 2 x) =
        ∑ n ∈ S, f (WithLp.toLp 2 x + integerShift d n) := by
    apply finsum_eq_sum_of_support_subset
    intro n hn
    by_contra hnS
    exact hn (hzero n hnS x hx)
  have hfi : Integrable f (volume : Measure (SpatialVector d)) :=
    hf.integrable_of_hasCompactSupport hs
  have hcoord : Integrable (fun x : Fin d → ℝ => f (WithLp.toLp 2 x))
      (coordinateVolume d) := ChartVolume.integrable_coordinateToSpatial f hfi
  have hshift (n : Fin d → ℤ) :
      IntegrableOn (fun x : Fin d → ℝ => f (WithLp.toLp 2 x + integerShift d n))
        (fundamentalCube d) (coordinateVolume d) := by
    have h := (measurePreserving_vadd n (coordinateVolume d)).integrable_comp_of_integrable hcoord
    simpa only [Function.comp_def, coordinate_add_integer] using h.integrableOn
  calc
    _ = ∫ x in fundamentalCube d,
        (∑ n ∈ S, f (WithLp.toLp 2 x + integerShift d n)) ∂coordinateVolume d :=
      setIntegral_congr_fun (fundamentalCube_measurableSet d) hsum
    _ = ∑ n ∈ S, ∫ x in fundamentalCube d,
        f (WithLp.toLp 2 x + integerShift d n) ∂coordinateVolume d :=
      integral_finset_sum S (fun n _ => hshift n)
    _ = ∑' n : Fin d → ℤ, ∫ x in fundamentalCube d,
        f (WithLp.toLp 2 x + integerShift d n) ∂coordinateVolume d := by
      symm
      apply tsum_eq_sum
      intro n hn
      apply setIntegral_eq_zero_of_forall_eq_zero
      exact hzero n hn
    _ = ∫ x : Fin d → ℝ, f (WithLp.toLp 2 x) ∂coordinateVolume d := by
      simpa only [coordinate_add_integer] using
        ((cube_isFundamentalDomain d).integral_eq_tsum''
          (fun x : Fin d → ℝ => f (WithLp.toLp 2 x)) hcoord).symm

/-- The actual periodization integral equals the full Euclidean integral
for continuous compactly supported input. This includes continuous L²-valued
translation maps and permits overlapping translates at every radius. -/
theorem integral_periodize_eq_of_continuous {f : SpatialVector d → F}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ y : Torus d, periodize f y ∂torusVolume d) =
      ∫ x : SpatialVector d, f x := by
  have hfi : Integrable f (volume : Measure (SpatialVector d)) :=
    hf.integrable_of_hasCompactSupport hs
  calc
    _ = ∫ x in fundamentalCube d, periodize f (torusCoordinateProjection d x)
        ∂coordinateVolume d :=
      (integral_fundamentalCube_lift (periodize f)
        (integrable_periodize_of_continuous hf hs)).symm
    _ = ∫ x in fundamentalCube d, periodicSum f (WithLp.toLp 2 x)
        ∂coordinateVolume d := by
      simp only [torusCoordinateProjection_eq, periodize_projection]
    _ = ∫ x : Fin d → ℝ, f (WithLp.toLp 2 x) ∂coordinateVolume d :=
      integral_periodicSum_cube hf hs
    _ = ∫ x : SpatialVector d, f x := ChartVolume.integral_coordinateToSpatial f hfi

/-- Integrating the actual torus periodization gives exactly the whole
Euclidean integral. Overlap between integer translates is permitted, so
the statement applies to the growing radius in source Lemma 3. -/
theorem integral_periodize_eq {f : SpatialVector d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ y : Torus d, periodize f y ∂torusVolume d) =
      ∫ x : SpatialVector d, f x := by
  have hfi : Integrable f (volume : Measure (SpatialVector d)) :=
    hf.continuous.integrable_of_hasCompactSupport hs
  calc
    _ = ∫ x in fundamentalCube d, periodize f (torusCoordinateProjection d x)
        ∂coordinateVolume d :=
      (integral_fundamentalCube_lift (periodize f) (integrable_periodize hf hs)).symm
    _ = ∫ x in fundamentalCube d, periodicSum f (WithLp.toLp 2 x)
        ∂coordinateVolume d := by
      simp only [torusCoordinateProjection_eq, periodize_projection]
    _ = ∫ x : Fin d → ℝ, f (WithLp.toLp 2 x) ∂coordinateVolume d :=
      integral_periodicSum_cube hf.continuous hs
    _ = ∫ x : SpatialVector d, f x := ChartVolume.integral_coordinateToSpatial f hfi

end Integrals

end AdmissibleEuler.PeriodizationIntegral

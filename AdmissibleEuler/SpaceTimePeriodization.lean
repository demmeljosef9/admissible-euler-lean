module

public import AdmissibleEuler.TorusPeriodization
public import AdmissibleEuler.LocalizedStress
public import AdmissibleEuler.TorusIntegration
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Joint space-time periodization of localized fields

Only spatial coordinates are translated. Compact support of the actual
Euclidean space-time field gives a compact spatial shadow; the already proved
spatial lattice result then gives local finiteness jointly in time and space.
Consequently, joint smoothness and differentiation follow from genuine local
finite sums. The descended field has compact support inside the projection of
the original support. In particular, its time support is not enlarged.

The quotient representative is used to define values and is never
differentiated. The pullback, time derivative, spatial derivative, and
divergence identities concern the actual torus definitions from SmoothTests.
The chart identities below explicitly require support in one fundamental
spatial chart. They do not assert disjointness for arbitrary compact support.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.SpaceTimePeriodization

open Filter Function Set MeasureTheory LocalizedPotential
open scoped BigOperators ContDiff Topology

variable {d : ℕ}

section Fields

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compact support of a joint field restricts to every fixed-time slice. -/
theorem slice_hasCompactSupport {f : LocalizedStress.SpaceTime d → F}
    (hs : HasCompactSupport f) (t : ℝ) :
    HasCompactSupport (fun x : SpatialVector d ↦ f (t, x)) := by
  have he : Topology.IsClosedEmbedding (fun x : SpatialVector d ↦ (t, x)) := by
    refine ⟨isEmbedding_prodMkRight t, ?_⟩
    have hr : Set.range (Prod.mk t : SpatialVector d → LocalizedStress.SpaceTime d) =
        {t} ×ˢ Set.univ := by simp [Set.singleton_prod]
    rw [hr]
    exact isClosed_singleton.prod isClosed_univ
  simpa only [Function.comp_def] using hs.comp_isClosedEmbedding he

/-- Local finiteness is uniform in both variables. It is derived from the
compact spatial projection of the original support. -/
theorem translated_support_locallyFinite {f : LocalizedStress.SpaceTime d → F}
    (hs : HasCompactSupport f) :
    LocallyFinite (fun n : Fin d → ℤ ↦ Function.support
      (fun p : LocalizedStress.SpaceTime d ↦
        f (p + ((0 : ℝ), TorusPeriodization.integerShift d n)))) := by
  classical
  let K : Set (SpatialVector d) := Prod.snd '' tsupport f
  have hK : IsCompact K := hs.isCompact.image continuous_snd
  let g : SpatialVector d → ℝ := fun x ↦ if x ∈ K then 1 else 0
  have hg : HasCompactSupport g := by
    apply HasCompactSupport.intro hK
    intro x hx
    simp only [g, if_neg hx]
  have hlocal := (TorusPeriodization.translated_support_locallyFinite hg).preimage_continuous
    (continuous_snd : Continuous (Prod.snd : LocalizedStress.SpaceTime d → SpatialVector d))
  apply hlocal.subset
  intro n p hp
  have hpK : p.2 + TorusPeriodization.integerShift d n ∈ K :=
    ⟨p + ((0 : ℝ), TorusPeriodization.integerShift d n), subset_tsupport f hp, rfl⟩
  change g (p.2 + TorusPeriodization.integerShift d n) ≠ 0
  simp only [g, if_pos hpK, ne_eq, one_ne_zero, not_false_eq_true]

/-- The actual sum of spatial integer translates, with time unchanged. -/
def periodicSum (f : LocalizedStress.SpaceTime d → F)
    (p : LocalizedStress.SpaceTime d) : F :=
  ∑ᶠ n : Fin d → ℤ, f (p + ((0 : ℝ), TorusPeriodization.integerShift d n))

/-- The joint construction restricts exactly to the spatial periodization. -/
theorem periodicSum_eq_slice (f : LocalizedStress.SpaceTime d → F)
    (p : LocalizedStress.SpaceTime d) :
    periodicSum f p = TorusPeriodization.periodicSum (fun x ↦ f (p.1, x)) p.2 := by
  apply finsum_congr
  intro n
  congr 1
  apply Prod.ext
  · exact add_zero p.1
  · rfl

/-- Every value is a genuinely finite sum of translates. -/
theorem periodicSum_hasFiniteSupport {f : LocalizedStress.SpaceTime d → F}
    (hs : HasCompactSupport f) (p : LocalizedStress.SpaceTime d) :
    HasFiniteSupport (fun n : Fin d → ℤ ↦
      f (p + ((0 : ℝ), TorusPeriodization.integerShift d n))) :=
  (translated_support_locallyFinite hs).point_finite p

/-- Joint smoothness follows from a finite sum on each joint neighborhood. -/
theorem periodicSum_contDiff {f : LocalizedStress.SpaceTime d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ContDiff ℝ ∞ (periodicSum f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨s, heq⟩ := finsum_eventually_eq_sum (translated_support_locallyFinite hs) p
  have hsum : ContDiff ℝ ∞ (fun q : LocalizedStress.SpaceTime d ↦
      ∑ n ∈ s, f (q + ((0 : ℝ), TorusPeriodization.integerShift d n))) :=
    ContDiff.sum (fun n _ ↦ hf.comp (contDiff_id.add contDiff_const))
  exact hsum.contDiffAt.congr_of_eventuallyEq heq

/-- The actual space-time field on the torus. -/
def periodize (f : LocalizedStress.SpaceTime d → F) (t : ℝ) (y : Torus d) : F :=
  periodicSum f (t, torusRepresentative y)

/-- Each time slice agrees with the existing spatial descent. -/
theorem periodize_eq_slice (f : LocalizedStress.SpaceTime d → F) (t : ℝ) (y : Torus d) :
    periodize f t y = TorusPeriodization.periodize (fun x ↦ f (t, x)) y :=
  periodicSum_eq_slice f (t, torusRepresentative y)

/-- The exact pullback is the actual spatial translate sum. -/
@[simp]
theorem periodize_projection (f : LocalizedStress.SpaceTime d → F)
    (t : ℝ) (x : SpatialVector d) :
    periodize f t (torusProjection d x) = periodicSum f (t, x) := by
  rw [periodize_eq_slice, TorusPeriodization.periodize_projection]
  exact (periodicSum_eq_slice f (t, x)).symm

/-- The descended field has a jointly smooth actual Euclidean lift. -/
theorem periodize_isSmoothSpaceTime {f : LocalizedStress.SpaceTime d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    IsSmoothSpaceTime (periodize f) := by
  unfold IsSmoothSpaceTime
  simpa only [periodize_projection] using periodicSum_contDiff hf hs

/-- Joint continuity is proved by the quotient map, not by a representative. -/
theorem periodize_continuous {f : LocalizedStress.SpaceTime d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Continuous (fun p : ℝ × Torus d ↦ periodize f p.1 p.2) :=
  (periodize_isSmoothSpaceTime hf hs).continuous

/-- The support is contained in the actual quotient image of the original
compact support. This preserves any specified local time interval or chart. -/
theorem periodize_tsupport_subset {f : LocalizedStress.SpaceTime d → F}
    (hs : HasCompactSupport f) :
    tsupport (fun p : ℝ × Torus d ↦ periodize f p.1 p.2) ⊆
      (fun p : LocalizedStress.SpaceTime d ↦ (p.1, torusProjection d p.2)) '' tsupport f := by
  have hq : Continuous
      (fun p : LocalizedStress.SpaceTime d ↦ (p.1, torusProjection d p.2)) :=
    (spaceTimeProjection_isOpenQuotientMap d).continuous
  apply (hs.isCompact.image hq).isClosed.closure_subset_iff.mpr
  intro p hp
  by_contra hpimage
  apply hp
  change ∑ᶠ n : Fin d → ℤ,
    f ((p.1, torusRepresentative p.2) + ((0 : ℝ), TorusPeriodization.integerShift d n)) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro n
  by_contra hn
  apply hpimage
  refine ⟨(p.1, torusRepresentative p.2) +
    ((0 : ℝ), TorusPeriodization.integerShift d n), subset_tsupport f hn, ?_⟩
  apply Prod.ext
  · exact add_zero p.1
  · change torusProjection d (torusRepresentative p.2 +
      TorusPeriodization.integerShift d n) = p.2
    rw [map_add, TorusPeriodization.torusProjection_integerShift, add_zero,
      torusProjection_representative]

/-- The descended field has compact support in time times the compact torus. -/
theorem periodize_hasCompactSupport {f : LocalizedStress.SpaceTime d → F}
    (hs : HasCompactSupport f) :
    HasCompactSupport (fun p : ℝ × Torus d ↦ periodize f p.1 p.2) := by
  have hq : Continuous
      (fun p : LocalizedStress.SpaceTime d ↦ (p.1, torusProjection d p.2)) :=
    (spaceTimeProjection_isOpenQuotientMap d).continuous
  exact (hs.isCompact.image hq).of_isClosed_subset (isClosed_tsupport _)
    (periodize_tsupport_subset hs)

/-- Any prescribed time-support set is preserved, including intervals lying
strictly after time zero as used for Lemma 4's perturbations. -/
theorem periodize_tsupport_time {f : LocalizedStress.SpaceTime d → F}
    (hs : HasCompactSupport f) {I : Set ℝ}
    (hI : ∀ p ∈ tsupport f, p.1 ∈ I) :
    ∀ p ∈ tsupport (fun p : ℝ × Torus d ↦ periodize f p.1 p.2), p.1 ∈ I := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := periodize_tsupport_subset hs hp
  exact hI q hq

/-- Compact support gives the existing upper-time-cutoff predicate without
an additional boundedness assumption. -/
theorem periodize_hasUpperTimeCutoff {f : LocalizedStress.SpaceTime d → F}
    (hs : HasCompactSupport f) : HasUpperTimeCutoff (periodize f) := by
  have hP := periodize_hasCompactSupport hs
  obtain ⟨R, hR⟩ := (hP.isCompact.image continuous_fst).isBounded.exists_norm_le
  refine ⟨max R 0 + 1, by linarith [le_max_right R 0], ?_⟩
  intro t ht y
  by_contra hne
  have htR : ‖t‖ ≤ R :=
    hR t ⟨(t, y), subset_tsupport (fun p : ℝ × Torus d ↦ periodize f p.1 p.2) hne, rfl⟩
  have htNorm : t ≤ ‖t‖ := by simpa only [Real.norm_eq_abs] using le_abs_self t
  linarith [le_max_left R 0]

/-- The full Fréchet derivative commutes with the spatial translate sum.
Only genuine finite sums are differentiated near each point. -/
theorem fderiv_periodicSum {f : LocalizedStress.SpaceTime d → F}
    (hf : Differentiable ℝ f) (hs : HasCompactSupport f)
    (p : LocalizedStress.SpaceTime d) :
    fderiv ℝ (periodicSum f) p = periodicSum (fderiv ℝ f) p := by
  obtain ⟨s, hsupport⟩ := (translated_support_locallyFinite hs).exists_finset_support p
  have heq : periodicSum f =ᶠ[𝓝 p]
      (fun q : LocalizedStress.SpaceTime d ↦
        ∑ n ∈ s, f (q + ((0 : ℝ), TorusPeriodization.integerShift d n))) :=
    hsupport.mono (fun q hq ↦ finsum_eq_sum_of_support_subset _ hq)
  have hdiff (n : Fin d → ℤ) : DifferentiableAt ℝ
      (fun q : LocalizedStress.SpaceTime d ↦
        f (q + ((0 : ℝ), TorusPeriodization.integerShift d n))) p :=
    (hf (p + ((0 : ℝ), TorusPeriodization.integerShift d n))).comp p
      (differentiableAt_id.add_const _)
  calc
    fderiv ℝ (periodicSum f) p = fderiv ℝ
        (fun q : LocalizedStress.SpaceTime d ↦
          ∑ n ∈ s, f (q + ((0 : ℝ), TorusPeriodization.integerShift d n))) p :=
      heq.fderiv_eq
    _ = ∑ n ∈ s, fderiv ℝ f
        (p + ((0 : ℝ), TorusPeriodization.integerShift d n)) := by
      rw [fderiv_fun_sum (fun n _ ↦ hdiff n)]
      simp only [fderiv_comp_add_right]
    _ = periodicSum (fderiv ℝ f) p := by
      symm
      apply finsum_eq_sum_of_support_subset
      intro n hn
      by_contra hnmem
      have hz : (fun q : LocalizedStress.SpaceTime d ↦
          f (q + ((0 : ℝ), TorusPeriodization.integerShift d n))) =ᶠ[𝓝 p]
          (fun _ ↦ (0 : F)) := by
        filter_upwards [hsupport] with q hq
        by_contra hne
        exact hnmem (hq hne)
      have hderiv : fderiv ℝ f
          (p + ((0 : ℝ), TorusPeriodization.integerShift d n)) = 0 := by
        calc
          _ = fderiv ℝ (fun q : LocalizedStress.SpaceTime d ↦
              f (q + ((0 : ℝ), TorusPeriodization.integerShift d n))) p :=
            (fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := p)
              ((0 : ℝ), TorusPeriodization.integerShift d n)).symm
          _ = fderiv ℝ (fun _ : LocalizedStress.SpaceTime d ↦ (0 : F)) p := hz.fderiv_eq
          _ = 0 := by simp
      exact hn hderiv

private def derivativeEval (v : LocalizedStress.SpaceTime d) :
    (LocalizedStress.SpaceTime d →L[ℝ] F) →+ F where
  toFun L := L v
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Every constant joint directional derivative commutes with periodization. -/
theorem directionalDerivative_periodicSum {f : LocalizedStress.SpaceTime d → F}
    (hf : Differentiable ℝ f) (hs : HasCompactSupport f)
    (v p : LocalizedStress.SpaceTime d) :
    directionalDerivative v (periodicSum f) p =
      periodicSum (directionalDerivative v f) p := by
  unfold directionalDerivative
  rw [fderiv_periodicSum hf hs]
  change derivativeEval v (∑ᶠ n : Fin d → ℤ,
      fderiv ℝ f (p + ((0 : ℝ), TorusPeriodization.integerShift d n))) =
    ∑ᶠ n : Fin d → ℤ,
      derivativeEval v (fderiv ℝ f (p + ((0 : ℝ), TorusPeriodization.integerShift d n)))
  exact (derivativeEval v).map_finsum (periodicSum_hasFiniteSupport (hs.fderiv ℝ) p)

/-- The actual scalar-time derivative descends from the Euclidean partial
time derivative, with derivative existence supplied by joint smoothness. -/
theorem timeDerivative_periodize {f : LocalizedStress.SpaceTime d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (t : ℝ) (y : Torus d) :
    timeDerivative (periodize f) t y =
      periodize (directionalDerivative ((1 : ℝ), (0 : SpatialVector d)) f) t y := by
  change deriv (fun s : ℝ ↦ periodicSum f (s, torusRepresentative y)) t = _
  rw [← LocalizedStress.directionalDerivative_time_slice
    (((periodicSum_contDiff hf hs).differentiable (by simp)) (t, torusRepresentative y))]
  exact directionalDerivative_periodicSum (hf.differentiable (by simp)) hs
    ((1 : ℝ), (0 : SpatialVector d)) (t, torusRepresentative y)

/-- Applying the actual descended spatial derivative to a constant spatial
direction equals the periodization of the Euclidean spatial derivative. -/
theorem spatialDerivative_periodize_apply {f : LocalizedStress.SpaceTime d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (t : ℝ) (y : Torus d) (v : SpatialVector d) :
    spatialDerivative (periodize f t) y v =
      periodize (directionalDerivative ((0 : ℝ), v) f) t y := by
  unfold spatialDerivative
  simp_rw [periodize_projection]
  change directionalDerivative v (fun x ↦ periodicSum f (t, x))
    (torusRepresentative y) = _
  rw [LocalizedStress.directionalDerivative_spatial_slice
    (((periodicSum_contDiff hf hs).differentiable (by simp)) (t, torusRepresentative y)) v]
  exact directionalDerivative_periodicSum (hf.differentiable (by simp)) hs
    ((0 : ℝ), v) (t, torusRepresentative y)

end Fields

/-- Spatial divergence commutes with periodization in the existing torus
basis convention. -/
theorem spatialDivergence_periodize
    {f : LocalizedStress.SpaceTime d → SpatialVector d}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (t : ℝ) (y : Torus d) :
    AdmissibleEuler.spatialDivergence (periodize f t) y =
      periodize (LocalizedStress.spatialDivergence f) t y := by
  have heq : periodize f t = TorusPeriodization.periodize (fun x ↦ f (t, x)) := by
    funext z
    exact periodize_eq_slice f t z
  have hslice : Differentiable ℝ (fun x : SpatialVector d ↦ f (t, x)) := by
    simpa only [Function.comp_def, id_eq] using
      ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
  rw [heq, periodize_eq_slice, TorusPeriodization.spatialDivergence_periodize
    hslice (slice_hasCompactSupport hs t)]
  apply congrArg (fun g : SpatialVector d → ℝ ↦ TorusPeriodization.periodize g y)
  funext x
  exact (LocalizedStress.spatialDivergence_eq_slice
    ((hf.differentiable (by simp)) (t, x))).symm

/-- A compactly supported Euclidean divergence-free field gives an actual
jointly smooth divergence-free torus field. -/
theorem spatialDivergence_periodize_eq_zero
    {f : LocalizedStress.SpaceTime d → SpatialVector d}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hdiv : ∀ p, LocalizedStress.spatialDivergence f p = 0) (t : ℝ) (y : Torus d) :
    AdmissibleEuler.spatialDivergence (periodize f t) y = 0 := by
  rw [spatialDivergence_periodize hf hs]
  simp [periodize, periodicSum, hdiv]

/-- A translated half-open unit chart. Smaller source cuboids fit inside
such a chart; the localization hypothesis is stated explicitly below. -/
def spatialChart (a : SpatialVector d) : Set (SpatialVector d) :=
  {x | ∀ i : Fin d, a i ≤ x i ∧ x i < a i + 1}

private theorem integerShift_eq_zero_of_mem_spatialChart
    {a x : SpatialVector d} {n : Fin d → ℤ}
    (hx : x ∈ spatialChart a)
    (hy : x + TorusPeriodization.integerShift d n ∈ spatialChart a) : n = 0 := by
  funext i
  have hxi := hx i
  have hyi := hy i
  change a i ≤ x i + (n i : ℝ) ∧ x i + (n i : ℝ) < a i + 1 at hyi
  have hlo : (-1 : ℝ) < (n i : ℝ) := by linarith [hxi.2, hyi.1]
  have hhi : (n i : ℝ) < (1 : ℝ) := by linarith [hxi.1, hyi.2]
  have hloZ : (-1 : ℤ) < n i := by exact_mod_cast hlo
  have hhiZ : n i < (1 : ℤ) := by exact_mod_cast hhi
  change n i = 0
  omega

section Chart

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Inside one spatial chart, periodization returns the original field
exactly: every nonzero lattice translate is proved to vanish. -/
theorem periodize_projection_eq_of_support_in_chart
    {f : LocalizedStress.SpaceTime d → F} {a x : SpatialVector d}
    (hchart : Function.support f ⊆ Prod.snd ⁻¹' spatialChart a)
    (hx : x ∈ spatialChart a) (t : ℝ) :
    periodize f t (torusProjection d x) = f (t, x) := by
  rw [periodize_projection]
  change (∑ᶠ n : Fin d → ℤ,
    f ((t, x) + ((0 : ℝ), TorusPeriodization.integerShift d n))) = f (t, x)
  calc
    _ = f ((t, x) + ((0 : ℝ), TorusPeriodization.integerShift d (0 : Fin d → ℤ))) := by
      apply finsum_eq_single _ 0
      intro n hn
      by_contra hnonzero
      have hinside : x + TorusPeriodization.integerShift d n ∈ spatialChart a :=
        hchart hnonzero
      exact hn (integerShift_eq_zero_of_mem_spatialChart hx hinside)
    _ = f (t, x) := by
      rw [map_zero]
      change f ((t, x) + (0 : LocalizedStress.SpaceTime d)) = f (t, x)
      rw [add_zero]

/-- The pointwise norm is unchanged inside a single source chart. -/
theorem norm_periodize_projection_eq_of_support_in_chart
    {f : LocalizedStress.SpaceTime d → F} {a x : SpatialVector d}
    (hchart : Function.support f ⊆ Prod.snd ⁻¹' spatialChart a)
    (hx : x ∈ spatialChart a) (t : ℝ) :
    ‖periodize f t (torusProjection d x)‖ = ‖f (t, x)‖ := by
  rw [periodize_projection_eq_of_support_in_chart hchart hx]

/-- For a field supported in the unit chart, its actual squared-norm torus
integral equals the original squared-norm integral over the fundamental cube.
The torus integrand is genuinely integrable by continuity on the compact
torus. The right-hand measure is the explicitly defined coordinate product
Lebesgue measure; no identification of differently presented volumes is
silently used. -/
theorem integral_norm_sq_periodize_eq_fundamentalCube
    {f : LocalizedStress.SpaceTime d → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hchart : Function.support f ⊆ Prod.snd ⁻¹' spatialChart (0 : SpatialVector d))
    (t : ℝ) :
    (∫ y : Torus d, ‖periodize f t y‖ ^ 2 ∂torusVolume d) =
      ∫ x in fundamentalCube d, ‖f (t, WithLp.toLp 2 x)‖ ^ 2 ∂coordinateVolume d := by
  have hc : Continuous (periodize f t) :=
    (periodize_continuous hf hs).comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun y : Torus d ↦ ‖periodize f t y‖ ^ 2) (torusVolume d) := by
    simpa only [integrableOn_univ, Pi.pow_def] using
      (hc.norm.pow 2).continuousOn.integrableOn_compact (μ := torusVolume d) isCompact_univ
  calc
    _ = ∫ x in fundamentalCube d,
        ‖periodize f t (torusCoordinateProjection d x)‖ ^ 2 ∂coordinateVolume d :=
      (integral_fundamentalCube_lift (fun y : Torus d ↦ ‖periodize f t y‖ ^ 2) hi).symm
    _ = _ := by
      apply setIntegral_congr_fun (fundamentalCube_measurableSet d)
      intro x hx
      have hxchart : WithLp.toLp 2 x ∈ spatialChart (0 : SpatialVector d) := by
        intro i
        have hi := hx i (Set.mem_univ i)
        change 0 ≤ x i ∧ x i < 0 + 1
        simpa only [Set.mem_Ico, zero_add] using hi
      simpa only [torusCoordinateProjection_eq] using
        congrArg (fun v : F ↦ ‖v‖ ^ 2)
          (periodize_projection_eq_of_support_in_chart hchart hxchart t)

end Chart

end AdmissibleEuler.SpaceTimePeriodization

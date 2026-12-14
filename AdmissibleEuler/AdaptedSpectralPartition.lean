module

public import AdmissibleEuler.SpaceTimeCoordinates
public import AdmissibleEuler.FrozenStressMargin
public import AdmissibleEuler.PerpendicularDirection
import Mathlib.Tactic.Linarith

/-!
# One spectral partition adapted to the source background

The continuous source fields on the closed time cylinder are extended by
clamping time and then lifted through the actual torus projection. At every
point, a unit eigendirection, a perpendicular unit direction and the square
root amplitude are chosen before forming the local margin neighborhoods.
The adapted tagged-partition theorem then fixes one finite native partition.

The returned data use exactly the subtype of boxes of that partition.
Their frozen velocity and Reynolds matrix are the original source fields
at the projected tag. Every closed cell satisfies the quarter-amplitude
margin and half-trace comparison for its own same frozen data. Eigenvector
continuity or measurability is neither required nor asserted. Cutoff and
frequency choices remain separate subsequent steps.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.AdaptedSpectralPartition

open BoxIntegral Filter Function Set MeasureTheory MatrixPerturbation SpaceTimeCoordinates
open scoped BigOperators Topology Matrix.Norms.Elementwise

variable {d : ℕ}

private def clampedLift {F : Type*} (a c : ℝ) (f : ℝ × Torus d → F) :
    LocalizedStress.SpaceTime d → F :=
  fun p => f (max a (min c p.1), torusProjection d p.2)

private theorem clampedLift_continuous {F : Type*} [TopologicalSpace F]
    (a c : ℝ) (hac : a ≤ c) (f : ℝ × Torus d → F)
    (hf : ContinuousOn f (Icc a c ×ˢ (univ : Set (Torus d)))) :
    Continuous (clampedLift a c f) := by
  change Continuous (f ∘ (fun p : LocalizedStress.SpaceTime d =>
    (max a (min c p.1), torusProjection d p.2)))
  apply hf.comp_continuous
  · exact (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      ((torusProjection_isOpenQuotientMap d).continuous.comp continuous_snd)
  · intro p
    exact ⟨⟨le_max_left _ _, max_le hac (min_le_left _ _)⟩, mem_univ _⟩

private theorem clampedLift_eq_of_mem {F : Type*}
    (a c : ℝ) (f : ℝ × Torus d → F) (p : LocalizedStress.SpaceTime d)
    (hp : p.1 ∈ Icc a c) :
    clampedLift a c f p = f (p.1, torusProjection d p.2) := by
  simp only [clampedLift, min_eq_right hp.2, max_eq_right hp.1]

private theorem euclidean_norm_one (v : Fin d → ℝ) (hv : dotProduct v v = 1) :
    ‖(WithLp.toLp 2 v : SpatialVector d)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 v : SpatialVector d)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial] using hv
  have hnon := norm_nonneg (WithLp.toLp 2 v : SpatialVector d)
  nlinarith

/-- Source continuity and strict Reynolds positivity determine one finite
tagged partition and the same frozen spectral data on its native box index.
The source quarter-margin and trace comparison hold throughout each closed
cell. No cutoff, frequency, regular eigenvector selection or analytic
conclusion is supplied as a hypothesis. -/
theorem exists_adapted_spectral_partition
    (hd : 1 < d) (a c : ℝ) (hac : a < c)
    (b : ℝ × Torus d → SpatialVector d)
    (hb : ContinuousOn b (Icc a c ×ˢ (univ : Set (Torus d))))
    (W : ℝ × Torus d → Matrix (Fin d) (Fin d) ℝ)
    (hW : ContinuousOn W (Icc a c ×ˢ (univ : Set (Torus d))))
    (hR : ∀ p ∈ Icc a c ×ˢ (univ : Set (Torus d)),
      (reynoldsStress (fun i => b p i) (W p)).PosDef) :
    ∃ π : TaggedPrepartition (cylinderBox d a c hac),
      ∃ (n k w : ↑π.boxes → SpatialVector d)
        (Rbar : ↑π.boxes → Matrix (Fin d) (Fin d) ℝ)
        (eigenvalue ρ : ↑π.boxes → ℝ),
        π.IsPartition ∧ π.IsHenstock ∧
        (∀ J : ↑π.boxes,
          let q := coordinateEquiv d (π.tag J.val)
          w J = b (q.1, torusProjection d q.2) ∧
          Rbar J = reynoldsStress (fun i => b (q.1, torusProjection d q.2) i)
            (W (q.1, torusProjection d q.2)) ∧
          (Rbar J).PosDef ∧
          ‖n J‖ = 1 ∧ ‖k J‖ = 1 ∧ inner ℝ (n J) (k J) = 0 ∧
          (Rbar J).mulVec (n J : Fin d → ℝ) = eigenvalue J • (n J : Fin d → ℝ) ∧
          0 < eigenvalue J ∧ Matrix.trace (Rbar J) / (d : ℝ) ≤ eigenvalue J ∧
          0 < ρ J ∧ (ρ J) ^ 2 = eigenvalue J / 2) ∧
        (∀ J : ↑π.boxes, ∀ p ∈ closedCell J.val,
          (∀ r : ℝ, |r| ≤ ρ J → ∀ ξ : SpatialVector d,
            (1 / 4 : ℝ) * dotProduct ξ ((Rbar J).mulVec ξ) ≤
              dotProduct ξ ((reynoldsStress
                ((fun i => b (p.1, torusProjection d p.2) i) +
                  velocityIncrement (fun i => n J i) r)
                (W (p.1, torusProjection d p.2) +
                  momentIncrement (fun i => w J i) (fun i => n J i) r)).mulVec ξ)) ∧
          (1 / 2 : ℝ) * Matrix.trace
            (reynoldsStress (fun i => b (p.1, torusProjection d p.2) i)
              (W (p.1, torusProjection d p.2))) ≤ Matrix.trace (Rbar J)) ∧
        (∀ J ∈ π, IsOpen (openCell J) ∧ closure (openCell J) = closedCell J ∧
          IsCompact (closure (openCell J))) ∧
        Set.Pairwise (π.boxes : Set (Box (Fin (d + 1))))
          (fun J K => Disjoint (openCell J) (openCell K)) ∧
        (⋃ J ∈ π.boxes, openCell J) =ᵐ[volume] closedCell (cylinderBox d a c hac) := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0, lt_trans Nat.zero_lt_one hd⟩⟩
  let B : LocalizedStress.SpaceTime d → SpatialVector d := clampedLift a c b
  let A : LocalizedStress.SpaceTime d → Matrix (Fin d) (Fin d) ℝ := clampedLift a c W
  let R (p : LocalizedStress.SpaceTime d) := reynoldsStress (B p : Fin d → ℝ) (A p)
  have hB : Continuous B := clampedLift_continuous a c hac.le b hb
  have hA : Continuous A := clampedLift_continuous a c hac.le W hW
  have hR' (p : LocalizedStress.SpaceTime d) : (R p).PosDef := by
    exact hR (max a (min c p.1), torusProjection d p.2)
      ⟨⟨le_max_left _ _, max_le hac.le (min_le_left _ _)⟩, mem_univ _⟩
  have hspec (p : LocalizedStress.SpaceTime d) :
      ∃ (v : Fin d → ℝ) (eigenvalue : ℝ),
        dotProduct v v = 1 ∧ (R p).mulVec v = eigenvalue • v ∧
          0 < eigenvalue ∧ Matrix.trace (R p) / (d : ℝ) ≤ eigenvalue := by
    simpa only [Fintype.card_fin] using exists_unit_eigenvector_trace_le (hR' p)
  choose n₀ eigenvalue₀ hn₀ heig₀ hEigenPos₀ htrace₀ using hspec
  have hperp (p : LocalizedStress.SpaceTime d) :
      ∃ k : Fin d → ℝ, dotProduct k k = 1 ∧ dotProduct (n₀ p) k = 0 :=
    PerpendicularDirection.exists_unit_perpendicular hd (n₀ p) (hn₀ p)
  choose k₀ hk₀ hnk₀ using hperp
  let radius (p : LocalizedStress.SpaceTime d) := Real.sqrt (eigenvalue₀ p / 2)
  have hradius (p : LocalizedStress.SpaceTime d) : 0 < radius p :=
    Real.sqrt_pos.mpr (half_pos (hEigenPos₀ p))
  have hradiusSq (p : LocalizedStress.SpaceTime d) :
      (radius p) ^ 2 = eigenvalue₀ p / 2 :=
    Real.sq_sqrt (half_pos (hEigenPos₀ p)).le
  let U (q : LocalizedStress.SpaceTime d) : Set (LocalizedStress.SpaceTime d) :=
    {p | (∀ r : ℝ, |r| ≤ radius q → ∀ ξ : SpatialVector d,
      (1 / 4 : ℝ) * dotProduct ξ ((R q).mulVec ξ) ≤
        dotProduct ξ ((reynoldsStress
          ((B p : Fin d → ℝ) + velocityIncrement (n₀ q) r)
          (A p + momentIncrement (B q : Fin d → ℝ) (n₀ q) r)).mulVec ξ)) ∧
      (1 / 2 : ℝ) * Matrix.trace (R p) ≤ Matrix.trace (R q)}
  have hU (q : LocalizedStress.SpaceTime d) : U q ∈ 𝓝 q :=
    FrozenStressMargin.eventually_quarter_margin_and_trace B A q
      hB.continuousAt hA.continuousAt (n₀ q) (eigenvalue₀ q) (radius q)
      (hR' q) (hn₀ q) (heig₀ q) (hradius q).le (hradiusSq q).le
  obtain ⟨π, hpart, hHenstock, hsub, hgeom, hdisjoint, hcover⟩ :=
    SpaceTimeCoordinates.exists_adapted_partition (cylinderBox d a c hac) U
      (fun p _ => mem_nhdsWithin_of_mem_nhds (hU p))
  let tag (J : ↑π.boxes) := coordinateEquiv d (π.tag J.val)
  let n (J : ↑π.boxes) : SpatialVector d := WithLp.toLp 2 (n₀ (tag J))
  let k (J : ↑π.boxes) : SpatialVector d := WithLp.toLp 2 (k₀ (tag J))
  let w (J : ↑π.boxes) := B (tag J)
  let Rbar (J : ↑π.boxes) := R (tag J)
  let eigenvalue (J : ↑π.boxes) := eigenvalue₀ (tag J)
  let ρ (J : ↑π.boxes) := radius (tag J)
  have htime (p : LocalizedStress.SpaceTime d)
      (hp : p ∈ closedCell (cylinderBox d a c hac)) : p.1 ∈ Icc a c := by
    rw [closedCell_cylinderBox a c hac] at hp
    exact hp.1
  have htagTime (J : ↑π.boxes) : (tag J).1 ∈ Icc a c := by
    apply htime
    change (coordinateEquiv d).symm (coordinateEquiv d (π.tag J.val)) ∈
      Box.Icc (cylinderBox d a c hac)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using π.tag_mem_Icc J.val
  have hB_eq (p : LocalizedStress.SpaceTime d) (hp : p.1 ∈ Icc a c) :
      B p = b (p.1, torusProjection d p.2) := clampedLift_eq_of_mem a c b p hp
  have hA_eq (p : LocalizedStress.SpaceTime d) (hp : p.1 ∈ Icc a c) :
      A p = W (p.1, torusProjection d p.2) := clampedLift_eq_of_mem a c W p hp
  refine ⟨π, n, k, w, Rbar, eigenvalue, ρ, hpart, hHenstock, ?_, ?_,
    hgeom, hdisjoint, hcover⟩
  · intro J
    have hBtag := hB_eq (tag J) (htagTime J)
    have hAtag := hA_eq (tag J) (htagTime J)
    refine ⟨hBtag, ?_, hR' (tag J), euclidean_norm_one _ (hn₀ (tag J)),
      euclidean_norm_one _ (hk₀ (tag J)), ?_, heig₀ (tag J), hEigenPos₀ (tag J),
      htrace₀ (tag J), hradius (tag J), hradiusSq (tag J)⟩
    · change reynoldsStress (B (tag J) : Fin d → ℝ) (A (tag J)) = _
      rw [hBtag, hAtag]
    · change inner ℝ (WithLp.toLp 2 (n₀ (tag J))) (WithLp.toLp 2 (k₀ (tag J))) = 0
      simp only [EuclideanSpace.inner_toLp_toLp, star_trivial]
      exact (dotProduct_comm _ _).trans (hnk₀ (tag J))
  · intro J p hp
    have hpOuter : p ∈ closedCell (cylinderBox d a c hac) := by
      change (coordinateEquiv d).symm p ∈ Box.Icc (cylinderBox d a c hac)
      exact (Box.le_iff_Icc.mp (π.toPrepartition.le_of_mem J.property)) hp
    have hpTime := htime p hpOuter
    have hlocal := hsub J.val J.property hp
    have hmargin := hlocal.1
    have htrace := hlocal.2
    constructor
    · intro r hr ξ
      have h := hmargin r hr ξ
      change (1 / 4 : ℝ) * dotProduct ξ ((Rbar J).mulVec ξ) ≤
        dotProduct ξ ((reynoldsStress
          ((B p : Fin d → ℝ) + velocityIncrement (fun i => n J i) r)
          (A p + momentIncrement (fun i => w J i) (fun i => n J i) r)).mulVec ξ) at h
      rw [hB_eq p hpTime, hA_eq p hpTime] at h
      exact h
    · change (1 / 2 : ℝ) * Matrix.trace (reynoldsStress (B p : Fin d → ℝ) (A p)) ≤
        Matrix.trace (Rbar J) at htrace
      rw [hB_eq p hpTime, hA_eq p hpTime] at htrace
      exact htrace

end AdmissibleEuler.AdaptedSpectralPartition

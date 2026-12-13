module

public import AdmissibleEuler.TimeSeparatedTests
import Mathlib.Tactic.Linarith

/-!
# Compact time cutoffs of finite-cylinder C¹ fields

The strong field in the source weak–strong uniqueness statement is C¹
only on its closed time cylinder. Multiplying it by a smooth scalar test
compactly supported in the interior produces a globally C¹ periodic field.
Its off-cylinder values are irrelevant: near every exterior point the
cutoff vanishes identically. The actual temporal and spatial product rules,
compact support and divergence preservation are proved for that same field.

These are the finite-cylinder preparation lemmas for smooth test density.
They do not assume a global C¹ extension or a smooth strong solution.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.C1TestDensity

open Set Filter Function
open scoped ContDiff Topology BigOperators

variable {d : ℕ}

section Cutoff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A scalar time cutoff of the actual finite-cylinder field. No chosen
extension occurs in the definition; off-cylinder values are multiplied by
zero under the support hypotheses below. -/
def cutoffField (χ : ℝ → ℝ) (U : ℝ → Torus d → F) : ℝ → Torus d → F :=
  fun t x => χ t • U t x

/-- The spatial slice of a C¹ field on the closed cylinder is C¹ at the
endpoints as well. This uses only derivatives in the unrestricted space
coordinate. -/
theorem contDiff_space_of_cylinder
    (U : ℝ → Torus d → F) (T : ℝ)
    (hU : ContDiffOn ℝ 1
      (fun p : ℝ × SpatialVector d => U p.1 (torusProjection d p.2))
      (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d))))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ContDiff ℝ 1 (fun x : SpatialVector d => U t (torusProjection d x)) := by
  apply contDiffOn_univ.mp
  exact hU.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨ht, mem_univ x⟩)

/-- At an interior source time, the ordinary derivative of each time
slice exists. No derivative of the arbitrary exterior extension is used.
-/
theorem contDiffAt_time_of_cylinder
    (U : ℝ → Torus d → F) (T : ℝ)
    (hU : ContDiffOn ℝ 1
      (fun p : ℝ × SpatialVector d => U p.1 (torusProjection d p.2))
      (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d))))
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (x : Torus d) :
    ContDiffAt ℝ 1 (fun s : ℝ => U s x) t := by
  have hnhds : Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d)) ∈
      𝓝 (t, torusRepresentative x) := by
    apply Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
    intro p hp
    exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩
  have hs := (hU.contDiffAt hnhds).comp t
    (contDiffAt_id.prodMk contDiffAt_const)
  simpa only [Function.comp_def, id_eq, torusProjection_representative] using hs

private theorem cutoff_eventually_zero (χ : ℝ → ℝ) {t : ℝ}
    (ht : t ∉ tsupport χ) : χ =ᶠ[𝓝 t] (fun _ => 0) := by
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds ht] with s hs
  by_contra hn
  exact hs (subset_tsupport χ hn)

/-- The compact interior time cutoff turns the finite-cylinder field into
a globally C¹ periodic field, without regularity premises outside the
original cylinder. -/
theorem cutoffField_contDiff
    (U : ℝ → Torus d → F) (T : ℝ)
    (hU : ContDiffOn ℝ 1
      (fun p : ℝ × SpatialVector d => U p.1 (torusProjection d p.2))
      (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d))))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioo (0 : ℝ) T) :
    ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => cutoffField χ U p.1 (torusProjection d p.2)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.1 ∈ tsupport χ
  · have hpt := hs hp
    have hnhds : Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d)) ∈ 𝓝 p := by
      apply Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hpt, mem_univ _⟩)
      intro q hq
      exact ⟨⟨hq.1.1.le, hq.1.2.le⟩, hq.2⟩
    have hχone : ContDiff ℝ 1 χ := hχ.of_le (by simp)
    exact (hχone.comp contDiff_fst).contDiffAt.smul (hU.contDiffAt hnhds)
  · have heq :
        (fun q : ℝ × SpatialVector d => cutoffField χ U q.1 (torusProjection d q.2))
          =ᶠ[𝓝 p] (fun _ => 0) := by
      filter_upwards [(continuous_fst.tendsto p).eventually (cutoff_eventually_zero χ hp)]
        with q hq
      simp only [cutoffField, hq, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- The full topological support has no times outside the scalar cutoff's
topological support. -/
theorem cutoffField_tsupport_subset (χ : ℝ → ℝ) (U : ℝ → Torus d → F) :
    tsupport (fun p : ℝ × Torus d => cutoffField χ U p.1 p.2) ⊆
      Prod.fst ⁻¹' tsupport χ := by
  apply closure_minimal ?_ ((isClosed_tsupport χ).preimage continuous_fst)
  intro p hp
  apply subset_tsupport χ
  intro hzero
  exact hp (by simp only [cutoffField, hzero, zero_smul])

/-- Compactness of the torus turns compact scalar time support into genuine
compact support of the same uncurried vector field. -/
theorem cutoffField_hasCompactSupport
    (χ : ℝ → ℝ) (U : ℝ → Torus d → F) (hχ : HasCompactSupport χ) :
    HasCompactSupport (fun p : ℝ × Torus d => cutoffField χ U p.1 p.2) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hχ.isCompact.prod (isCompact_univ : IsCompact (univ : Set (Torus d))))
  intro p hp
  exact ⟨cutoffField_tsupport_subset χ U (subset_tsupport _ hp), mem_univ p.2⟩

/-- The precise temporal product rule for the cutoff field, including
exterior times where it is locally identically zero. -/
theorem timeDerivative_cutoffField
    (U : ℝ → Torus d → F) (T : ℝ)
    (hU : ContDiffOn ℝ 1
      (fun p : ℝ × SpatialVector d => U p.1 (torusProjection d p.2))
      (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d))))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioo (0 : ℝ) T) (t : ℝ) (x : Torus d) :
    timeDerivative (cutoffField χ U) t x =
      χ t • timeDerivative U t x + deriv χ t • U t x := by
  by_cases ht : t ∈ tsupport χ
  · have hUt := (contDiffAt_time_of_cylinder U T hU t (hs ht) x).differentiableAt
      (by norm_num)
    exact (((hχ.differentiable (by simp)) t).hasDerivAt.smul
      hUt.hasDerivAt).deriv
  · have hχzero := cutoff_eventually_zero χ ht
    have hfieldzero : (fun s : ℝ => cutoffField χ U s x) =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [hχzero] with s hs
      simp only [cutoffField, hs, zero_smul]
    have hdχ : deriv χ t = 0 := by simpa only [deriv_const] using hχzero.deriv_eq
    have hdU : timeDerivative (cutoffField χ U) t x = 0 := by
      simpa only [timeDerivative, deriv_const] using hfieldzero.deriv_eq
    simp only [hdU, hχzero.eq_of_nhds, hdχ, zero_smul, add_zero]

/-- C¹ scalar multiplication commutes with the actual descended spatial
derivative. -/
theorem spatialDerivative_const_smul_c1
    (g : Torus d → F)
    (hg : ContDiff ℝ 1 (fun x : SpatialVector d => g (torusProjection d x)))
    (c : ℝ) (y : Torus d) :
    spatialDerivative (fun x => c • g x) y = c • spatialDerivative g y := by
  exact (((hg.differentiable (by norm_num)) (torusRepresentative y)).hasFDerivAt.const_smul c).fderiv

/-- The spatial product rule uses the original C¹ slice only when the
scalar is nonzero; the exterior-time assertion follows from the zero field.
-/
theorem spatialDerivative_cutoffField
    (U : ℝ → Torus d → F) (T : ℝ)
    (hU : ContDiffOn ℝ 1
      (fun p : ℝ × SpatialVector d => U p.1 (torusProjection d p.2))
      (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d))))
    (χ : ℝ → ℝ) (hs : tsupport χ ⊆ Ioo (0 : ℝ) T)
    (t : ℝ) (x : Torus d) :
    spatialDerivative (cutoffField χ U t) x = χ t • spatialDerivative (U t) x := by
  by_cases ht : t ∈ tsupport χ
  · exact spatialDerivative_const_smul_c1 (U t)
      (contDiff_space_of_cylinder U T hU t ⟨(hs ht).1.le, (hs ht).2.le⟩) (χ t) x
  · have hzero : χ t = 0 := (cutoff_eventually_zero χ ht).eq_of_nhds
    change spatialDerivative (fun y => χ t • U t y) x = χ t • spatialDerivative (U t) x
    simp only [hzero, zero_smul, spatialDerivative_const]

end Cutoff

/-- A scalar time cutoff preserves actual divergence freedom, including
outside the original cylinder where the constructed field vanishes. -/
theorem spatialDivergence_cutoffField_eq_zero
    (U : ℝ → Torus d → SpatialVector d) (T : ℝ)
    (hU : ContDiffOn ℝ 1
      (fun p : ℝ × SpatialVector d => U p.1 (torusProjection d p.2))
      (Icc (0 : ℝ) T ×ˢ (univ : Set (SpatialVector d))))
    (hdiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Torus d, spatialDivergence (U t) x = 0)
    (χ : ℝ → ℝ) (hs : tsupport χ ⊆ Ioo (0 : ℝ) T)
    (t : ℝ) (x : Torus d) :
    spatialDivergence (cutoffField χ U t) x = 0 := by
  by_cases ht : t ∈ tsupport χ
  · have htrace : spatialDivergence (cutoffField χ U t) x =
        χ t * spatialDivergence (U t) x := by
      unfold spatialDivergence
      rw [spatialDerivative_cutoffField U T hU χ hs]
      simp only [ContinuousLinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.mul_sum]
    rw [htrace, hdiv t ⟨(hs ht).1.le, (hs ht).2.le⟩ x, mul_zero]
  · have hzero : χ t = 0 := (cutoff_eventually_zero χ ht).eq_of_nhds
    change spatialDivergence (fun y => χ t • U t y) x = 0
    simp only [hzero, zero_smul, spatialDivergence_const]

end AdmissibleEuler.C1TestDensity

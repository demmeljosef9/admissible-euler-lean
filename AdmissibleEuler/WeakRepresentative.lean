module

public import AdmissibleEuler.DenseWeakContinuity
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.Bases

/-!
# Reconstructing the actual weakly continuous representative

Suppose an almost-everywhere bounded Hilbert-space-valued path has a
continuous representative for each pairing with a norm-dense linear test
space. The scalar representatives may initially have different exceptional
null sets. Continuity on the closed half-line propagates their almost-
everywhere linear identities and bounds to every nonnegative time,
including zero. They therefore define a bounded linear functional on the
test space at each time.

The actual dense-domain extension of that functional and the Riesz theorem
produce a Hilbert-space-valued representative with the same uniform norm
bound. A countable dense subset supplies a single exceptional null set on
which comparison with the original path is made. Continuity of all weak
pairings follows from the separately proved dense-test extension theorem.

This uses bounded-functional extension instead of weak compactness to
perform the representative selection. It does not assume a pre-existing
continuous representative. For the Euler theorem, constructing the
continuous scalar pairings from the distributional equation and proving
density of the actual smooth solenoidal test space remain separate
obligations.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler.WeakPath

open MeasureTheory Set Filter
open scoped Topology

/-- Two continuous scalar representatives equal almost everywhere on the
closed half-line agree at every point, including its initial endpoint. -/
theorem eq_on_Ici_of_continuousOn_of_ae_eq {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Ici a)) (hg : ContinuousOn g (Ici a))
    (hae : f =ᵐ[volume.restrict (Ici a)] g) :
    ∀ t ∈ Ici a, f t = g t := by
  have hle : ∀ t ∈ Ici a, ‖f t - g t‖ ≤ 0 := by
    apply AllTimeBound.le_of_ae_le_of_lowerSemicontinuousOn_Ici
      ((hf.sub hg).norm.lowerSemicontinuousOn)
    filter_upwards [hae] with t ht
    change ‖f t - g t‖ ≤ (0 : ℝ)
    simp only [ht, sub_self, norm_zero, le_refl]
  intro t ht
  apply sub_eq_zero.mp
  exact norm_eq_zero.mp (le_antisymm (hle t ht) (norm_nonneg _))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equality of real Hilbert pairings on a norm-dense set determines the
vector. The equalizer is closed in the actual norm topology. -/
theorem eq_of_inner_eq_on_dense {S : Set H} (hS : Dense S) {x y : H}
    (hpair : ∀ g ∈ S, inner ℝ x g = inner ℝ y g) : x = y := by
  apply ext_inner_right ℝ
  exact hS.induction hpair
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id))

/-- Genuine representative reconstruction from continuous dense-test
pairings. The original path is only almost-everywhere bounded. No common
null set for the supplied pairings, and no continuity of the original path,
is assumed. The reconstructed path has the same norm bound at every
nonnegative time and agrees with the original path almost everywhere. -/
theorem exists_weakly_continuous_representative
    [CompleteSpace H] [SecondCountableTopology H]
    (S : Submodule ℝ H) (hS : Dense (S : Set H))
    (u : ℝ → H) (F : S → ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ‖u t‖ ≤ M)
    (hF : ∀ g : S, ContinuousOn (F g) (Ici (0 : ℝ)))
    (hAE : ∀ g : S, F g =ᵐ[volume.restrict (Ici (0 : ℝ))]
      (fun t => inner ℝ (u t) (g : H))) :
    ∃ v : ℝ → H,
      ContinuousOn (fun t => toWeakSpace ℝ H (v t)) (Ici (0 : ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖v t‖ ≤ M) ∧
      (∀ (g : S) (t : ℝ), 0 ≤ t → inner ℝ (v t) (g : H) = F g t) ∧
      v =ᵐ[volume.restrict (Ici (0 : ℝ))] u := by
  classical
  have hadd (g h : S) : ∀ t ∈ Ici (0 : ℝ), F (g + h) t = F g t + F h t := by
    apply eq_on_Ici_of_continuousOn_of_ae_eq (hF (g + h)) ((hF g).add (hF h))
    filter_upwards [hAE (g + h), hAE g, hAE h] with t hsum hg hh
    change F (g + h) t = F g t + F h t
    rw [hsum, hg, hh]
    exact inner_add_right _ _ _
  have hsmul (c : ℝ) (g : S) :
      ∀ t ∈ Ici (0 : ℝ), F (c • g) t = c * F g t := by
    apply eq_on_Ici_of_continuousOn_of_ae_eq (hF (c • g))
      (continuousOn_const.mul (hF g))
    filter_upwards [hAE (c • g), hAE g] with t hcg hg
    change F (c • g) t = c * F g t
    rw [hcg, hg]
    exact real_inner_smul_right _ _ _
  have hbound (g : S) : ∀ t ∈ Ici (0 : ℝ), ‖F g t‖ ≤ M * ‖(g : H)‖ := by
    apply AllTimeBound.le_of_ae_le_of_lowerSemicontinuousOn_Ici
      ((hF g).norm.lowerSemicontinuousOn)
    filter_upwards [hu, hAE g] with t hut hgt
    rw [hgt]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hut (norm_nonneg _))
  let L (t : Ici (0 : ℝ)) : S →ₗ[ℝ] ℝ :=
    { toFun := fun g => F g t
      map_add' := fun g h => hadd g h t t.property
      map_smul' := fun c g => by
        simpa only [RingHom.id_apply, smul_eq_mul] using hsmul c g t t.property }
  have hdense : DenseRange S.subtype := hS.denseRange_val
  have hLbound (t : Ici (0 : ℝ)) (g : S) :
      ‖L t g‖ ≤ M * ‖S.subtype g‖ := hbound g t t.property
  let nonnegativeTime (t : ℝ) : Ici (0 : ℝ) := ⟨max t 0, le_max_right _ _⟩
  let ℓ (t : ℝ) : H →L[ℝ] ℝ := (L (nonnegativeTime t)).extendOfNorm S.subtype
  let v (t : ℝ) : H := (InnerProductSpace.toDual ℝ H).symm (ℓ t)
  have hvnorm (t : ℝ) : ‖v t‖ ≤ M := by
    change ‖(InnerProductSpace.toDual ℝ H).symm (ℓ t)‖ ≤ M
    rw [(InnerProductSpace.toDual ℝ H).symm.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hdense hM (hLbound (nonnegativeTime t))
  have hvpair (g : S) (t : ℝ) (ht : 0 ≤ t) : inner ℝ (v t) (g : H) = F g t := by
    change inner ℝ ((InnerProductSpace.toDual ℝ H).symm (ℓ t)) (g : H) = _
    rw [InnerProductSpace.toDual_symm_apply]
    change (L (nonnegativeTime t)).extendOfNorm S.subtype (S.subtype g) = F g t
    rw [LinearMap.extendOfNorm_eq hdense ⟨M, hLbound (nonnegativeTime t)⟩ g]
    change F g (max t 0) = F g t
    rw [max_eq_left ht]
  have hvcontinuous : ContinuousOn (fun t => toWeakSpace ℝ H (v t)) (Ici (0 : ℝ)) := by
    apply weak_continuousOn_of_dense_bounded v hS M (fun t _ => hvnorm t)
    intro g hg
    exact (hF (⟨g, hg⟩ : S)).congr (fun t ht => hvpair ⟨g, hg⟩ t ht)
  obtain ⟨K, hKS, hKcount, hKdense⟩ := hS.exists_countable_dense_subset
  letI : Countable K := hKcount.to_subtype
  have hAEK : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∀ g : K,
      F (⟨g.1, hKS g.property⟩ : S) t = inner ℝ (u t) g.1 :=
    ae_all_iff.mpr (fun g : K => hAE (⟨g.1, hKS g.property⟩ : S))
  have hveu : v =ᵐ[volume.restrict (Ici (0 : ℝ))] u := by
    filter_upwards [hAEK, ae_restrict_mem measurableSet_Ici] with t hkt ht
    apply eq_of_inner_eq_on_dense hKdense
    intro g hg
    exact (hvpair (⟨g, hKS hg⟩ : S) t ht).trans (hkt (⟨g, hg⟩ : K))
  exact ⟨v, hvcontinuous, fun t _ => hvnorm t, hvpair, hveu⟩

/-- If the continuous scalar representatives already encode the initial
trace, the reconstructed actual path has that same initial value. -/
theorem exists_weakly_continuous_representative_with_initial
    [CompleteSpace H] [SecondCountableTopology H]
    (S : Submodule ℝ H) (hS : Dense (S : Set H))
    (u : ℝ → H) (F : S → ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ‖u t‖ ≤ M)
    (hF : ∀ g : S, ContinuousOn (F g) (Ici (0 : ℝ)))
    (hAE : ∀ g : S, F g =ᵐ[volume.restrict (Ici (0 : ℝ))]
      (fun t => inner ℝ (u t) (g : H)))
    (u₀ : H) (hzero : ∀ g : S, F g 0 = inner ℝ u₀ (g : H)) :
    ∃ v : ℝ → H,
      ContinuousOn (fun t => toWeakSpace ℝ H (v t)) (Ici (0 : ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖v t‖ ≤ M) ∧
      (∀ (g : S) (t : ℝ), 0 ≤ t → inner ℝ (v t) (g : H) = F g t) ∧
      v =ᵐ[volume.restrict (Ici (0 : ℝ))] u ∧ v 0 = u₀ := by
  obtain ⟨v, hvcont, hvnorm, hvpair, hveu⟩ :=
    exists_weakly_continuous_representative S hS u F hM hu hF hAE
  refine ⟨v, hvcont, hvnorm, hvpair, hveu, ?_⟩
  apply eq_of_inner_eq_on_dense hS
  intro g hg
  exact (hvpair (⟨g, hg⟩ : S) 0 le_rfl).trans (hzero (⟨g, hg⟩ : S))

end AdmissibleEuler.WeakPath

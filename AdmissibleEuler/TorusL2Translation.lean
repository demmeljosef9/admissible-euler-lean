module

public import AdmissibleEuler.TorusIntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Actual spatial translations of the velocity Hilbert space

The spatial shift in source Lemma 3 acts on the existing Euclidean-valued
`L²` classes. Haar invariance supplies a linear isometry, an a.e. formula
for its representatives, and the exact translation group identities.
The action is jointly continuous in the torus shift and the `L²` norm.
Its Euclidean-shift version uses the actual quotient projection.

Smooth scalar tests translate through their periodic lifts, and their
descended spatial derivatives translate exactly. Changing variables in
the actual gradient-test integral proves preservation of the existing
solenoidal subspace. This gives a jointly continuous isometric action on
`SolenoidalL2` itself, with no restriction on the mean of a velocity and
no choice of a jointly measurable pointwise representative of a time path.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter
open scoped ContDiff Topology

variable {d : ℕ}

/-- Translation preserves the actual product Haar volume on the torus. -/
theorem measurePreserving_torusTranslate (a : Torus d) :
    MeasurePreserving (fun x : Torus d => a + x) (torusVolume d) (torusVolume d) := by
  letI : (torusVolume d).IsAddLeftInvariant := by
    change (Measure.pi (fun _ : Fin d =>
      (volume : Measure (AddCircle (1 : ℝ))))).IsAddLeftInvariant
    infer_instance
  exact measurePreserving_add_left (torusVolume d) a

/-- The spatial translation acts on actual `L²` classes as a real linear
isometry, using composition with the measure-preserving torus map. -/
def torusVelocityTranslation (a : Torus d) : VelocityL2 d →ₗᵢ[ℝ] VelocityL2 d :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : Torus d => a + x)
    (measurePreserving_torusTranslate a)

private theorem torusVelocityTranslation_apply (a : Torus d) (u : VelocityL2 d) :
    torusVelocityTranslation a u =
      Lp.compMeasurePreserving (fun x : Torus d => a + x)
        (measurePreserving_torusTranslate a) u := rfl

/-- The chosen representative of the translated class equals the shifted
original representative almost everywhere for the actual torus volume. -/
theorem torusVelocityTranslation_coeFn_ae (a : Torus d) (u : VelocityL2 d) :
    (torusVelocityTranslation a u : Torus d → SpatialVector d) =ᵐ[torusVolume d]
      fun x => u (a + x) := by
  rw [torusVelocityTranslation_apply]
  exact Lp.coeFn_compMeasurePreserving u (measurePreserving_torusTranslate a)

/-- Spatial translation preserves the genuine Hilbert-space norm. -/
theorem torusVelocityTranslation_norm (a : Torus d) (u : VelocityL2 d) :
    ‖torusVelocityTranslation a u‖ = ‖u‖ :=
  (torusVelocityTranslation a).norm_map u

/-- The translation is an isometry on the complete ambient velocity space. -/
theorem torusVelocityTranslation_isometry (a : Torus d) :
    Isometry (torusVelocityTranslation a : VelocityL2 d → VelocityL2 d) :=
  (torusVelocityTranslation a).isometry

/-- The source kinetic energy, with the Euclidean vector norm, is unchanged. -/
theorem kineticEnergy_torusVelocityTranslation (a : Torus d) (u : VelocityL2 d) :
    kineticEnergy (torusVelocityTranslation a u) = kineticEnergy u := by
  simp only [kineticEnergy, torusVelocityTranslation_norm]

/-- A zero spatial shift is the identity on the actual equivalence class. -/
theorem torusVelocityTranslation_zero (u : VelocityL2 d) :
    torusVelocityTranslation (0 : Torus d) u = u := by
  apply Lp.ext
  filter_upwards [torusVelocityTranslation_coeFn_ae (0 : Torus d) u] with x hx
  simpa only [zero_add] using hx

/-- Consecutive spatial shifts add. The a.e. formula is transported by
Haar translation, rather than applied at unverified exceptional points. -/
theorem torusVelocityTranslation_add (a b : Torus d) (u : VelocityL2 d) :
    torusVelocityTranslation (a + b) u =
      torusVelocityTranslation a (torusVelocityTranslation b u) := by
  apply Lp.ext
  filter_upwards [torusVelocityTranslation_coeFn_ae (a + b) u,
    torusVelocityTranslation_coeFn_ae a (torusVelocityTranslation b u),
    (measurePreserving_torusTranslate a).quasiMeasurePreserving.ae
      (torusVelocityTranslation_coeFn_ae b u)] with x hab ha hb
  rw [hab, ha, hb]
  congr 1
  abel

/-- The opposite shift is the exact inverse on the Hilbert-space class. -/
theorem torusVelocityTranslation_neg (a : Torus d) (u : VelocityL2 d) :
    torusVelocityTranslation a (torusVelocityTranslation (-a) u) = u := by
  rw [← torusVelocityTranslation_add, add_neg_cancel, torusVelocityTranslation_zero]

/-- Moving a spatial translation between the two Hilbert pairing slots
reverses its sign. This is the actual adjoint identity. -/
theorem torusVelocityTranslation_inner (a : Torus d) (u v : VelocityL2 d) :
    inner ℝ (torusVelocityTranslation a u) v =
      inner ℝ u (torusVelocityTranslation (-a) v) := by
  have h := (torusVelocityTranslation a).inner_map_map u
    (torusVelocityTranslation (-a) v)
  simpa only [torusVelocityTranslation_neg] using h

private def torusTranslateMap (a : Torus d) : C(Torus d, Torus d) :=
  ⟨fun x => a + x, continuous_const.add continuous_id⟩

private theorem torusTranslateMap_continuous :
    Continuous (fun a : Torus d => torusTranslateMap a) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Torus d × Torus d => p.1 + p.2)
  exact continuous_fst.add continuous_snd

/-- The action is jointly continuous in the torus shift and the actual
`L²` norm. No regularity of a pointwise velocity representative is used. -/
theorem torusVelocityTranslation_joint_continuous :
    Continuous (fun p : Torus d × VelocityL2 d => torusVelocityTranslation p.1 p.2) := by
  have h := (continuous_snd : Continuous (fun p : Torus d × VelocityL2 d => p.2)).compMeasurePreservingLp
      (torusTranslateMap_continuous.comp continuous_fst)
      (fun p => measurePreserving_torusTranslate p.1) (by norm_num)
  simp only [torusTranslateMap, ContinuousMap.coe_mk, Function.comp_def] at h
  simpa only [torusVelocityTranslation_apply] using h

/-- Small torus shifts converge strongly to the original `L²` class. -/
theorem torusVelocityTranslation_tendsto_zero (u : VelocityL2 d) :
    Tendsto (fun a : Torus d => torusVelocityTranslation a u) (𝓝 0) (𝓝 u) := by
  have hcont : Continuous (fun a : Torus d => torusVelocityTranslation a u) :=
    torusVelocityTranslation_joint_continuous.comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : Torus d => u)))
  have h := hcont.tendsto (0 : Torus d)
  simpa only [torusVelocityTranslation_zero] using h

/-- The same joint strong continuity for the Euclidean shifts appearing
in variable-scale smoothing, through the actual torus projection. -/
theorem torusVelocityTranslation_spatial_joint_continuous :
    Continuous (fun p : SpatialVector d × VelocityL2 d =>
      torusVelocityTranslation (torusProjection d p.1) p.2) :=
  torusVelocityTranslation_joint_continuous.comp
    (((torusProjection_isOpenQuotientMap d).continuous.comp continuous_fst).prodMk
      continuous_snd)

section SmoothTests

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Translating a torus test preserves smoothness of its genuine Euclidean
lift. The fixed representative of the shift is never differentiated. -/
theorem contDiff_torusLift_translate (f : Torus d → F)
    (hf : ContDiff ℝ ∞ (fun x : SpatialVector d => f (torusProjection d x)))
    (a : Torus d) :
    ContDiff ℝ ∞ (fun x : SpatialVector d => f (a + torusProjection d x)) := by
  have hshift : ContDiff ℝ ∞ (fun x : SpatialVector d => torusRepresentative a + x) :=
    contDiff_const.add contDiff_id
  have h := hf.comp hshift
  simpa only [Function.comp_def, map_add, torusProjection_representative] using h

/-- The actual descended spatial derivative commutes with every fixed
torus translation. This total-derivative identity needs no smoothness premise. -/
theorem spatialDerivative_torusTranslate (f : Torus d → F) (a y : Torus d) :
    spatialDerivative (fun x => f (a + x)) y = spatialDerivative f (a + y) := by
  calc
    _ = fderiv ℝ (fun z : SpatialVector d => f (a + torusProjection d z))
        (torusRepresentative y) := rfl
    _ = fderiv ℝ (fun z : SpatialVector d =>
        f (torusProjection d (torusRepresentative a + z))) (torusRepresentative y) := by
      congr 1
      funext z
      rw [map_add, torusProjection_representative]
    _ = fderiv ℝ (fun z : SpatialVector d => f (torusProjection d z))
        (torusRepresentative a + torusRepresentative y) :=
      fderiv_comp_add_left (𝕜 := ℝ)
        (f := fun z : SpatialVector d => f (torusProjection d z))
        (x := torusRepresentative y) (torusRepresentative a)
    _ = spatialDerivative f
        (torusProjection d (torusRepresentative a + torusRepresentative y)) :=
      (spatialDerivative_projection f _).symm
    _ = _ := by rw [map_add, torusProjection_representative, torusProjection_representative]

end SmoothTests

/-- Translation preserves the original gradient-kernel divergence condition.
All scalar tests are transported; no mean-zero condition is introduced. -/
theorem torusVelocityTranslation_mem_solenoidal (a : Torus d) (u : VelocityL2 d)
    (hu : u ∈ solenoidalSubspace d) :
    torusVelocityTranslation a u ∈ solenoidalSubspace d := by
  apply (mem_solenoidalSubspace_iff (torusVelocityTranslation a u)).mpr
  intro ψ hψ
  let ψa : Torus d → ℝ := fun y => ψ (-a + y)
  have hψa : ContDiff ℝ ∞ (fun x : SpatialVector d => ψa (torusProjection d x)) :=
    contDiff_torusLift_translate ψ hψ (-a)
  have hzero := (mem_solenoidalSubspace_iff u).mp hu ψa hψa
  calc
    _ = ∫ x : Torus d, spatialDerivative ψ x (u (a + x)) ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards [torusVelocityTranslation_coeFn_ae a u] with x hx
      rw [hx]
    _ = ∫ x : Torus d, spatialDerivative ψa (a + x) (u (a + x)) ∂torusVolume d := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [ψa, spatialDerivative_torusTranslate, neg_add_cancel_left]
    _ = ∫ y : Torus d, spatialDerivative ψa y (u y) ∂torusVolume d :=
      torus_integral_translate (fun y => spatialDerivative ψa y (u y)) a
    _ = 0 := hzero

/-- Translation preserves membership in the source space in both directions. -/
theorem torusVelocityTranslation_mem_solenoidal_iff (a : Torus d) (u : VelocityL2 d) :
    torusVelocityTranslation a u ∈ solenoidalSubspace d ↔ u ∈ solenoidalSubspace d := by
  constructor
  · intro hu
    have h := torusVelocityTranslation_mem_solenoidal (-a) (torusVelocityTranslation a u) hu
    have hinv := torusVelocityTranslation_neg (-a) u
    simp only [neg_neg] at hinv
    rwa [hinv] at h
  · exact torusVelocityTranslation_mem_solenoidal a u

/-- The same isometric action on the actual source solenoidal Hilbert space. -/
def torusSolenoidalTranslation (a : Torus d) : SolenoidalL2 d →ₗᵢ[ℝ] SolenoidalL2 d where
  toFun u := ⟨torusVelocityTranslation a (u : VelocityL2 d),
    torusVelocityTranslation_mem_solenoidal a u u.property⟩
  map_add' u v := by
    apply Subtype.ext
    exact map_add (torusVelocityTranslation a) (u : VelocityL2 d) (v : VelocityL2 d)
  map_smul' c u := by
    apply Subtype.ext
    exact map_smul (torusVelocityTranslation a) c (u : VelocityL2 d)
  norm_map' u := torusVelocityTranslation_norm a (u : VelocityL2 d)

/-- Inclusion into ambient `L²` commutes exactly with the solenoidal action. -/
theorem coe_torusSolenoidalTranslation (a : Torus d) (u : SolenoidalL2 d) :
    (torusSolenoidalTranslation a u : VelocityL2 d) =
      torusVelocityTranslation a (u : VelocityL2 d) := rfl

/-- Joint strong continuity holds on the actual solenoidal subspace as well. -/
theorem torusSolenoidalTranslation_joint_continuous :
    Continuous (fun p : Torus d × SolenoidalL2 d => torusSolenoidalTranslation p.1 p.2) := by
  have h : Continuous (fun p : Torus d × SolenoidalL2 d =>
      torusVelocityTranslation p.1 (p.2 : VelocityL2 d)) :=
    torusVelocityTranslation_joint_continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact h.subtype_mk (fun p =>
    torusVelocityTranslation_mem_solenoidal p.1 p.2 p.2.property)

end AdmissibleEuler

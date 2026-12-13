module

public import AdmissibleEuler.TorusC1Calculus
public import AdmissibleEuler.GalerkinTestFunctions
import Mathlib.Tactic.Abel

/-!
# Actual space-time and L² derivatives from a C¹ periodic lift

A globally C¹ lift gives continuous descended fields and continuous actual
time and spatial derivatives. Each hypothesis is the raw first-order
`ContDiff` assertion; no new regularity predicate is introduced.

The actual continuous-map path is the primitive of its continuous pointwise
time derivative. This proves differentiation in the uniform norm, and
composition with the existing continuous-map-to-L² embedding proves the
actual Hilbert-space derivative. The derivative path is norm continuous.
No second derivative or higher regularity is used.

These are global helper statements for actual fields whose C¹ regularity
has been proved. A compact interior cutoff of a finite-cylinder C¹ source
field can supply that hypothesis; this module imposes no extension premise
on a finite-cylinder source theorem.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped ContDiff Topology

section Regularity

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A C¹ space-time lift restricts to a C¹ spatial lift at each real time. -/
theorem contDiff_space_of_c1_spaceTimeLift (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) (t : ℝ) :
    ContDiff ℝ 1 (fun x : SpatialVector d => φ t (torusProjection d x)) := by
  exact ContDiff.comp₂ hφ contDiff_const contDiff_id

/-- A C¹ space-time lift restricts to a C¹ function of time at each torus
point. The spatial representative is fixed throughout this composition. -/
theorem contDiff_time_of_c1_spaceTimeLift (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) (y : Torus d) :
    ContDiff ℝ 1 (fun t : ℝ => φ t y) := by
  have hslice : ContDiff ℝ 1 (fun t : ℝ =>
      φ t (torusProjection d (torusRepresentative y))) :=
    ContDiff.comp₂ hφ contDiff_id contDiff_const
  simpa only [torusProjection_representative] using hslice

/-- Joint continuity descends from the actual C¹ space-time lift. -/
theorem continuous_of_contDiff_spaceTimeLift_c1 (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) :
    Continuous (fun p : ℝ × Torus d => φ p.1 p.2) := by
  apply (spaceTimeProjection_isOpenQuotientMap d).continuous_comp_iff.mp
  exact hφ.continuous

/-- The existing `timeDerivative` is the actual derivative of each time
slice under the raw C¹ space-time lift hypothesis. -/
theorem timeDerivative_hasDerivAt_c1 (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2)))
    (t : ℝ) (y : Torus d) :
    HasDerivAt (fun s : ℝ => φ s y) (timeDerivative φ t y) t := by
  exact (((contDiff_time_of_c1_spaceTimeLift φ hφ y).differentiable (by simp)) t).hasDerivAt

/-- Joint continuity of the actual time derivative follows from the jointly
C¹ lift and the open quotient map. -/
theorem timeDerivative_joint_continuous_c1 (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) :
    Continuous (fun p : ℝ × Torus d ↦ timeDerivative φ p.1 p.2) := by
  have hfamily : ContDiff ℝ 1
      (fun p : (ℝ × SpatialVector d) × ℝ ↦
        φ p.2 (torusProjection d p.1.2)) :=
    ContDiff.comp₂ hφ contDiff_snd contDiff_fst.snd
  have hpartial : Continuous (fun p : ℝ × SpatialVector d ↦
      fderiv ℝ (fun s : ℝ ↦ φ s (torusProjection d p.2)) p.1) :=
    Continuous.fderiv
      (f := fun p : ℝ × SpatialVector d ↦
        fun s : ℝ ↦ φ s (torusProjection d p.2))
      (g := fun p : ℝ × SpatialVector d ↦ p.1)
      hfamily continuous_fst (by simp)
  apply (spaceTimeProjection_isOpenQuotientMap d).continuous_comp_iff.mp
  change Continuous (fun p : ℝ × SpatialVector d ↦
    timeDerivative φ p.1 (torusProjection d p.2))
  exact hpartial.clm_apply
    (continuous_const : Continuous (fun _ : ℝ × SpatialVector d ↦ (1 : ℝ)))

/-- Joint C¹ regularity of the actual space-time lift implies joint continuity
of its descended spatial derivative. No separate slice-regularity hypothesis
is imposed. -/
theorem spatialDerivative_joint_continuous_c1 (φ : ℝ → Torus d → F)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d ↦ φ p.1 (torusProjection d p.2))) :
    Continuous (fun p : ℝ × Torus d ↦ spatialDerivative (φ p.1) p.2) := by
  have hfamily : ContDiff ℝ 1
      (fun p : (ℝ × SpatialVector d) × SpatialVector d ↦
        φ p.1.1 (torusProjection d p.2)) :=
    hφ.comp₂ contDiff_fst.fst contDiff_snd
  have hpartial : Continuous (fun p : ℝ × SpatialVector d ↦
      fderiv ℝ (fun z : SpatialVector d ↦ φ p.1 (torusProjection d z)) p.2) :=
    Continuous.fderiv
      (f := fun p : ℝ × SpatialVector d ↦
        fun z : SpatialVector d ↦ φ p.1 (torusProjection d z))
      (g := fun p : ℝ × SpatialVector d ↦ p.2)
      hfamily continuous_snd (by simp)
  apply (spaceTimeProjection_isOpenQuotientMap d).continuous_comp_iff.mp
  change Continuous (fun p : ℝ × SpatialVector d ↦
    spatialDerivative (φ p.1) (torusProjection d p.2))
  simpa only [spatialDerivative_projection] using hpartial

end Regularity

private theorem hasDerivAt_const_add_intervalIntegral_real
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (D : ℝ → H) (hD : Continuous D) (v : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => v + ∫ r in (0 : ℝ)..s, D r) (D t) t := by
  have hInt : IntervalIntegrable D volume (0 : ℝ) t := hD.intervalIntegrable 0 t
  have hder : HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..s, D r) (D t) t :=
    intervalIntegral.integral_hasDerivAt_right hInt
      (hD.aestronglyMeasurable (μ := volume)).stronglyMeasurableAtFilter hD.continuousAt
  have h := (hasDerivAt_const t v).add hder
  simpa only [Pi.add_def, zero_add] using h

private theorem hasDerivAt_clm_comp_real
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => L (f s)) (L f') t := by
  have hL : HasFDerivAt (fun x : E => L x) L (f t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E) (F := F) L
  have h := (hL.comp_hasDerivAt t hf :)
  simpa only [Function.comp_def] using h

/-- The actual L²-valued path of a C¹ space-time field. -/
def c1TestL2 {d : ℕ} (φ : ℝ → Torus d → SpatialVector d)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) (t : ℝ) : VelocityL2 d :=
  ContinuousMap.toLp 2 (torusVolume d) ℝ
    (timeVectorField φ (continuous_of_contDiff_spaceTimeLift_c1 φ hφ) t)

/-- The L² class of the actual time derivative of the same field. -/
def c1TestDerivativeL2 {d : ℕ} (φ : ℝ → Torus d → SpatialVector d)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) (t : ℝ) : VelocityL2 d :=
  ContinuousMap.toLp 2 (torusVolume d) ℝ
    (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous_c1 φ hφ) t)

/-- The continuous-map path has its actual pointwise time derivative as
its Banach-space derivative. The primitive identity supplies the required
uniform topology, without an assumed uniform differentiability premise. -/
theorem timeVectorField_hasDerivAt_c1 {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) (t : ℝ) :
    HasDerivAt (timeVectorField φ (continuous_of_contDiff_spaceTimeLift_c1 φ hφ))
      (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous_c1 φ hφ) t) t := by
  let F : C(ℝ, C(Torus d, SpatialVector d)) :=
    timeVectorField φ (continuous_of_contDiff_spaceTimeLift_c1 φ hφ)
  let D : C(ℝ, C(Torus d, SpatialVector d)) :=
    timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous_c1 φ hφ)
  have hprimitive (s : ℝ) : F s = F 0 + ∫ r in (0 : ℝ)..s, D r := by
    apply ContinuousMap.ext
    intro x
    have hD : IntervalIntegrable (D : ℝ → C(Torus d, SpatialVector d))
        volume (0 : ℝ) s := D.continuous.intervalIntegrable 0 s
    have heval := (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm
      (μ := volume) hD
    have hpoint : Continuous (fun r : ℝ => timeDerivative φ r x) :=
      (timeDerivative_joint_continuous_c1 φ hφ).comp (continuous_id.prodMk continuous_const)
    have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r (_hr : r ∈ Set.uIcc (0 : ℝ) s) => timeDerivative_hasDerivAt_c1 φ hφ r x)
      (hpoint.intervalIntegrable 0 s)
    change φ s x = φ 0 x + (∫ r in (0 : ℝ)..s, D r) x
    change (∫ r in (0 : ℝ)..s, timeDerivative φ r x) =
      (∫ r in (0 : ℝ)..s, D r) x at heval
    rw [← heval, hfund]
    abel
  have hder : HasDerivAt (fun s : ℝ => F 0 + ∫ r in (0 : ℝ)..s, D r) (D t) t := by
    exact (hasDerivAt_const_add_intervalIntegral_real
      (H := C(Torus d, SpatialVector d)) D D.continuous (F 0) t :)
  have heq : (fun s : ℝ => F 0 + ∫ r in (0 : ℝ)..s, D r) = F :=
    funext fun s => (hprimitive s).symm
  rw [heq] at hder
  exact hder

/-- The actual L² path is norm continuous. -/
theorem c1TestL2_continuous {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) :
    Continuous (c1TestL2 φ hφ) :=
  (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
    (timeVectorField φ (continuous_of_contDiff_spaceTimeLift_c1 φ hφ)).continuous

/-- The path of actual derivative classes is norm continuous as well. -/
theorem c1TestDerivativeL2_continuous {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) :
    Continuous (c1TestDerivativeL2 φ hφ) :=
  (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
    (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous_c1 φ hφ)).continuous

/-- Composition with the genuine continuous-map-to-L² embedding proves
actual L² time differentiability at every time covered by the global helper
hypothesis. -/
theorem c1TestL2_hasDerivAt {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d) (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) (t : ℝ) :
    HasDerivAt (c1TestL2 φ hφ) (c1TestDerivativeL2 φ hφ t) t := by
  change HasDerivAt
    (fun s : ℝ => ContinuousMap.toLp 2 (torusVolume d) ℝ
      (timeVectorField φ (continuous_of_contDiff_spaceTimeLift_c1 φ hφ) s))
    (ContinuousMap.toLp 2 (torusVolume d) ℝ
      (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous_c1 φ hφ) t)) t
  exact (hasDerivAt_clm_comp_real
    (E := C(Torus d, SpatialVector d)) (F := VelocityL2 d)
    (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ)
    (timeVectorField_hasDerivAt_c1 φ hφ t) :)

/-- The actual C¹ field represents its spatial L² class at every time. -/
theorem c1TestL2_coeFn_ae {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) (t : ℝ) :
    (c1TestL2 φ hφ t : Torus d → SpatialVector d) =ᵐ[torusVolume d] φ t :=
  continuousFieldL2_coeFn_ae (φ t)
    (timeVectorField φ (continuous_of_contDiff_spaceTimeLift_c1 φ hφ) t).continuous

/-- The actual pointwise time derivative represents the same derivative
L² class at every time. -/
theorem c1TestDerivativeL2_coeFn_ae {d : ℕ}
    (φ : ℝ → Torus d → SpatialVector d)
    (hφ : ContDiff ℝ 1
      (fun p : ℝ × SpatialVector d => φ p.1 (torusProjection d p.2))) (t : ℝ) :
    (c1TestDerivativeL2 φ hφ t : Torus d → SpatialVector d)
      =ᵐ[torusVolume d] timeDerivative φ t :=
  continuousFieldL2_coeFn_ae (timeDerivative φ t)
    (timeVectorField (timeDerivative φ) (timeDerivative_joint_continuous_c1 φ hφ) t).continuous

end AdmissibleEuler

module

public import AdmissibleEuler.WeightedSpatialKernel
public import AdmissibleEuler.SpatialIntegrals
public import AdmissibleEuler.WeakPath
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel

/-!
# Actual spatial velocity correction from the vector-weighted kernel

The matrix correction is defined by genuine Hilbert pairings against the
continuous vector tests `Γ_r(x,·)_i e_j + Γ_r(x,·)_j e_i`. Its coordinate
formula is the ordinary torus integral of `Γ_i u_j + Γ_j u_i`, with actual
integrability for every ambient L² class. The same field is symmetric and
continuous, also for bounded weakly continuous families of input classes.

The actual continuous-test-valued kernel is Bochner integrable in its
center, with integral zero. Continuous linear pairing therefore gives zero
spatial integral in every matrix entry and hence zero integrated trace.
No density assumption, jointly chosen representative of a time path, or
replacement of the original lattice coordinate by a torus difference is
used. The source coefficient h is applied after this correction field.

Identification with the original Euclidean translation average and the
subsequent time averaging are separate construction steps.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set Filter
open scoped Topology BigOperators

variable {d : ℕ}

/-- The actual continuous vector test for one symmetric matrix entry. -/
def spatialVelocityCorrectionTest (r : Ioi (0 : ℝ)) (x : Torus d) (i j : Fin d) :
    C(Torus d, SpatialVector d) where
  toFun y := translatedWeightedSpatialKernel d (r : ℝ) x y i •
      EuclideanSpace.single j (1 : ℝ) +
    translatedWeightedSpatialKernel d (r : ℝ) x y j • EuclideanSpace.single i (1 : ℝ)
  continuous_toFun :=
    (((EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous.comp
      (translatedWeightedSpatialKernelMap d r x).continuous).smul continuous_const).add
    (((EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ).continuous.comp
      (translatedWeightedSpatialKernelMap d r x).continuous).smul continuous_const)

/-- The same continuous correction test in the actual Euclidean-valued L² space. -/
def spatialVelocityCorrectionTestL2 (r : Ioi (0 : ℝ)) (x : Torus d) (i j : Fin d) :
    VelocityL2 d :=
  ContinuousMap.toLp 2 (torusVolume d) ℝ (spatialVelocityCorrectionTest r x i j)

private theorem correctionTest_continuous (i j : Fin d) :
    Continuous (fun p : Ioi (0 : ℝ) × Torus d =>
      spatialVelocityCorrectionTest p.1 p.2 i j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hi : Continuous (fun p : (Ioi (0 : ℝ) × Torus d) × Torus d =>
      translatedWeightedSpatialKernel d (p.1.1 : ℝ) p.1.2 p.2 i) :=
    (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).continuous.comp
      (translatedWeightedSpatialKernel_positiveRadius_continuous d)
  have hj : Continuous (fun p : (Ioi (0 : ℝ) × Torus d) × Torus d =>
      translatedWeightedSpatialKernel d (p.1.1 : ℝ) p.1.2 p.2 j) :=
    (EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ).continuous.comp
      (translatedWeightedSpatialKernel_positiveRadius_continuous d)
  exact (hi.smul continuous_const).add (hj.smul continuous_const)

/-- The actual Hilbert test varies strongly continuously in radius and center. -/
theorem spatialVelocityCorrectionTestL2_continuous (i j : Fin d) :
    Continuous (fun p : Ioi (0 : ℝ) × Torus d =>
      spatialVelocityCorrectionTestL2 p.1 p.2 i j) :=
  (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).continuous.comp
    (correctionTest_continuous i j)

/-- The actual symmetric velocity correction, before multiplication by the
source smoothing parameter h. -/
def spatialVelocityCorrection (u : VelocityL2 d) (r : Ioi (0 : ℝ)) (x : Torus d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => inner ℝ u (spatialVelocityCorrectionTestL2 r x i j)

/-- The matrix correction is jointly continuous for the strong L² input,
the positive spatial radius and the actual torus center. -/
theorem spatialVelocityCorrection_joint_continuous :
    Continuous (fun p : VelocityL2 d × (Ioi (0 : ℝ) × Torus d) =>
      spatialVelocityCorrection p.1 p.2.1 p.2.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun p : VelocityL2 d × (Ioi (0 : ℝ) × Torus d) =>
    inner ℝ p.1 (spatialVelocityCorrectionTestL2 p.2.1 p.2.2 i j))
  exact continuous_fst.inner
    ((spatialVelocityCorrectionTestL2_continuous i j).comp continuous_snd)

private theorem inner_continuous_of_weak_bounded
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace X] {u b : X → H} {C : ℝ}
    (hu : Continuous (fun x => toWeakSpace ℝ H (u x)))
    (hb : Continuous b) (hbound : ∀ x, ‖u x‖ ≤ C) :
    Continuous (fun x => inner ℝ (u x) (b x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun q => inner ℝ (u q) (b q)) (𝓝 x) (𝓝 (inner ℝ (u x) (b x)))
  have hfixed : Tendsto (fun q => inner ℝ (u q) (b x)) (𝓝 x)
      (𝓝 (inner ℝ (u x) (b x))) := by
    have heval : Continuous (fun z : WeakSpace ℝ H =>
        (innerSL ℝ (b x)) ((toWeakSpace ℝ H).symm z)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (b x))
    have ht := (heval.comp hu).tendsto x
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply,
      innerSL_apply_apply, real_inner_comm] using ht
  have hsmall : Tendsto (fun q => inner ℝ (u q) (b q - b x)) (𝓝 x) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun q => C * ‖b q - b x‖)
    · exact Eventually.of_forall fun q =>
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hbound q) (norm_nonneg _))
    · simpa only [sub_self, norm_zero, mul_zero] using
        (((hb.tendsto x).sub_const (b x)).norm.const_mul C)
  have heq : (fun q => inner ℝ (u q) (b x) + inner ℝ (u q) (b q - b x)) =
      (fun q => inner ℝ (u q) (b q)) := by
    funext q
    rw [inner_sub_right]
    abel
  simpa only [heq, add_zero] using hfixed.add hsmall

/-- Actual bounded weak continuity of the input classes suffices for
pointwise joint continuity of the correction, with varying positive radius. -/
theorem spatialVelocityCorrection_continuous_of_weak_bounded
    {X : Type*} [TopologicalSpace X]
    (u : X → VelocityL2 d) (r : X → Ioi (0 : ℝ)) (x : X → Torus d)
    (hu : Continuous (fun p => toWeakSpace ℝ (VelocityL2 d) (u p)))
    (hr : Continuous r) (hx : Continuous x) (C : ℝ) (hC : ∀ p, ‖u p‖ ≤ C) :
    Continuous (fun p => spatialVelocityCorrection (u p) (r p) (x p)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun p => inner ℝ (u p)
    (spatialVelocityCorrectionTestL2 (r p) (x p) i j))
  have hargs : Continuous (fun p : X => (r p, x p)) := hr.prodMk hx
  have hcomp := (spatialVelocityCorrectionTestL2_continuous (d := d) i j).comp hargs
  have ht : Continuous (fun p => spatialVelocityCorrectionTestL2 (r p) (x p) i j) := by
    simpa only [Function.comp_def] using hcomp
  exact inner_continuous_of_weak_bounded (H := VelocityL2 d) (u := u)
    (b := fun p => spatialVelocityCorrectionTestL2 (r p) (x p) i j) hu ht hC

/-- The correction for a fixed actual input and positive radius is a
continuous spatial matrix field. -/
theorem spatialVelocityCorrection_continuous (u : VelocityL2 d) (r : Ioi (0 : ℝ)) :
    Continuous (spatialVelocityCorrection u r) := by
  have hp : Continuous (fun x : Torus d => (u, (r, x))) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hcomp := (spatialVelocityCorrection_joint_continuous (d := d)).comp hp
  simpa only [Function.comp_def] using hcomp

/-- The same correction bundled as an actual continuous matrix field. -/
def spatialVelocityCorrectionMap (r : Ioi (0 : ℝ)) (u : VelocityL2 d) :
    C(Torus d, Matrix (Fin d) (Fin d) ℝ) where
  toFun := spatialVelocityCorrection u r
  continuous_toFun := spatialVelocityCorrection_continuous u r

private theorem inner_correctionTest (r : Ioi (0 : ℝ)) (x y : Torus d)
    (i j : Fin d) (v : SpatialVector d) :
    inner ℝ v (spatialVelocityCorrectionTest r x i j y) =
      translatedWeightedSpatialKernel d (r : ℝ) x y i * v j +
        translatedWeightedSpatialKernel d (r : ℝ) x y j * v i := by
  change inner ℝ v
    (translatedWeightedSpatialKernel d (r : ℝ) x y i • EuclideanSpace.single j (1 : ℝ) +
      translatedWeightedSpatialKernel d (r : ℝ) x y j • EuclideanSpace.single i (1 : ℝ)) = _
  simp [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]

/-- The genuine Hilbert pairing is the literal source correction integral
for any fixed L² class, and its coordinate integrand is genuinely integrable. -/
theorem spatialVelocityCorrection_coordinate_integral (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (x : Torus d) (i j : Fin d) :
    Integrable (fun y : Torus d =>
      translatedWeightedSpatialKernel d (r : ℝ) x y i * u y j +
        translatedWeightedSpatialKernel d (r : ℝ) x y j * u y i) (torusVolume d) ∧
    spatialVelocityCorrection u r x i j =
      ∫ y : Torus d,
        translatedWeightedSpatialKernel d (r : ℝ) x y i * u y j +
          translatedWeightedSpatialKernel d (r : ℝ) x y j * u y i ∂torusVolume d := by
  have hi := velocity_inner_continuous_integrable u
    (spatialVelocityCorrectionTest r x i j) (spatialVelocityCorrectionTest r x i j).continuous
  have heq := inner_continuousFieldL2_eq_integral u
    (spatialVelocityCorrectionTest r x i j) (spatialVelocityCorrectionTest r x i j).continuous
  simp only [inner_correctionTest] at hi heq
  exact ⟨hi, heq⟩

/-- The correction matrix is symmetric for the same actual velocity class. -/
theorem spatialVelocityCorrection_symmetric (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (x : Torus d) :
    (spatialVelocityCorrection u r x).transpose = spatialVelocityCorrection u r x := by
  ext i j
  have ht : spatialVelocityCorrectionTest r x j i = spatialVelocityCorrectionTest r x i j := by
    apply ContinuousMap.ext
    intro y
    exact add_comm _ _
  change inner ℝ u (ContinuousMap.toLp 2 (torusVolume d) ℝ
      (spatialVelocityCorrectionTest r x j i)) =
    inner ℝ u (ContinuousMap.toLp 2 (torusVolume d) ℝ
      (spatialVelocityCorrectionTest r x i j))
  rw [ht]

private theorem correctionTest_integrable (r : Ioi (0 : ℝ)) (i j : Fin d) :
    Integrable (fun x : Torus d => spatialVelocityCorrectionTest r x i j) (torusVolume d) := by
  have hargs : Continuous (fun x : Torus d => (r, x)) :=
    continuous_const.prodMk continuous_id
  have hcomp := (correctionTest_continuous (d := d) i j).comp hargs
  have hc : Continuous (fun x : Torus d => spatialVelocityCorrectionTest r x i j) := by
    simpa only [Function.comp_def] using hcomp
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

private theorem weightedKernel_coordinate_integral_center (r : Ioi (0 : ℝ))
    (y : Torus d) (i : Fin d) :
    (∫ x : Torus d, translatedWeightedSpatialKernel d (r : ℝ) x y i ∂torusVolume d) = 0 := by
  have heq := (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).integral_comp_comm
    (translatedWeightedSpatialKernel_center_integrable d r.property y)
  rw [translatedWeightedSpatialKernel_integral_center_eq_zero d r.property y,
    map_zero] at heq
  exact heq

private theorem correctionTest_integral_eq_zero (r : Ioi (0 : ℝ)) (i j : Fin d) :
    (∫ x : Torus d, spatialVelocityCorrectionTest r x i j ∂torusVolume d) = 0 := by
  apply ContinuousMap.ext
  intro y
  rw [ContinuousMap.integral_apply (correctionTest_integrable r i j)]
  change (∫ x : Torus d,
    translatedWeightedSpatialKernel d (r : ℝ) x y i • EuclideanSpace.single j (1 : ℝ) +
      translatedWeightedSpatialKernel d (r : ℝ) x y j • EuclideanSpace.single i (1 : ℝ)
    ∂torusVolume d) = 0
  have hi : Integrable (fun x : Torus d =>
      translatedWeightedSpatialKernel d (r : ℝ) x y i) (torusVolume d) :=
    (EuclideanSpace.proj i : SpatialVector d →L[ℝ] ℝ).integrable_comp
      (translatedWeightedSpatialKernel_center_integrable d r.property y)
  have hj : Integrable (fun x : Torus d =>
      translatedWeightedSpatialKernel d (r : ℝ) x y j) (torusVolume d) :=
    (EuclideanSpace.proj j : SpatialVector d →L[ℝ] ℝ).integrable_comp
      (translatedWeightedSpatialKernel_center_integrable d r.property y)
  rw [integral_add (hi.smul_const _) (hj.smul_const _), integral_smul_const,
    integral_smul_const, weightedKernel_coordinate_integral_center,
    weightedKernel_coordinate_integral_center, zero_smul, zero_smul, add_zero]

/-- Every spatial entry of the actual correction is genuinely integrable. -/
theorem spatialVelocityCorrection_coordinate_integrable (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (i j : Fin d) :
    Integrable (fun x : Torus d => spatialVelocityCorrection u r x i j) (torusVolume d) := by
  have hi := (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).integrable_comp
    (correctionTest_integrable r i j)
  exact (innerSL ℝ u).integrable_comp hi

/-- The actual zero first moment of the same kernel makes the spatial
integral of every correction entry exactly zero. -/
theorem spatialVelocityCorrection_coordinate_integral_eq_zero (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) (i j : Fin d) :
    (∫ x : Torus d, spatialVelocityCorrection u r x i j ∂torusVolume d) = 0 := by
  have hi := correctionTest_integrable r i j
  have hL := (ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).integrable_comp hi
  have hLpZero : (∫ x : Torus d, spatialVelocityCorrectionTestL2 r x i j ∂torusVolume d) = 0 := by
    change (∫ x : Torus d, ContinuousMap.toLp 2 (torusVolume d) ℝ
      (spatialVelocityCorrectionTest r x i j) ∂torusVolume d) = 0
    rw [(ContinuousMap.toLp (E := SpatialVector d) 2 (torusVolume d) ℝ).integral_comp_comm hi,
      correctionTest_integral_eq_zero, map_zero]
  change (∫ x : Torus d, (innerSL ℝ u) (spatialVelocityCorrectionTestL2 r x i j)
    ∂torusVolume d) = 0
  have htest : Integrable (fun x : Torus d => spatialVelocityCorrectionTestL2 r x i j)
      (torusVolume d) := hL
  calc
    _ = (innerSL ℝ u) (∫ x : Torus d, spatialVelocityCorrectionTestL2 r x i j
        ∂torusVolume d) := (innerSL ℝ u).integral_comp_comm htest
    _ = 0 := by rw [hLpZero, map_zero]

/-- The literal matrix trace is genuinely integrable by its finite diagonal sum. -/
theorem spatialVelocityCorrection_trace_integrable (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) :
    Integrable (fun x : Torus d => Matrix.trace (spatialVelocityCorrection u r x))
      (torusVolume d) := by
  change Integrable (fun x : Torus d => ∑ i : Fin d, spatialVelocityCorrection u r x i i)
    (torusVolume d)
  exact integrable_finsetSum Finset.univ
    (fun i _ => spatialVelocityCorrection_coordinate_integrable u r i i)

/-- The source velocity correction contributes exactly zero integrated trace. -/
theorem spatialVelocityCorrection_trace_integral_eq_zero (u : VelocityL2 d)
    (r : Ioi (0 : ℝ)) :
    (∫ x : Torus d, Matrix.trace (spatialVelocityCorrection u r x) ∂torusVolume d) = 0 := by
  change (∫ x : Torus d, ∑ i : Fin d, spatialVelocityCorrection u r x i i ∂torusVolume d) = 0
  rw [integral_finsetSum Finset.univ
    (fun i _ => spatialVelocityCorrection_coordinate_integrable u r i i)]
  simp only [spatialVelocityCorrection_coordinate_integral_eq_zero, Finset.sum_const_zero]

end AdmissibleEuler

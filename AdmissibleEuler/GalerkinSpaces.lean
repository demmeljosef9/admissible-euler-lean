module

public import AdmissibleEuler.SmoothSolenoidal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Actual finite-dimensional solenoidal Fourier spaces

For a finite set of frequencies, complex coefficient arrays form a genuine
finite-dimensional real vector space. The transverse coefficient equations
define a real submodule. Its linear image consists of actual smooth,
pointwise divergence-free real Fourier fields embedded in the existing
solenoidal L² space H. Thus finite dimensionality and smoothness are proved
for the constructed spaces, rather than supplied as hypotheses.

The sequence uses symmetric integer frequency boxes. These replace the
paper's spherical frequency cutoff; they retain frequency zero, are nested,
and exhaust every finite set of frequencies. Orthogonal projection onto
the resulting actual subspaces is norm decreasing and converges strongly
to the identity, by comparison with the proved Fourier approximations.

No Galerkin vector field, ODE solution, nonlinear limit, or existence of a
subsolution is asserted in this module.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Filter Set
open scoped BigOperators ContDiff ENNReal Topology

/-- Finite complex coefficient arrays, regarded as a real vector space. -/
abbrev FourierCoefficientArray {d : ℕ} (s : Finset (TorusFrequency d)) :=
  Fin d → s → ℂ

/-- Extend a finite coefficient array by zero at all other frequencies. -/
def extendFourierCoefficients {d : ℕ} (s : Finset (TorusFrequency d))
    (c : FourierCoefficientArray s) : Fin d → TorusFrequency d → ℂ := by
  classical
  exact fun i k => if hk : k ∈ s then c i ⟨k, hk⟩ else 0

/-- The actual polynomial depends only on its coefficients in the finite
frequency set. -/
theorem velocityFourierPolynomial_congr_coefficients {d : ℕ}
    (s : Finset (TorusFrequency d)) (c b : Fin d → TorusFrequency d → ℂ)
    (h : ∀ i k, k ∈ s → c i k = b i k) :
    velocityFourierPolynomial s c = velocityFourierPolynomial s b := by
  apply ContinuousMap.ext
  intro y
  change (∑ i : Fin d, realFourierCoordinate i (torusFourierPolynomial s (c i) y)) =
    ∑ i : Fin d, realFourierCoordinate i (torusFourierPolynomial s (b i) y)
  apply Finset.sum_congr rfl
  intro i _hi
  apply congrArg (realFourierCoordinate i)
  simp only [torusFourierPolynomial_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [h i k hk]

/-- Finite Fourier synthesis into actual continuous real torus fields is
linear over ℝ, including the real-part coordinate reconstruction. -/
def fourierCoefficientField {d : ℕ} (s : Finset (TorusFrequency d)) :
    FourierCoefficientArray s →ₗ[ℝ] C(Torus d, SpatialVector d) where
  toFun c := velocityFourierPolynomial s (extendFourierCoefficients s c)
  map_add' c b := by
    classical
    apply ContinuousMap.ext
    intro y
    change (∑ i : Fin d, realFourierCoordinate i
      (torusFourierPolynomial s (extendFourierCoefficients s (c + b) i) y)) =
        (∑ i : Fin d, realFourierCoordinate i
          (torusFourierPolynomial s (extendFourierCoefficients s c i) y)) +
        ∑ i : Fin d, realFourierCoordinate i
          (torusFourierPolynomial s (extendFourierCoefficients s b i) y)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [← map_add]
    apply congrArg (realFourierCoordinate i)
    simp only [torusFourierPolynomial_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [extendFourierCoefficients, dif_pos hk, Pi.add_apply, add_mul]
  map_smul' r c := by
    classical
    apply ContinuousMap.ext
    intro y
    change (∑ i : Fin d, realFourierCoordinate i
      (torusFourierPolynomial s (extendFourierCoefficients s (r • c) i) y)) =
        r • ∑ i : Fin d, realFourierCoordinate i
          (torusFourierPolynomial s (extendFourierCoefficients s c i) y)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [← map_smul]
    apply congrArg (realFourierCoordinate i)
    simp only [torusFourierPolynomial_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [extendFourierCoefficients, dif_pos hk, Pi.smul_apply, smul_mul_assoc]

/-- Every field produced by the finite coefficient map has an actual
smooth periodic Euclidean lift. -/
theorem fourierCoefficientField_contDiff_lift {d : ℕ}
    (s : Finset (TorusFrequency d)) (c : FourierCoefficientArray s) :
    ContDiff ℝ ∞ (fun x : SpatialVector d =>
      fourierCoefficientField s c (torusProjection d x)) :=
  velocityFourierPolynomial_contDiff_lift s (extendFourierCoefficients s c)

/-- The actual transverse equations, as a submodule of the finite real
coefficient space. At frequency zero the equation is identically zero. -/
def transverseFourierCoefficients {d : ℕ} (s : Finset (TorusFrequency d)) :
    Submodule ℝ (FourierCoefficientArray s) where
  carrier := {c | ∀ k : s, (∑ i : Fin d, (k.val i : ℂ) * c i k) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro c b hc hb k
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hc k, hb k, add_zero]
  smul_mem' := by
    intro r c hc k
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, hc k, smul_zero]

/-- Finite dimensionality comes from the actual finite coefficient array. -/
instance transverseFourierCoefficients_finiteDimensional {d : ℕ}
    (s : Finset (TorusFrequency d)) :
    FiniteDimensional ℝ (transverseFourierCoefficients s) := by
  infer_instance

/-- The transverse equations imply pointwise zero divergence of the
actual synthesized real field. -/
theorem fourierCoefficientField_divergence_free {d : ℕ}
    (s : Finset (TorusFrequency d)) (c : transverseFourierCoefficients s)
    (y : Torus d) : spatialDivergence (fourierCoefficientField s c) y = 0 := by
  apply velocityFourierPolynomial_divergence_free_of_transverse s
    (extendFourierCoefficients s c)
  intro k hk
  simpa only [extendFourierCoefficients, dif_pos hk] using c.property (⟨k, hk⟩ : s)

/-- Synthesis of the actual finite transverse coefficients as elements of
the already defined solenoidal Hilbert space H. -/
def fourierSynthesis {d : ℕ} (s : Finset (TorusFrequency d)) :
    transverseFourierCoefficients s →ₗ[ℝ] SolenoidalL2 d where
  toFun c :=
    ⟨continuousFieldL2 (fourierCoefficientField s c) (fourierCoefficientField s c).continuous,
      smooth_divergenceFree_mem_solenoidal (fourierCoefficientField s c)
        (fourierCoefficientField_contDiff_lift s c)
        (fourierCoefficientField_divergence_free s c)⟩
  map_add' c b := by
    apply Subtype.ext
    change (ContinuousMap.toLp 2 (torusVolume d) ℝ)
        (fourierCoefficientField s ((c : FourierCoefficientArray s) + b)) =
      (ContinuousMap.toLp 2 (torusVolume d) ℝ) (fourierCoefficientField s c) +
        (ContinuousMap.toLp 2 (torusVolume d) ℝ) (fourierCoefficientField s b)
    rw [map_add, map_add]
  map_smul' r c := by
    apply Subtype.ext
    change (ContinuousMap.toLp 2 (torusVolume d) ℝ)
        (fourierCoefficientField s (r • (c : FourierCoefficientArray s))) =
      r • (ContinuousMap.toLp 2 (torusVolume d) ℝ) (fourierCoefficientField s c)
    rw [map_smul, map_smul]

/-- The synthesized H element is the canonical L² class of the displayed
finite real Fourier field. -/
theorem fourierSynthesis_coe {d : ℕ} (s : Finset (TorusFrequency d))
    (c : transverseFourierCoefficients s) :
    (fourierSynthesis s c : VelocityL2 d) =
      continuousFieldL2 (velocityFourierPolynomial s (extendFourierCoefficients s c))
        (velocityFourierPolynomial s (extendFourierCoefficients s c)).continuous := rfl

/-- The genuine finite-mode solenoidal subspace, as the range of the
finite-dimensional synthesis map. -/
def finiteFourierSubspace {d : ℕ} (s : Finset (TorusFrequency d)) :
    Submodule ℝ (SolenoidalL2 d) :=
  (fourierSynthesis s).range

instance finiteFourierSubspace_finiteDimensional {d : ℕ}
    (s : Finset (TorusFrequency d)) :
    FiniteDimensional ℝ (finiteFourierSubspace s) := by
  unfold finiteFourierSubspace
  infer_instance

/-- Every vector in the constructed subspace has a genuine smooth,
pointwise divergence-free representative of that same L² class. -/
theorem finiteFourierSubspace_le_smooth {d : ℕ} (s : Finset (TorusFrequency d)) :
    finiteFourierSubspace s ≤ smoothSolenoidalSubmodule d := by
  rintro u ⟨c, rfl⟩
  exact ⟨fourierCoefficientField s c, fourierCoefficientField_contDiff_lift s c,
    fourierCoefficientField_divergence_free s c, rfl⟩

/-- Extending the coefficient array by zero proves actual inclusion of
finite Fourier spaces whenever their frequency sets are nested. -/
theorem finiteFourierSubspace_mono {d : ℕ}
    {s t : Finset (TorusFrequency d)} (hst : s ⊆ t) :
    finiteFourierSubspace s ≤ finiteFourierSubspace t := by
  classical
  rintro u ⟨c, rfl⟩
  let b : FourierCoefficientArray t := fun i k => extendFourierCoefficients s c i k.val
  have hb : b ∈ transverseFourierCoefficients t := by
    intro k
    by_cases hk : k.val ∈ s
    · simpa only [b, extendFourierCoefficients, dif_pos hk] using
        c.property (⟨k.val, hk⟩ : s)
    · simp only [b, extendFourierCoefficients, dif_neg hk, mul_zero, Finset.sum_const_zero]
  have hext : extendFourierCoefficients t b = extendFourierCoefficients s c := by
    funext i k
    by_cases hkt : k ∈ t
    · simp only [extendFourierCoefficients, dif_pos hkt, b]
    · have hks : k ∉ s := fun hk => hkt (hst hk)
      simp only [extendFourierCoefficients, dif_neg hkt, dif_neg hks]
  have hpoly : velocityFourierPolynomial t (extendFourierCoefficients t b) =
      velocityFourierPolynomial s (extendFourierCoefficients s c) := by
    rw [hext]
    apply ContinuousMap.ext
    intro y
    change (∑ i : Fin d, realFourierCoordinate i
        (torusFourierPolynomial t (extendFourierCoefficients s c i) y)) =
      ∑ i : Fin d, realFourierCoordinate i
        (torusFourierPolynomial s (extendFourierCoefficients s c i) y)
    apply Finset.sum_congr rfl
    intro i _hi
    apply congrArg (realFourierCoordinate i)
    simp only [torusFourierPolynomial_apply]
    exact (Finset.sum_subset hst (fun k _hkt hks => by
      simp only [extendFourierCoefficients, dif_neg hks, zero_mul])).symm
  refine ⟨⟨b, hb⟩, ?_⟩
  apply Subtype.ext
  rw [fourierSynthesis_coe, fourierSynthesis_coe]
  change (ContinuousMap.toLp 2 (torusVolume d) ℝ)
      (velocityFourierPolynomial t (extendFourierCoefficients t b)) =
    (ContinuousMap.toLp 2 (torusVolume d) ℝ)
      (velocityFourierPolynomial s (extendFourierCoefficients s c))
  rw [hpoly]

/-- The already proved finite Fourier approximation, now regarded as an
element of H by its actual solenoidal membership. -/
def solenoidalFourierApproximation {d : ℕ} (u : SolenoidalL2 d)
    (s : Finset (TorusFrequency d)) : SolenoidalL2 d :=
  ⟨velocityFourierApproximation (u : VelocityL2 d) s,
    velocityFourierApproximation_mem_solenoidal (u : VelocityL2 d) u.property s⟩

/-- The actual approximation belongs to the constructed finite space,
using the Fourier transversality theorem for u itself. -/
theorem solenoidalFourierApproximation_mem {d : ℕ} (u : SolenoidalL2 d)
    (s : Finset (TorusFrequency d)) :
    solenoidalFourierApproximation u s ∈ finiteFourierSubspace s := by
  classical
  let c : FourierCoefficientArray s := fun i k => velocityFourierCoefficient (u : VelocityL2 d) i k.val
  have hc : c ∈ transverseFourierCoefficients s := by
    intro k
    exact solenoidal_velocityFourierCoefficient_transverse (u : VelocityL2 d) u.property k.val
  refine ⟨⟨c, hc⟩, ?_⟩
  apply Subtype.ext
  rw [fourierSynthesis_coe]
  have hpoly : velocityFourierPolynomial s (extendFourierCoefficients s c) =
      velocityFourierPolynomial s (velocityFourierCoefficient (u : VelocityL2 d)) := by
    apply velocityFourierPolynomial_congr_coefficients
    intro i k hk
    simp only [extendFourierCoefficients, dif_pos hk, c]
  change (ContinuousMap.toLp 2 (torusVolume d) ℝ)
      (velocityFourierPolynomial s (extendFourierCoefficients s c)) =
    (ContinuousMap.toLp 2 (torusVolume d) ℝ)
      (velocityFourierPolynomial s (velocityFourierCoefficient (u : VelocityL2 d)))
  rw [hpoly]

/-- The finite approximations converge in the inherited actual H norm. -/
theorem solenoidalFourierApproximation_tendsto {d : ℕ} (u : SolenoidalL2 d) :
    Tendsto (solenoidalFourierApproximation u) atTop (𝓝 u) :=
  tendsto_subtype_rng.mpr (velocityFourierApproximation_tendsto (u : VelocityL2 d))

/-- Symmetric integer boxes are the chosen sequence of frequency cutoffs.
They include zero even when N is zero. -/
def galerkinFrequencyBox (d N : ℕ) : Finset (TorusFrequency d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ))

theorem zero_mem_galerkinFrequencyBox (d N : ℕ) :
    (0 : TorusFrequency d) ∈ galerkinFrequencyBox d N := by
  simp [galerkinFrequencyBox]

theorem galerkinFrequencyBox_mono (d : ℕ) : Monotone (galerkinFrequencyBox d) := by
  intro N M hNM
  apply Fintype.piFinset_subset
  intro i k hk
  simp only [Finset.mem_Icc] at hk ⊢
  have hcast : (N : ℤ) ≤ (M : ℤ) := by exact_mod_cast hNM
  exact ⟨(neg_le_neg hcast).trans hk.1, hk.2.trans hcast⟩

theorem neg_mem_galerkinFrequencyBox {d N : ℕ} {k : TorusFrequency d}
    (hk : k ∈ galerkinFrequencyBox d N) : -k ∈ galerkinFrequencyBox d N := by
  simp only [galerkinFrequencyBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hk ⊢
  intro i
  have hi := hk i
  constructor <;> omega

/-- Every integer frequency lies in some box; there is no truncation of
the constant mode or restriction on the dimension. -/
theorem exists_mem_galerkinFrequencyBox {d : ℕ} (k : TorusFrequency d) :
    ∃ N : ℕ, k ∈ galerkinFrequencyBox d N := by
  obtain ⟨a, ha⟩ := (Set.finite_range k).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range k).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max b (-a))
  refine ⟨N, ?_⟩
  simp only [galerkinFrequencyBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hiA : a ≤ k i := ha ⟨i, rfl⟩
  have hiB : k i ≤ b := hb ⟨i, rfl⟩
  have hbN := (le_max_left b (-a)).trans hN.le
  have haN := (le_max_right b (-a)).trans hN.le
  constructor <;> omega

/-- The boxes eventually contain any finite frequency set, so the existing
directed finite-Fourier convergence applies to this sequence. -/
theorem galerkinFrequencyBox_tendsto (d : ℕ) :
    Tendsto (galerkinFrequencyBox d) atTop atTop := by
  classical
  have hex (s : Finset (TorusFrequency d)) : ∃ N : ℕ, s ⊆ galerkinFrequencyBox d N := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | @insert k s hk ih =>
      obtain ⟨N, hN⟩ := exists_mem_galerkinFrequencyBox k
      obtain ⟨M, hM⟩ := ih
      refine ⟨max N M, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
      · exact galerkinFrequencyBox_mono d (le_max_left N M) hN
      · exact hM.trans (galerkinFrequencyBox_mono d (le_max_right N M))
  apply tendsto_atTop.mpr
  intro s
  obtain ⟨N, hN⟩ := hex s
  exact (eventually_ge_atTop N).mono (fun M hNM =>
    hN.trans (galerkinFrequencyBox_mono d hNM))

/-- The Nth actual finite-dimensional Galerkin space inside H. -/
def galerkinSubspace (d N : ℕ) : Submodule ℝ (SolenoidalL2 d) :=
  finiteFourierSubspace (galerkinFrequencyBox d N)

instance galerkinSubspace_finiteDimensional (d N : ℕ) :
    FiniteDimensional ℝ (galerkinSubspace d N) :=
  finiteFourierSubspace_finiteDimensional (galerkinFrequencyBox d N)

theorem galerkinSubspace_mono (d : ℕ) : Monotone (galerkinSubspace d) := by
  intro N M hNM
  exact finiteFourierSubspace_mono (galerkinFrequencyBox_mono d hNM)

theorem galerkinSubspace_le_smooth (d N : ℕ) :
    galerkinSubspace d N ≤ smoothSolenoidalSubmodule d :=
  finiteFourierSubspace_le_smooth (galerkinFrequencyBox d N)

/-- Actual orthogonal projection in H onto the constructed Galerkin space.
Finite dimensionality supplies completeness of the projected subspace. -/
def galerkinProjection (d N : ℕ) : SolenoidalL2 d →L[ℝ] SolenoidalL2 d :=
  (galerkinSubspace d N).starProjection

theorem galerkinProjection_mem {d : ℕ} (N : ℕ) (u : SolenoidalL2 d) :
    galerkinProjection d N u ∈ galerkinSubspace d N :=
  (galerkinSubspace d N).starProjection_apply_mem u

theorem galerkinProjection_eq_self {d N : ℕ} {u : SolenoidalL2 d}
    (hu : u ∈ galerkinSubspace d N) : galerkinProjection d N u = u :=
  (galerkinSubspace d N).starProjection_eq_self_iff.mpr hu

theorem norm_galerkinProjection_le {d : ℕ} (N : ℕ) (u : SolenoidalL2 d) :
    ‖galerkinProjection d N u‖ ≤ ‖u‖ :=
  (galerkinSubspace d N).norm_starProjection_apply_le u

/-- Orthogonal projection is at least as accurate as every comparison
vector in the actual finite Galerkin space. -/
theorem galerkinProjection_bestApproximation {d : ℕ} (N : ℕ)
    (u w : SolenoidalL2 d) (hw : w ∈ galerkinSubspace d N) :
    ‖u - galerkinProjection d N u‖ ≤ ‖u - w‖ := by
  change ‖u - (galerkinSubspace d N).starProjection u‖ ≤ ‖u - w‖
  rw [← dist_eq_norm, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
  exact Metric.infDist_le_dist_of_mem hw

/-- The genuine orthogonal projections converge strongly to each initial
datum in H. The comparison fields are the proved finite Fourier sums. -/
theorem galerkinProjection_tendsto {d : ℕ} (u : SolenoidalL2 d) :
    Tendsto (fun N : ℕ => galerkinProjection d N u) atTop (𝓝 u) := by
  have happrox : Tendsto (fun N : ℕ =>
      solenoidalFourierApproximation u (galerkinFrequencyBox d N)) atTop (𝓝 u) :=
    (solenoidalFourierApproximation_tendsto u).comp (galerkinFrequencyBox_tendsto d)
  have hnorm : Tendsto (fun N : ℕ =>
      ‖solenoidalFourierApproximation u (galerkinFrequencyBox d N) - u‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp happrox
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun N => norm_nonneg _) _ hnorm
  intro N
  calc
    ‖galerkinProjection d N u - u‖ = ‖u - galerkinProjection d N u‖ := norm_sub_rev _ _
    _ ≤ ‖u - solenoidalFourierApproximation u (galerkinFrequencyBox d N)‖ :=
      galerkinProjection_bestApproximation N u _
        (solenoidalFourierApproximation_mem u (galerkinFrequencyBox d N))
    _ = ‖solenoidalFourierApproximation u (galerkinFrequencyBox d N) - u‖ := norm_sub_rev _ _

/-- The initial Galerkin projection obeys the source kinetic-energy bound.
-/
theorem kineticEnergy_galerkinProjection_le {d : ℕ} (N : ℕ) (u : SolenoidalL2 d) :
    kineticEnergy (galerkinProjection d N u : VelocityL2 d) ≤ kineticEnergy (u : VelocityL2 d) := by
  change (1 / 2 : ℝ) * ‖galerkinProjection d N u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2
  have hsq : ‖galerkinProjection d N u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_galerkinProjection_le N u)
  linarith only [hsq]

end AdmissibleEuler

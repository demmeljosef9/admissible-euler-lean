module

public import AdmissibleEuler

public section

open MeasureTheory Filter
open scoped BigOperators ContDiff

/-!
# Main existence, additional nonuniqueness result, and supporting specifications

This module is compiled independently of Challenge. Its exported theorems have
the same names and types as the statements in Challenge. The nonuniqueness
criterion formalizes an introductory remark as an additional result, separate
from Theorem 1.
-/

/-- Equation `reynoldscorr`, proved by the pointwise matrix calculation. -/
theorem AdmissibleEuler.stress_cancellation
    {ι : Type*} (w n : ι → ℝ) (W : Matrix ι ι ℝ) (r : ℝ) :
    W + (2 * r) • ((1 / 2 : ℝ) •
        (Matrix.vecMulVec n w + (Matrix.vecMulVec n w).transpose)) -
        Matrix.vecMulVec (w + r • n) (w + r • n) =
      (W - Matrix.vecMulVec w w) - r ^ 2 • Matrix.vecMulVec n n := by
  exact AdmissibleEuler.MatrixPerturbation.reynoldsStress_perturbation w n W r

/-- The rank-one update remains positive definite in the prescribed range. -/
theorem AdmissibleEuler.rank_one_perturbation_posDef
    {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {n : ι → ℝ} {eigenvalue r : ℝ}
    (hn : dotProduct n n = 1)
    (heig : R.mulVec n = eigenvalue • n)
    (hr : r ^ 2 ≤ eigenvalue / 2) :
    (R - r ^ 2 • Matrix.vecMulVec n n).PosDef := by
  exact AdmissibleEuler.MatrixPerturbation.rankOne_sub_posDef hR hn heig hr

/-- Construct the unit eigenpair and derive positivity for all allowed amplitudes. -/
theorem AdmissibleEuler.exists_positive_stress_perturbation
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (W : Matrix ι ι ℝ)
    (hR : (W - Matrix.vecMulVec w w).PosDef) :
    ∃ (n : ι → ℝ) (eigenvalue : ℝ),
      dotProduct n n = 1 ∧
      (W - Matrix.vecMulVec w w).mulVec n = eigenvalue • n ∧
      0 < eigenvalue ∧
      Matrix.trace (W - Matrix.vecMulVec w w) / (Fintype.card ι : ℝ) ≤ eigenvalue ∧
      ∀ r : ℝ, r ^ 2 ≤ eigenvalue / 2 →
        (W + (2 * r) • ((1 / 2 : ℝ) •
          (Matrix.vecMulVec n w + (Matrix.vecMulVec n w).transpose)) -
          Matrix.vecMulVec (w + r • n) (w + r • n)).PosDef := by
  exact AdmissibleEuler.MatrixPerturbation.exists_reynoldsStress_perturbation_posDef w W hR

/-- The spatial L² norm gives exactly the kinetic-energy integral on the torus. -/
theorem AdmissibleEuler.euclidean_torus_energy_formula
    {d : ℕ}
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ)))))) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 =
      (1 / 2 : ℝ) * ∫ x : Fin d → AddCircle (1 : ℝ), ‖u x‖ ^ 2
        ∂Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ)))) := by
  exact AdmissibleEuler.kineticEnergy_eq_integral u

/-- The perpendicular unit direction used in Lemma 4 Step C exists for d>1. -/
theorem AdmissibleEuler.unit_perpendicular_exists
    {d : ℕ} (hd : 1 < d) (n : Fin d → ℝ) (hn : dotProduct n n = 1) :
    ∃ k : Fin d → ℝ, dotProduct k k = 1 ∧ dotProduct n k = 0 := by
  exact AdmissibleEuler.PerpendicularDirection.exists_unit_perpendicular hd n hn

/-- The weak-continuity step in Lemma 2 includes every time, including zero. -/
theorem AdmissibleEuler.weak_energy_bound_all_times
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℝ → H} {C : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ H (u t)) (Set.Ici 0))
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      (1 / 2 : ℝ) * ‖u t‖ ^ 2 ≤ C) :
    ∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) * ‖u t‖ ^ 2 ≤ C := by
  exact AdmissibleEuler.AllTimeBound.energy_le_of_ae_le_of_weak_continuousOn_Ici hu hae

/-- A torus lift has the same derivative at every representative of a point. -/
theorem AdmissibleEuler.torus_lift_derivative_independent
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : (Fin d → AddCircle (1 : ℝ)) → F)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : (fun i : Fin d => (x i : AddCircle (1 : ℝ))) =
      (fun i : Fin d => (y i : AddCircle (1 : ℝ)))) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) =>
      φ (fun i : Fin d => (z i : AddCircle (1 : ℝ)))) x =
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) =>
      φ (fun i : Fin d => (z i : AddCircle (1 : ℝ)))) y := by
  exact AdmissibleEuler.liftedFDeriv_eq_of_projection_eq φ hxy

/-- The actual matrix-measure defect and trace bound imply the energy bound
at every nonnegative time, through weak continuity of the actual torus L² path. -/
theorem AdmissibleEuler.measure_defect_energy_bound_all_times
    {d : ℕ}
    {u : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2
      (Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ)))))}
    {V : ℝ → Matrix (Fin d) (Fin d)
      (SignedMeasure (Fin d → AddCircle (1 : ℝ)))} {E : ℝ}
    (hu : ContinuousOn (fun t => toWeakSpace ℝ
      (Lp (EuclideanSpace ℝ (Fin d)) 2
        (Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ))))))
      (u t)) (Set.Ici 0))
    (hdefect : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      ∀ s : Set (Fin d → AddCircle (1 : ℝ)), MeasurableSet s →
        Matrix.PosSemidef (fun i j =>
          (V t i j -
            (Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ))))).withDensityᵥ
              (fun x => u t x i * u t x j)) s
          : Matrix (Fin d) (Fin d) ℝ))
    (htrace : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      (1 / 2 : ℝ) * (∑ i : Fin d, V t i i Set.univ) ≤ E) :
    ∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) * ‖u t‖ ^ 2 ≤ E := by
  exact AdmissibleEuler.kineticEnergy_le_all_times_of_measure_defect hu hdefect htrace

/-- The source main theorem and the construction's a.e. energy equality,
with all PDE meanings explicit and genuine time integrability displayed.
The datum may have arbitrary mean. Tests use the recorded smooth-extension
convention and may be nonzero at time zero. -/
theorem AdmissibleEuler.main_existence_specification
    {d : ℕ} (hd : 1 < d)
    (u₀ : AdmissibleEuler.VelocityL2 d)
    (hdiv₀ : ∀ (ψ : AdmissibleEuler.Torus d → ℝ),
      ContDiff ℝ ∞ (fun x : AdmissibleEuler.SpatialVector d =>
        ψ (AdmissibleEuler.torusProjection d x)) →
      (∫ x : AdmissibleEuler.Torus d,
        AdmissibleEuler.spatialDerivative ψ x (u₀ x)
          ∂AdmissibleEuler.torusVolume d) = 0) :
    ∃ u : ℝ → AdmissibleEuler.VelocityL2 d,
      u 0 = u₀ ∧
      ContinuousOn
        (fun t => toWeakSpace ℝ (AdmissibleEuler.VelocityL2 d) (u t))
        (Set.Ici (0 : ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ (ψ : AdmissibleEuler.Torus d → ℝ),
        ContDiff ℝ ∞ (fun x : AdmissibleEuler.SpatialVector d =>
          ψ (AdmissibleEuler.torusProjection d x)) →
        (∫ x : AdmissibleEuler.Torus d,
          AdmissibleEuler.spatialDerivative ψ x (u t x)
            ∂AdmissibleEuler.torusVolume d) = 0) ∧
      (∀ (φ : ℝ → AdmissibleEuler.Torus d → AdmissibleEuler.SpatialVector d),
        AdmissibleEuler.IsDivergenceFreeTest φ →
        let F : ℝ → ℝ := fun t =>
          ∫ x : AdmissibleEuler.Torus d,
            inner ℝ (u t x) (AdmissibleEuler.timeDerivative φ t x) +
              inner ℝ (u t x)
                (AdmissibleEuler.spatialDerivative (φ t) x (u t x))
            ∂AdmissibleEuler.torusVolume d
        IntegrableOn F (Set.Ici (0 : ℝ)) ∧
          (∫ t in Set.Ici (0 : ℝ), F t) +
            (∫ x : AdmissibleEuler.Torus d, inner ℝ (u₀ x) (φ 0 x)
              ∂AdmissibleEuler.torusVolume d) = 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        (1 / 2 : ℝ) * ‖u t‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
        (1 / 2 : ℝ) * ‖u t‖ ^ 2 = (1 / 2 : ℝ) * ‖u₀‖ ^ 2) := by
  let u₀H : AdmissibleEuler.SolenoidalL2 d :=
    ⟨u₀, (AdmissibleEuler.mem_solenoidalSubspace_iff u₀).mpr hdiv₀⟩
  obtain ⟨U, hU, hU₀, hEae⟩ :=
    AdmissibleEuler.exists_admissible_weak_euler_solution_energy_eq_ae hd u₀H
  refine ⟨fun t => (U t : AdmissibleEuler.VelocityL2 d), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg
      (fun z : AdmissibleEuler.SolenoidalL2 d => (z : AdmissibleEuler.VelocityL2 d)) hU₀
  · exact AdmissibleEuler.solenoidal_weak_continuousOn_inclusion hU.weakly_continuous
  · intro t _ht ψ hψ
    exact (AdmissibleEuler.mem_solenoidalSubspace_iff
      (U t : AdmissibleEuler.VelocityL2 d)).mp (U t).property ψ hψ
  · intro φ hφ
    exact ⟨AdmissibleEuler.weakEuler_time_integrable U φ hU.weakly_continuous hφ.1,
      hU.equation φ hφ⟩
  · intro t ht
    exact hU.energy_le t ht
  · exact hEae

@[expose] public section

noncomputable section

namespace AdmissibleEuler

/-- An admissible Euler path, stated directly in the ambient torus L² space.
Every value is distributionally divergence-free; negative-time values are
arbitrary solenoidal extensions. Initial trace, weak continuity, the genuine
integrable Euler equation and the initial-energy bound concern nonnegative
time. The initial trace and integrability are consequences of the source
definition, retained here to make the standalone statement explicit. -/
def AdmissiblePathSpecification {d : ℕ} (u₀ : VelocityL2 d)
    (u : ℝ → VelocityL2 d) : Prop :=
  (∀ t : ℝ, ∀ ψ : Torus d → ℝ,
    ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x)) →
    (∫ x : Torus d, spatialDerivative ψ x (u t x) ∂torusVolume d) = 0) ∧
  u 0 = u₀ ∧
  ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (u t)) (Set.Ici (0 : ℝ)) ∧
  (∀ φ : ℝ → Torus d → SpatialVector d, IsDivergenceFreeTest φ →
    let F : ℝ → ℝ := fun t => ∫ x : Torus d,
      inner ℝ (u t x) (timeDerivative φ t x) +
        inner ℝ (u t x) (spatialDerivative (φ t) x (u t x)) ∂torusVolume d
    IntegrableOn F (Set.Ici (0 : ℝ)) ∧
      (∫ t in Set.Ici (0 : ℝ), F t) +
        (∫ x : Torus d, inner ℝ (u₀ x) (φ 0 x) ∂torusVolume d) = 0) ∧
  ∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) * ‖u t‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2

/-- A measure-valued subsolution with energy ceiling exactly the initial
kinetic energy. Moment entries are genuine finite signed measures; positivity
and the trace bound hold a.e. in nonnegative time. Weak measurability means
a.e. measurability of every continuous-test pairing, as in the library's
recorded Lebesgue convention. The displayed time integrability is derived
from these source conditions. Negative-time velocity values are arbitrary
solenoidal extensions, and the moment has no negative-time requirements. -/
def SubsolutionSpecification {d : ℕ} (u₀ : VelocityL2 d)
    (w : ℝ → VelocityL2 d)
    (W : ℝ → Matrix (Fin d) (Fin d) (SignedMeasure (Torus d))) : Prop :=
  (∀ t : ℝ, ∀ ψ : Torus d → ℝ,
    ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x)) →
    (∫ x : Torus d, spatialDerivative ψ x (w t x) ∂torusVolume d) = 0) ∧
  w 0 = u₀ ∧
  ContinuousOn (fun t => toWeakSpace ℝ (VelocityL2 d) (w t)) (Set.Ici (0 : ℝ)) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ i j : Fin d, W t i j = W t j i) ∧
  (∀ (i j : Fin d) (f : C(Torus d, ℝ)),
    AEMeasurable (fun t => ∫ᵛ x, f x ∂•(W t i j))
      (volume.restrict (Set.Ici (0 : ℝ)))) ∧
  (∀ φ : ℝ → Torus d → SpatialVector d, IsDivergenceFreeTest φ →
    let F : ℝ → ℝ := fun t =>
      (∫ x : Torus d, inner ℝ (w t x) (timeDerivative φ t x) ∂torusVolume d) +
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ᵛ x, (spatialDerivative (φ t) x (EuclideanSpace.single j (1 : ℝ))) i
            ∂•(W t i j)
    IntegrableOn F (Set.Ici (0 : ℝ)) ∧
      (∫ t in Set.Ici (0 : ℝ), F t) +
        (∫ x : Torus d, inner ℝ (u₀ x) (φ 0 x) ∂torusVolume d) = 0) ∧
  (∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
    ∀ s : Set (Torus d), MeasurableSet s →
      Matrix.PosSemidef (fun i j =>
        (W t i j - (torusVolume d).withDensityᵥ
          (fun x => w t x i * w t x j)) s : Matrix (Fin d) (Fin d) ℝ)) ∧
  ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
    (1 / 2 : ℝ) * (∑ i : Fin d, W t i i Set.univ) ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2

/-- The standalone admissibility predicate is exactly the existing proved
solution predicate after including the solenoidal space into ambient L².
Its explicit initial trace and integrability impose no new assumptions. -/
theorem admissiblePathSpecification_iff {d : ℕ} (u₀ : SolenoidalL2 d)
    (u : ℝ → SolenoidalL2 d) :
    AdmissiblePathSpecification (u₀ : VelocityL2 d)
      (fun t => (u t : VelocityL2 d)) ↔ IsAdmissibleWeakEulerSolution u₀ u := by
  constructor
  · rintro ⟨_, _, hcont, heq, henergy⟩
    exact
      { toIsWeakEulerSolution :=
          { weakly_continuous := solenoidal_weak_continuousOn_iff.mpr hcont
            equation := fun φ hφ => (heq φ hφ).2 }
        energy_le := henergy }
  · intro hu
    refine ⟨?_, ?_, solenoidal_weak_continuousOn_inclusion hu.weakly_continuous,
      ?_, hu.energy_le⟩
    · intro t ψ hψ
      exact (mem_solenoidalSubspace_iff (u t : VelocityL2 d)).mp (u t).property ψ hψ
    · exact congrArg (fun z : SolenoidalL2 d => (z : VelocityL2 d)) hu.initial_eq
    · intro φ hφ
      exact ⟨weakEuler_time_integrable u φ hu.weakly_continuous hφ.1,
        hu.equation φ hφ⟩

/-- The standalone subsolution predicate expands the actual matrix-measure
definition at the initial-energy ceiling. Continuous-test measure pairings
become their signed-measure integrals; genuine time integrability is derived
from the existing source hypotheses. -/
theorem subsolutionSpecification_iff {d : ℕ} (u₀ : SolenoidalL2 d)
    (w : ℝ → SolenoidalL2 d) (W : ℝ → MatrixSignedMeasure d) :
    SubsolutionSpecification (u₀ : VelocityL2 d)
      (fun t => (w t : VelocityL2 d)) W ↔
      IsSubsolution u₀ (kineticEnergy (u₀ : VelocityL2 d)) w W := by
  constructor
  · rintro ⟨_, hzero, hcont, hsym, hmeas, heq, hdefect, htrace⟩
    refine
      { initial_energy_le := le_rfl
        weakly_continuous := solenoidal_weak_continuousOn_iff.mpr hcont
        initial_eq := Subtype.ext hzero
        symmetric := hsym
        weakly_measurable := ?_
        equation := ?_
        positive_defect := hdefect
        trace_bound := htrace }
    · simpa only [IsWeaklyMeasurableMoment, signedMeasurePairing_apply] using hmeas
    · intro φ hφ
      simpa only [subsolutionResidual, matrixMeasurePairing,
        signedMeasurePairing_apply, operatorTestField_apply] using (heq φ hφ).2
  · intro hw
    refine ⟨?_, ?_, solenoidal_weak_continuousOn_inclusion hw.weakly_continuous,
      hw.symmetric, ?_, ?_, hw.positive_defect, hw.trace_bound⟩
    · intro t ψ hψ
      exact (mem_solenoidalSubspace_iff (w t : VelocityL2 d)).mp (w t).property ψ hψ
    · exact congrArg (fun z : SolenoidalL2 d => (z : VelocityL2 d)) hw.initial_eq
    · simpa only [IsWeaklyMeasurableMoment, signedMeasurePairing_apply] using
        hw.weakly_measurable
    · intro φ hφ
      constructor
      · simpa only [matrixMeasurePairing, signedMeasurePairing_apply,
          operatorTestField_apply] using hw.weakForm_time_integrable φ hφ.1
      · simpa only [subsolutionResidual, matrixMeasurePairing,
          signedMeasurePairing_apply, operatorTestField_apply] using hw.equation φ hφ

/-- The introductory nonuniqueness equivalence U1 for each fixed solenoidal
datum in dimension greater than one. Two admissible paths differ as L²
classes at a nonnegative time exactly when a subsolution with the same datum
and initial-energy ceiling has strictly positive exponential energy deficit.
This does not assert nonuniqueness for every datum. -/
theorem nonuniqueness_specification
    {d : ℕ} (hd : 1 < d) (u₀ : VelocityL2 d)
    (hdiv₀ : ∀ ψ : Torus d → ℝ,
      ContDiff ℝ ∞ (fun x : SpatialVector d => ψ (torusProjection d x)) →
      (∫ x : Torus d, spatialDerivative ψ x (u₀ x) ∂torusVolume d) = 0) :
    (∃ u v : ℝ → VelocityL2 d,
      AdmissiblePathSpecification u₀ u ∧ AdmissiblePathSpecification u₀ v ∧
        ∃ t : ℝ, 0 ≤ t ∧ u t ≠ v t) ↔
    ∃ (w : ℝ → VelocityL2 d)
      (W : ℝ → Matrix (Fin d) (Fin d) (SignedMeasure (Torus d))),
      SubsolutionSpecification u₀ w W ∧
        0 < ∫ t in Set.Ici (0 : ℝ),
          Real.exp (-t) * ((1 / 2 : ℝ) * ‖u₀‖ ^ 2 - (1 / 2 : ℝ) * ‖w t‖ ^ 2) := by
  let u₀H : SolenoidalL2 d :=
    ⟨u₀, (mem_solenoidalSubspace_iff u₀).mpr hdiv₀⟩
  constructor
  · rintro ⟨u, v, hu, hv, t, ht, hne⟩
    let U : ℝ → SolenoidalL2 d :=
      fun s => ⟨u s, (mem_solenoidalSubspace_iff (u s)).mpr (hu.1 s)⟩
    let V : ℝ → SolenoidalL2 d :=
      fun s => ⟨v s, (mem_solenoidalSubspace_iff (v s)).mpr (hv.1 s)⟩
    have hU : IsAdmissibleWeakEulerSolution u₀H U :=
      (admissiblePathSpecification_iff u₀H U).mp hu
    have hV : IsAdmissibleWeakEulerSolution u₀H V :=
      (admissiblePathSpecification_iff u₀H V).mp hv
    have hneH : U t ≠ V t := by
      intro h
      exact hne (congrArg (fun z : SolenoidalL2 d => (z : VelocityL2 d)) h)
    obtain ⟨w, W, hw, hdeficit⟩ :=
      (nonunique_iff_exists_positive_deficit_subsolution hd u₀H).mp
        ⟨U, V, hU, hV, t, ht, hneH⟩
    refine ⟨fun s => (w s : VelocityL2 d), W,
      (subsolutionSpecification_iff u₀H w W).mpr hw, ?_⟩
    simpa only [energyDeficit, timeWeight, kineticEnergy] using hdeficit
  · rintro ⟨w, W, hw, hdeficit⟩
    let wH : ℝ → SolenoidalL2 d :=
      fun s => ⟨w s, (mem_solenoidalSubspace_iff (w s)).mpr (hw.1 s)⟩
    have hwH : IsSubsolution u₀H (kineticEnergy (u₀H : VelocityL2 d)) wH W :=
      (subsolutionSpecification_iff u₀H wH W).mp hw
    have hdeficitH : 0 < energyDeficit (kineticEnergy (u₀H : VelocityL2 d))
        (fun s => (wH s : VelocityL2 d)) := by
      simpa only [energyDeficit, timeWeight, kineticEnergy] using hdeficit
    obtain ⟨u, v, hu, hv, t, ht, hne⟩ :=
      (nonunique_iff_exists_positive_deficit_subsolution hd u₀H).mpr
        ⟨wH, W, hwH, hdeficitH⟩
    refine ⟨fun s => (u s : VelocityL2 d), fun s => (v s : VelocityL2 d),
      (admissiblePathSpecification_iff u₀H u).mpr hu,
      (admissiblePathSpecification_iff u₀H v).mpr hv, t, ht, ?_⟩
    intro h
    exact hne (Subtype.ext h)

end AdmissibleEuler


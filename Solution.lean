module

public import AdmissibleEuler

public section

open MeasureTheory Filter
open scoped BigOperators ContDiff

/-!
# Main existence theorem and supporting specifications

This module is compiled independently of Challenge. Its exported theorems have
the same names and types as the statements in Challenge.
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

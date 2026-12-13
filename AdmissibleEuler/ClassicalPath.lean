module

public import AdmissibleEuler.ClassicalEuler

/-!
# A continuous representative of the finite classical path on real time

Clamping the time argument extends the actual H-valued classical path by
constant endpoint values. This is a chosen continuous extension only. No
Euler equation or differentiability outside the source interval is claimed.
On the closed source interval it has exactly the original classical field
as its spatial almost-everywhere representative.
-/

@[expose] public section

noncomputable section

namespace AdmissibleEuler

open MeasureTheory Set

/-- Clamp real time into the closed source interval, including T=0. -/
def clampedSourceTime (T : ℝ) (hT : 0 ≤ T) (t : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min t T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem clampedSourceTime_continuous (T : ℝ) (hT : 0 ≤ T) :
    Continuous (clampedSourceTime T hT) :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

theorem clampedSourceTime_eq (T : ℝ) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) : clampedSourceTime T hT t = ⟨t, ht⟩ := by
  apply Subtype.ext
  simp only [clampedSourceTime, min_eq_left ht.2, max_eq_right ht.1]

/-- The source classical velocity with a constant extension at each end.
The extension is norm continuous and is used only through its source values. -/
def IsClassicalEulerSolutionOn.velocityExtension {d : ℕ} {T : ℝ}
    {U : ℝ → Torus d → SpatialVector d} {p : ℝ → Torus d → ℝ}
    (hU : IsClassicalEulerSolutionOn T U p) (hT : 0 ≤ T) : ℝ → SolenoidalL2 d :=
  fun t => hU.velocity (clampedSourceTime T hT t)

theorem IsClassicalEulerSolutionOn.velocityExtension_continuous {d : ℕ} {T : ℝ}
    {U : ℝ → Torus d → SpatialVector d} {p : ℝ → Torus d → ℝ}
    (hU : IsClassicalEulerSolutionOn T U p) (hT : 0 ≤ T) :
    Continuous (hU.velocityExtension hT) :=
  hU.velocity_continuous.comp (clampedSourceTime_continuous T hT)

theorem IsClassicalEulerSolutionOn.velocityExtension_eq {d : ℕ} {T : ℝ}
    {U : ℝ → Torus d → SpatialVector d} {p : ℝ → Torus d → ℝ}
    (hU : IsClassicalEulerSolutionOn T U p) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    hU.velocityExtension hT t = hU.velocity ⟨t, ht⟩ := by
  simp only [velocityExtension, clampedSourceTime_eq T hT ht]

theorem IsClassicalEulerSolutionOn.velocityExtension_coeFn_ae {d : ℕ} {T : ℝ}
    {U : ℝ → Torus d → SpatialVector d} {p : ℝ → Torus d → ℝ}
    (hU : IsClassicalEulerSolutionOn T U p) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    ((hU.velocityExtension hT t : VelocityL2 d) : Torus d → SpatialVector d)
      =ᵐ[torusVolume d] U t := by
  rw [hU.velocityExtension_eq hT ht]
  exact hU.velocity_coeFn_ae ⟨t, ht⟩

end AdmissibleEuler

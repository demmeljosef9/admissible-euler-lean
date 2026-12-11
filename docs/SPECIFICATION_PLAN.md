# Proposed interface for Definition 1

**Proposal only.** No definition or bridge in this document is claimed compiled.
It concerns Definition 1 and Theorem 1 of `paper/main.tex` at the recorded
baseline. It does not change the manuscript or reduce the advertised scope.

## 1. Spaces and energy

Use the actual quotient torus for measures and velocity classes, and Euclidean
covering coordinates for derivatives of smooth tests:

```text
V       := EuclideanSpace ℝ (Fin d)
Torus   := Fin d → AddCircle (1 : ℝ)
μ       := Measure.pi (fun _ : Fin d => volume)
L²      := MeasureTheory.Lp V 2 μ
q x i   := (x i : AddCircle (1 : ℝ))
Time    := {t : ℝ // 0 ≤ t}
```

The definitions need not assume `d>1`; the existence theorem must cover every
integer `d>1`. Do not impose zero mean. Prove `μ univ = 1`: the circle's standard
measure has mass equal to its period, and the finite product preserves mass one.
Prove once that this measure agrees with Lebesgue integration over a unit
fundamental cube. The half-open face convention is immaterial for Lebesgue
integration, but later measure-valued stresses can charge seams, so their test
derivatives must be well-defined on the quotient itself.

Define `energy v := (1/2 : ℝ) * ‖v‖²` for `v : L²`, then prove
`energy v = (1/2) * ∫ x, ‖(v : Torus → V) x‖² ∂μ`.
This uses the Euclidean vector norm. The ordinary norm on `Fin d → ℝ` must not
replace it. `EuclideanSpace.real_norm_sq_eq` supplies the coordinate connection
to the existing matrix-algebra module.

## 2. Smooth tests: differentiate lifts, not representatives

Represent a spatial scalar test by a function `ψ : Torus → ℝ` whose lift
`x ↦ ψ(q x)` is `ContDiff ℝ ∞`. Represent a space-time vector test by a function
`φ : ℝ → Torus → V` with:

- `ContDiff ℝ ∞ (fun p : ℝ × V => φ p.1 (q p.2))`;
- `∃ T > 0, ∀ t ≥ T, ∀ x, φ t x = 0`.

The upper time cutoff makes the restriction to `Time × Torus` compactly
supported. Do not require vanishing near zero, or support in `(0,∞)`. Negative
times supply a smooth extension and otherwise play no role. Require spatial
divergence zero only for `t≥0` in the weak-form test predicate.

Use `∞` explicitly for smoothness. The pinned `ContDiff` API has regularity
index `ℕ∞ω` and distinguishes smooth `∞` from analytic `ω`; blindly using `⊤`
risks imposing the wrong class and excluding nonzero compactly supported tests.

For `y : Torus`, choose a lift `x : V` with `q x = y` and define
`Dₓφ(t,y) := fderiv ℝ (fun z : V => φ t (q z)) x`.
Prove this does not depend on the lift, using lattice-translation invariance of
the lifted function and its derivative. A measurable canonical lift built from
`AddCircle.measurableEquivIco` can implement the definition, but its seam
discontinuity must never be differentiated. Define `∂ₜφ(t,y)` by the ordinary
derivative of `s ↦ φ s y`, and derive its existence from the smooth lift.

Prove that these descended derivatives are continuous and bounded on compact
time intervals times the torus. This uses the quotient topology and periodicity;
`fderiv` must not be applied directly to `AddCircle`, which is not an `ℝ`-vector
space. Define divergence by `∑ i, (Dₓφ(t,y) (eᵢ)) i`, using the standard
Euclidean basis. This is the paper's `div φ`, not an additional restriction.

**Open test-class bridge:** justify equivalence with the paper's
`C_c^∞([0,∞)×Tᵈ)`. Record the usual interpretation as restrictions of smooth
extensions across time zero. If instead using one-sided smoothness, a suitable
extension theorem is required. Do not silently quantify over a smaller class.

## 3. Solenoidal space and weak continuity

For each smooth scalar test, the functional
`v ↦ ∫ y, Dψ(y) ((v : Torus → V) y) ∂μ` must be constructed as an actual
continuous linear functional on `L²`. Boundedness of `Dψ` and the `L²` estimate
give its continuity and representative independence. Define `H` as the
intersection of its kernels. Thus `H` is a closed submodule of `L²`, with the
induced Hilbert structure, and membership is distributional `div v=0`.

Use `u : Time → H` and define weak continuity by
`Continuous (fun t => toWeakSpace ℝ H (u t))`. This is the weak topology on
`H` itself. Prove its equivalence with continuity of all Hilbert pairings.
If later working with ambient `L²` pairings, prove the equivalence for this
closed subspace; do not identify the two formulations without a bridge.
`WeakDual` is a weak-star topology on a dual space, not this velocity space.

Time integration uses Lebesgue measure restricted to `[0,∞)`; for the `Time`
subtype, establish its conversion to the usual restricted integral once.

## 4. Weak equation and admissibility

After the preceding definitions and well-posedness lemmas, use this interface:

```text
weakEulerSolution (u₀ : H) (u : Time → H) :=
  WeaklyContinuous u ∧
  ∀ smooth compact-time test φ with divₓ φ = 0 for t ≥ 0,
    ∫₀∞ ∫Torus [⟪u(t,x), ∂ₜφ(t,x)⟫
                 + ⟪u(t,x), Dₓφ(t,x) (u(t,x))⟫] dμ dt
      + ∫Torus ⟪u₀(x), φ(0,x)⟫ dμ = 0

admissibleWeakEulerSolution u₀ u :=
  weakEulerSolution u₀ u ∧ ∀ t : Time, energy (u t) ≤ energy u₀
```

The sketch suppresses subtype/coercion details and is not executable Lean.
The nonlinear pairing avoids a new matrix convention in Definition 1; prove
`⟪v,Dₓφ v⟫ = (v⊗v):∇φ` in coordinates. Every test uses its actual derivatives,
and the same path supplies all conclusions. There is no pressure variable,
matching the paper's divergence-free test formulation.

**Integrability is a required proof obligation.** Lean's Bochner integral is
totalized, so an unproved assertion that an integral exists cannot be ignored.
Prove spatial integrability from `u(t) ∈ L²` and bounded test derivatives.
Prove local strong measurability and local norm boundedness of weakly continuous
`H`-valued paths, using separability and the relevant functional-analysis
results; then derive time integrability on the test's compact time support.
For admissible paths the energy inequality supplies the norm bound directly.
Also prove independence of chosen `L²` representatives. These lemmas must be
checked before claiming the displayed predicate faithfully encodes the paper.
If temporary code adds `Integrable` conjuncts to guard the equation, record and
prove their redundancy; do not assume them in place of the missing analysis.

The source encodes the initial datum through the weak equation and weak
continuity. Prove `u 0 = u₀` using time tests nonzero at zero and density of
smooth solenoidal fields in `H`. If explicit initial equality is added to the
predicate, record this as an equivalent strengthening only after that converse
is checked. Do not require strong continuity, positive-time smoothness, or a
two-time monotone energy inequality.

## 5. Minimal next implementation and bridge sequence

1. Define `V`, `Torus`, the measure, `L²` and energy; prove normalization and the
   energy identity. No weak-solution predicate is needed for this first module.
2. Implement scalar/vector tests, derivative descent and the torus integral
   bridge; include a nonzero-at-zero divergence-free test as a useful example.
3. Construct the test functionals, closed subspace `H` and weak-continuity
   interface; prove the actual integrability/representative lemmas.
4. State the weak/admissible predicates and the exact main target. Close the
   test-class, nonlinear-pairing, weak-topology and initial-trace equivalences.

These are representation obligations, not assumptions that may be attached to
the final Euler existence theorem. Until closed, their statuses remain OPEN
in the correspondence record.

## 6. Pinned APIs inspected

All links use mathlib revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
Existence of these APIs is confirmed by source inspection; adapters are untested.

| Source | Relevant verified names or definitions |
|---|---|
| [IntervalIntegral/Periodic.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/MeasureTheory/Integral/IntervalIntegral/Periodic.lean) | `AddCircle.measure_univ`, `AddCircle.measurePreserving_mk`, `AddCircle.measurableEquivIco`, `AddCircle.integral_preimage`. Circle volume has mass equal to its period. |
| [Constructions/Pi.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/MeasureTheory/Constructions/Pi.lean) | `Measure.pi`, `Measure.pi_pi`, `Measure.pi.instIsProbabilityMeasure`. |
| [InnerProductSpace/PiL2.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/InnerProductSpace/PiL2.lean) | `EuclideanSpace`, `EuclideanSpace.real_norm_sq_eq`, `EuclideanSpace.single`. |
| [Function/L2Space.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/MeasureTheory/Function/L2Space.lean) | `MeasureTheory.L2.innerProductSpace`, `L2.inner_def`, `L2.integrable_inner`. |
| [Spaces/WeakDual.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Topology/Algebra/Module/Spaces/WeakDual.lean) | `WeakSpace`, `toWeakSpace`, `toWeakSpaceCLM`; evaluation topology comes from `WeakBilin`. |
| [ContDiff/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Calculus/ContDiff/Defs.lean) | `ContDiff`/`ContDiffOn` with index `ℕ∞ω`; explicit distinction between smooth `∞` and analytic `ω`. |

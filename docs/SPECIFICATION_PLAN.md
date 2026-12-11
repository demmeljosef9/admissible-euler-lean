# Spatial foundation and proposed interface for Definition 1

**Spatial foundation implemented as DRAFT; weak-solution interface proposed.**
`TorusEnergy.lean` defines the actual torus, Euclidean-valued `L²` and energy;
`TorusDerivative.lean` adds projection, representatives and spatial derivative
descent. These additions have not yet passed CI. Descended derivative regularity,
the solenoidal space, full test class and weak Euler predicate remain OPEN.
This concerns Definition 1 and Theorem 1 at the recorded `paper/main.tex` baseline.

## 1. Spaces and energy

The DRAFT implementation in namespace `AdmissibleEuler` uses:

```text
SpatialVector d := EuclideanSpace ℝ (Fin d)
Torus d         := Fin d → AddCircle (1 : ℝ)
torusVolume d   := Measure.pi (fun _ : Fin d => volume)
VelocityL2 d    := MeasureTheory.Lp (SpatialVector d) 2 (torusVolume d)
kineticEnergy u := (1/2 : ℝ) * ‖u‖²
```

Below, `V`, `μ` and `L²` abbreviate these spatial types and measure. The actual
map `q := torusProjection d` sends `x` to `fun i => (x i : AddCircle 1)`;
`Time := {t : ℝ // 0≤t}` remains proposed. The definitions work for all `d`; the existence
theorem must cover every integer `d>1`. No zero-mean restriction is imposed.
`torusVolume_univ` and `torusVolume_isProbabilityMeasure` supply normalization
in the draft. It remains to prove that this measure agrees with integration over a unit
fundamental cube. The half-open face convention is immaterial for Lebesgue
integration, but later measure-valued stresses can charge seams, so their test
derivatives must be well-defined on the quotient itself.

`kineticEnergy_eq_integral` and `kineticEnergy_eq_integral_sum_sq` now implement
the Hilbert-norm/integral/coordinate identities as DRAFT. The separate
`velocity_integrable_norm_sq` derives genuine squared-norm integrability;
`kineticEnergy_nonneg` and `kineticEnergy_eq_zero_iff` supply the basic bounds.
Zero means the zero `L²` class. These use the actual Euclidean norm; the ordinary
norm on `Fin d → ℝ` is not substituted. Verification remains pending.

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

The DRAFT `spatialDerivative ψ y` is `fderiv ℝ (fun x => ψ(q x))`
evaluated at `torusRepresentative y`, whose coordinates use `AddCircle.equivIco`.
The representative is never differentiated. `torusProjection_representative`
and `torusProjection_surjective` supply genuine lifts.
`fderiv_eq_of_translate_eq` and `liftedFDeriv_eq_of_projection_eq` establish
fiber independence by translation through the kernel element `y−x`;
`spatialDerivative_projection` gives the pullback identity at every lift.
These are identities for total `fderiv`, with no differentiability conclusion.
Separately, `spatialDerivative_hasFDerivAt` requires `ContDiff ℝ ∞` of the lift
and proves that the descended value is its genuine Fréchet derivative.
For space-time tests use `Dₓφ(t,y) := spatialDerivative (φ t) y`; still define
`∂ₜφ(t,y)` and derive both the slice smoothness and time derivative existence.

Measurability is still OPEN. Prove these derivatives continuous and bounded on compact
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

`AllTimeBound.lean` now drafts weak-continuity-to-pairing continuity, energy
lower semicontinuity and the a.e.-to-every-time implication. `EnergyBound.lean`
specializes the latter to actual `VelocityL2` and its spatial energy integral.
These helpers use paths on `ℝ`, constrained only on `Ici 0`; their conversion to
the proposed subtype interface remains OPEN. They do not construct `H`, prove
the converse pairing characterization, or derive an a.e. subsolution energy bound.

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

1. Verify the drafted spatial/energy, derivative and time-bound modules in Actions and
   audit their exact declarations. No full weak-solution predicate is implemented.
2. Implement scalar/vector tests, derivative regularity descent and the torus integral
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
Existence of these APIs is confirmed by source inspection. The spatial-energy,
derivative and time-bound adapters are DRAFT; the other proposed bridges remain OPEN.

| Source | Relevant verified names or definitions |
|---|---|
| [IntervalIntegral/Periodic.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/MeasureTheory/Integral/IntervalIntegral/Periodic.lean) | `AddCircle.measure_univ`, `AddCircle.measurePreserving_mk`, `AddCircle.measurableEquivIco`, `AddCircle.integral_preimage`. Circle volume has mass equal to its period. |
| [Constructions/Pi.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/MeasureTheory/Constructions/Pi.lean) | `Measure.pi`, `Measure.pi_pi`, `Measure.pi.instIsProbabilityMeasure`. |
| [InnerProductSpace/PiL2.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/InnerProductSpace/PiL2.lean) | `EuclideanSpace`, `EuclideanSpace.real_norm_sq_eq`, `EuclideanSpace.single`. |
| [Function/L2Space.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/MeasureTheory/Function/L2Space.lean) | `MeasureTheory.L2.innerProductSpace`, `L2.inner_def`, `L2.integrable_inner`. |
| [Spaces/WeakDual.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Topology/Algebra/Module/Spaces/WeakDual.lean) | `WeakSpace`, `toWeakSpace`, `toWeakSpaceCLM`; evaluation topology comes from `WeakBilin`. |
| [ContDiff/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Calculus/ContDiff/Defs.lean) | `ContDiff`/`ContDiffOn` with index `ℕ∞ω`; explicit distinction between smooth `∞` and analytic `ω`. |

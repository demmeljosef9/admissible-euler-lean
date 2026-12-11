# Proof plan

## Target and working rules

Prove Theorem 1 of the supplied Demmel–Wiedemann manuscript: every divergence-free
`L²` datum on `(ℝ/ℤ)^d`, for every integer `d>1`, admits a global weakly continuous
Euler solution whose kinetic energy never exceeds the initial energy.

The source baseline, full claim inventory, exact constants and every mathematical
difference belong in [TEX_LEAN_CORRESPONDENCE.md](TEX_LEAN_CORRESPONDENCE.md).
All principal results remain OPEN. The main proof chain has priority;
background and additional claims remain explicitly tracked.
The proposed weak-solution interface, exact pinned APIs and outstanding
representation bridges are in [SPECIFICATION_PLAN.md](SPECIFICATION_PLAN.md).
The torus, energy, derivative and measure-defect implementation passed the 65-target continuation audit; the full weak-solution predicate and its bridges remain OPEN.

Use the authorized GitHub Actions runner for Lean compilation. Do not execute
Lean or Lake locally. Preserve pinned dependencies and use narrow feedback
targets during proof development; run the complete build and axiom checks when
integrating. A compiled helper is progress on its source step, not completion
of a larger lemma.

## Milestones

| Milestone | Mathematical deliverable | Completion evidence |
|---|---|---|
| M0 — Working proof environment | Pinned build, axiom checks, exact source baseline and first genuine helper package from Lemma 4. | CHECKED: Mac run 48804166950 at code commit `c69a214514caa1ef1a8b9d3e77249b2029e0c374`; see [VERIFICATION.md](VERIFICATION.md). No main-theorem completion claim. |
| M1 — Faithful specification | Actual torus, Euclidean energy, solenoidal `L²`, test functions, weak continuity, weak Euler equation and admissibility. | Definitions reviewed against D1/C1–C6; an explicit main target with no hidden regularity or zero-mean assumption. |
| M2 — Subsolution and basic analysis | D2, weighted norm/deficit, L2, trace/positivity estimates and a coherent measure interface. | Actual definitions and checked conversion/energy lemmas. |
| M3 — Rough subsolution existence | L1 with its Galerkin approximation, global bounds and measure-valued compactness. | Complete construction with every auxiliary analytical input discharged. |
| M4 — Smoothing | L3, preserving the initial trace and all seven conclusions with one common choice of parameters. | Exact constants, time ranges, measure convolution and weighted convergence checked. |
| M5 — Oscillations | L4 including the spectral choice, localization, exact PDE identities and quantitative averaging. | Full lemma, not only its algebraic identity, checked with constants `1/(32d)` and `1/8`. |
| M6 — Iteration and limit | L5 and T1, with contraction `1−1/(128d)`, increment constant `3`, global weak continuity and every-time energy bound. | Complete proof chain and final source/axiom audit. |
| M7 — Remaining coverage and release | T2 and other inventoried claims reviewed; explicit final scope; Palomar package prepared for that scope. | Ledger reconciled with code and metadata; independent checks on the exact release snapshot. |

These are dependency milestones, not calendar estimates. M3 and M5 can progress
in parallel once shared definitions stabilize. M4 uses L1; M6 uses L1, L3 and
L4. Abstract iteration lemmas may be developed earlier, but remain conditional
helpers until applied to the actual PDE construction.

## Checked finite-dimensional milestone and next task

`AdmissibleEuler/MatrixPerturbation.lean` is the first checked proof module.
It targets Lemma 4 Step A in namespace `AdmissibleEuler.MatrixPerturbation`:

- `reynoldsStress_perturbation`: the exact identity
  `W + 2r sym(n⊗w) − (w+rn)⊗(w+rn) = (W−w⊗w) − r²(n⊗n)`.
- `momentIncrement_symmetric`: symmetry of the chosen moment increment.
- `trace_outer`: `tr(a⊗b)=a·b`, with the finite-index assumptions made explicit.

The module also supplies the frozen-background equality from Step B, self-outer
and symmetric-part symmetry, the sum-of-squares trace identity, and general/unit
direction trace reductions. Six further helpers identify the rank-one action
and quadratic form, derive `λ(n·x)² ≤ x·Rx` from positivity and an actual supplied
unit eigenvector, and prove the half-bound and strict positivity under
`r² ≤ λ/2`. The domination estimate is proved rather than supplied as a premise.

Two new declarations now derive an actual unit eigenpair from `R.PosDef` on a
finite nonempty index type: `exists_unit_eigenvector_trace_le` obtains `n,λ`
with `λ>0` and `trace R/card ι≤λ`; `exists_reynoldsStress_perturbation_posDef`
uses that same pair to prove positivity of the actual perturbed Reynolds stress
for every `r` satisfying `r²≤λ/2`. The witnesses precede the amplitude quantifier.
The proof selects a maximum of mathlib's finite eigenvalue list, while the
public conclusion exports the numerical bound rather than witness maximality.

All seventeen declarations are **CHECKED** at code commit
[`c69a214514caa1ef1a8b9d3e77249b2029e0c374`](https://github.com/demmeljosef9/admissible-euler-lean/commit/c69a214514caa1ef1a8b9d3e77249b2029e0c374)
by [Mac Actions run 48804166950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48804166950).
The run compiled the library and Solution and audited these helpers together
with the three wrappers: all twenty named declarations depend only on
`propext`, `Classical.choice` and `Quot.sound`. Challenge compiled separately
with three expected statement holes, which are excluded from proof-completion
claims. See [VERIFICATION.md](VERIFICATION.md) for the runtime evidence.
No complete numbered result or whole Step A is claimed finished. The source
comparison records the exact coverage, public-interface difference and hypotheses.
The three comparator exports are `AdmissibleEuler.stress_cancellation`,
`AdmissibleEuler.rank_one_perturbation_posDef`, and
`AdmissibleEuler.exists_positive_stress_perturbation`; these transparent wrappers
cover the corresponding helper statements and are CHECKED in the same run.
The separate Linux Comparator/independent-kernel preflight is not certified by
this Mac build and axiom-audit record.

Next, develop the specification and analytical
interfaces alongside the partition/localization part of L4. The next local
oscillation obligations are the uniform cuboid estimates, a perpendicular
direction using `d>1`, cutoffs, exact PDE identities and oscillatory averaging.
Avoid a long chain
of isolated algebra exercises that does not reduce a main-theorem dependency.

## Current continuation and next obligations

The 93-declaration snapshot at `f746560d89fe9e8b33effe05ac411ebe9d5c1401`
is CHECKED. It includes actual signed-measure defect energy estimates, smooth
tests preserving the initial endpoint, real spatial integrability and the
closed solenoidal Hilbert space with weak inclusion.

The current analytic DRAFT batch supplies weak-path bounds and measurability,
actual velocity-space separability and the reverse weak-topology bridge,
quadratic-functional continuity and time-integrability machinery, and genuine
finite signed-measure test pairings. Compile these, then specialize both Euler
time-integral terms to the real smooth tests. Close the compact-support and
coordinate-contraction conventions, and verify the now-drafted full weak predicate and existence target.

For D2, prove variation bounds for positive moment measures and derive
measurability/integrability for time-varying tests from the source hypotheses.
The checked energy implication then specializes to Definition 2 to close
Lemma 2. Galerkin construction, smoothing, localized perturbations and final
convergence remain the main dependencies; none is replaced by an assumption.

## Analytical dependency audit

Audit against the project's pinned mathlib revision. For each item, locate an
exact declaration and test a small adapter, or record the precise missing
statement to prove. The table lists required mathematics; **it does not assert
that any of it is absent from mathlib**. The two inspected starting points below
establish concrete library leads, not completion of their project adapters.

| Priority | Needed interface | Where it is needed / what must be verified |
|---|---|---|
| A0 | Torus measure, Euclidean-valued `L²`, weak continuity and half-line test functions | D1/D2 and final Challenge. Preserve volume one, unrestricted mean and nonzero tests at time zero. Coordinate sup norms cannot silently replace Euclidean energy. |
| A1 | Positive symmetric matrix-valued measures and their pairing/trace estimates | D2, L1, L3, final defect limit. Prove scalar/component representations equivalent to the paper's positivity; keep almost-everywhere time quantifiers correct. |
| A2 | Moment compactness and measurable time slices | L1. Obtain a subsequential space-time measure limit, its disintegration or equivalent family, the timewise energy bound and positive defect on one common full-measure set. |
| A3 | Fourier truncation, Leray projection, finite-dimensional ODE and global energy continuation | L1. Preserve all dimensions and arbitrary mean. Verify density of smooth solenoidal tests and uniform bounds for their projected gradients. |
| A4 | Weak Arzelà–Ascoli, separability/density and diagonal extraction on finite intervals | L1 and the final representative. One globally consistent limit/representative must satisfy all pairings and retain the initial datum. |
| A5 | Variable-scale convolution of functions and measures, distributional derivatives, gluing and one-sided differentiation | L3. Justify the stated correction before using chain-rule notation on rough inputs; obtain weak continuity at the joining time and strong weighted convergence. |
| A6 | Spectral theorem, positive quadratic forms, smooth compact cutoffs and local-coordinate gluing | L4. The named eigenpair-selection, numerical trace-bound and rank-one-positivity helpers are CHECKED. Perpendicular directions using `d>1`, partition/cutoff estimates and gluing remain OPEN. Arbitrary local wave directions need no unproved global periodicity assertion. |
| A7 | Oscillatory averaging and uniform derivative remainders | L4. Cuboids/cutoffs are fixed first; constants are independent of frequency. Choose one large frequency satisfying every conclusion. |
| A8 | Weighted `L²` completeness, tensor-product convergence, lower semicontinuity and energy representative | L2/L5/T1. Distinguish convergence of almost-everywhere classes from the all-time solution required in D1. |

Start the audit of A0–A2 early: they determine the definitions and expose the
largest interface risks before extensive downstream proof work. Reuse precise
mathlib theorems where available; prove adapters once. Do not encode missing
compactness or PDE constructions as new axioms or assumptions of the final result.

### Two concrete library starting points

At pinned mathlib revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`, source
inspection confirms these APIs. No local Lean execution or project adapter
verification has been performed for them.

1. [L2Space.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/MeasureTheory/Function/L2Space.lean)
   supplies the inner-product structure on `Lp E 2 μ`, including
   `MeasureTheory.L2.innerProductSpace`, `MeasureTheory.L2.inner_def` and
   `MeasureTheory.L2.integrable_inner`. First investigate
   `E := EuclideanSpace ℝ (Fin d)` with the actual torus measure; then define the
   solenoidal subspace and identify its kinetic energy with half the squared
   Hilbert norm.
2. [Spaces/WeakDual.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Topology/Algebra/Module/Spaces/WeakDual.lean)
   supplies `WeakSpace ℝ H`, `toWeakSpace`, `toWeakSpaceCLM` and the weak topology
   through evaluation on continuous linear functionals. Use this to investigate
   `C_w` and prove the needed equivalence with continuous Hilbert pairings.
   `WeakDual` itself represents the weak-star topology on the dual, so it must
   not be substituted for `WeakSpace` without an explicit identification.

## Main proof assembly

1. **Existence of a rough subsolution:** use Fourier Galerkin solutions, energy
   conservation and weak compactness to construct the actual pair `(v,V)`.
2. **All-time energy bound:** extend the almost-everywhere trace bound using
   weak continuity and lower semicontinuity (L2).
3. **Positive deficit permits smoothing:** choose a deficit time, restart L1,
   form the convex mixture, mollify with radius `h(t−a)`, and correct its moment
   by the stated symmetric and identity terms. Select `θ`, then `h`, then `I`.
4. **Localized perturbation:** use the largest stress eigenmode, finite spatial
   and temporal localization, the explicit antisymmetric potential, and one
   sufficiently large frequency to obtain L4.
5. **One iteration:** handle `D=0` by keeping the same pair; otherwise combine
   L3/L4 and the exact deficit identity to prove L5 with the source constants.
6. **Infinite iteration:** obtain summable weighted velocity increments and
   strong local `L²` convergence; control the measure defect by its trace;
   pass to the nonlinear equation; construct the weakly continuous representative
   with the correct initial trace; extend the energy bound to every time.

The statement that the resulting energy equals the initial energy almost
everywhere is tracked as U3 and should be discharged from the same weighted
limit and vanishing-deficit calculation.

## Specification, fidelity and Palomar preparation

Follow the recorded project workflow and recheck registry policy before release.
The eventual Challenge contains transparent definitions of the advertised
theorem's mathematical meaning and uses the permitted import closure. It must
not gain a hidden assumption that already supplies the solution. Challenge
statement holes and unfinished Solution proofs have different roles; only
complete Solution results with the accepted axiom dependencies count as proved.

For each coherent change: review the declaration and definitions; obtain
Actions feedback; update the correspondence entries and actual differences;
integrate with the required full checks. Routine helper/refactoring work does
not need a new author-approval ceremony. Proposed changes to the advertised
mathematics are reported explicitly and never silently substituted.

Before final submission preparation, compare the complete Challenge and its
definitions with the immutable source, inspect full theorem hypotheses and
transitive axioms, reconcile every inventory entry, and record the precise
public release commit and current supported verification procedure. Passing
project checks establishes the recorded verification state; it does not by
itself assert Palomar registration or whole-paper completion.

The recovery continuation adds two DRAFT dependencies: actual signed-measure
defect positivity and trace control imply the all-time energy bound; and the
actual open torus quotient descends spatial-derivative continuity and compact
bounds. Neither introduces extra hypotheses into the main theorem. The full
solenoidal and weak-PDE definitions remain the next specification task.

The current integration requests 287 audit targets; the last completed audit
covers 93. The additional predicate and weighted-deficit modules are DRAFT.
Compiler feedback, not source presence, determines checked coverage.


## Current final-limit implication (DRAFT)

WeightedLocal and WeightedConstraints supply actual local L² convergence and
both closed constraints on the same ambient limit. DefectEstimate controls the
true moment error with an explicitly documented coordinate constant.
LpOperator/LocalWeakStability and WeakLimitEquation then pass to the actual
weak equation. These modules take a supplied subsolution sequence and its
convergence estimates; they do not discharge the one-step construction or
reconstruct a weakly continuous representative. Fourier/Galerkin approximation,
activation and smoothing, and cutoff-wave estimates are the next construction
work. The latest complete audit remains the 93-target checkpoint.

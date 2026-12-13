# Admissible Euler in Lean

Formalization of Josef Demmel and Emil Wiedemann, **Global existence of
admissible weak solutions for the incompressible Euler equations**,
[arXiv:2612.15427v1](https://arxiv.org/abs/2612.15427v1).

## Current scope

**Lemmas 1 and 2 are complete and source-reviewed.**
`exists_subsolution_measurable_moment` constructs one velocity and matrix
moment for arbitrary solenoidal L² data and every generalized energy at
least its initial energy. The same witnesses satisfy weak continuity, exact
initial trace, symmetry, genuinely Borel measurable moment pairings, the
full original test equation, a.e. positive defect and exact half-trace ceiling.
Singular moments and nonzero mean are retained. The two simpler existence
wrappers are checked. The natural-dimension generalization and expanded
weighted Galerkin/disintegration proof are recorded in E42–E77, under the
shared smooth-lift/extension convention. Lemma 2 gives the energy bound at
every nonnegative time, including zero.

**The main existence theorem remains open.** Lemmas 3–5 still require
variable-scale smoothing, finite wave assembly and actual iteration witnesses.
The checked final-limit implication takes the converging subsolution sequence
as an input; construction of that sequence is not yet complete.

The actual localized torus waves have checked linear equations, zero integrated
stress trace, remainder estimates, one-cutoff energy gain and eventual actual
positivity after the source leading quarter-margin. This supporting result
has constants fixed before frequency; finite assembly remains open.

## Verification

The full library/Solution build, separate Challenge build and all **863
transitive axiom checks** passed at
[`51267a23ee89d4358fb55e7b04f29c5925dac0de`](https://github.com/demmeljosef9/admissible-euler-lean/tree/51267a23ee89d4358fb55e7b04f29c5925dac0de),
[Mac ARM64 run 49141396359](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49141396359),
job `151166928713`, at 17:37:31 UTC / 18:37:31 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 863-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-translations-and-cells`.

## Continuation

The translation and actual space-time coordinate bridges are now checked.
They preserve the original solenoidal Hilbert space, arbitrary mean, Euclidean
norm, and exact volume normalization, with all geometric conclusions for the
same finite partition. Source correspondence E84/G30 records their scope.

The next gate requests **905 reports**, adding 42 DRAFT targets:
SmoothingKernelMoments (8), VariableScaleVelocity (9),
PeriodizedWaveCrossTerm (8), FiniteWaveAssembly (10),
FiniteWaveEquations (2) and FiniteWaveGain (5).
These define the actual solenoidal Bochner average and prove its source
formula, energy ceiling and activation trace; construct the kernel's exact
moments; derive the source-cylinder cross-term limit; and combine actual
finite waves with their equations, additive energy and simultaneous gain and
cross bound at one common frequency. The finite family is still supplied:
its spectral/cutoff selection and background-deficit lower bound remain open.
All 42 are outside the verified count until the complete gate passes.
Weak continuity of the average and finite-wave positivity/support are being
developed separately and are not imported or included in this count.

- [Current status](STATUS.md)
- [TeX–Lean correspondence](docs/TEX_LEAN_CORRESPONDENCE.md)
- [Proof plan](docs/PLAN.md)
- [Verification record](docs/VERIFICATION.md)
- [Agreed workflow](docs/WORKFLOW.md)
- [Source baseline](paper/BASELINE.json)

All Lean/Lake execution uses the Mac Actions runner. Source TeX/PDF bytes
and dependency pins are unchanged. Challenge's eight deliberate statement
holes remain separately compiled and excluded from proof-completion claims.
Counts include supporting declarations and instances, not manuscript results.
All work remains in draft PR #1. Comparator, remaining manuscript coverage,
author review, licensing and final Palomar checks remain later steps.
No merge, public release or registration has occurred.

The reference paper's authorship is distinct from AI-assisted formalization
under Josef Demmel's direction. No human review of generated Lean is claimed.
The pinned template material is adapted from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/2891de4c48955af824969a263d31b25e7a9a1406),
under Apache-2.0; see [third-party notices](THIRD_PARTY_NOTICES.md).

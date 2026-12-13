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
variable-scale smoothing, the final finite-family construction and actual iteration witnesses.
The checked final-limit implication takes the converging subsolution sequence
as an input; construction of that sequence is not yet complete.

The actual finite torus waves have checked linear equations, zero integrated
stress trace, energy/cross estimates, support and eventual strict positivity.
The background now supplies an actual adapted spectral partition and one
cutoff family, with all constants fixed before frequency. The final trace-mass
summation and full same-witness Lemma 4 construction are drafted and await
compilation; they are not yet counted as completed source results.

## Verification

The full library/Solution build, separate Challenge build and all **953
transitive axiom checks** passed at
[`45846c62f60fe0296374ebd7c4b88971948bb84d`](https://github.com/demmeljosef9/admissible-euler-lean/tree/45846c62f60fe0296374ebd7c4b88971948bb84d),
[Mac ARM64 run 49145067659](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49145067659),
job `151178714340`, at 18:12:56 UTC / 19:12:56 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 953-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-spectral-family`.

## Continuation

The actual smoothing velocity now has checked weak continuity, activation
splicing and the weak zero-scale limit. The actual scaled spatial kernel is
normalized at every positive radius, including overlapping periodizations.
The source background now supplies one actual adapted spectral partition,
its amplitude margins and one cutoff family. Finite-wave support, positivity,
the exact cylinder-volume identity and the source weighted-norm bridge are
also checked. E87/E88/G34–G38 record their exact scope.

The next gate requests **991 reports**, adding 38 DRAFT targets:
PartitionTraceMass (3), LocalOscillation (1), ScaledSpatialKernelContinuity (6),
SmoothLinearWeakEquation (10 theorems and one local existing-structure instance),
MatrixDensityPositivity (10), and VariableScaleVelocityJensen (six theorems
and one probability-measure instance).
The first two construct the exact trace-mass estimate and the full source
Lemma 4 witnesses with constants 1/(32d) and 1/8. The other modules establish
joint smoothing-kernel continuity, the actual signed-density linear weak
equation, measure positivity from continuous pointwise Reynolds positivity,
and the actual Hilbert-space Jensen estimate. These 38 declarations remain
outside the verified count until the complete gate passes. Lemma 4 remains
DRAFT until that gate verifies its final witness theorem.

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

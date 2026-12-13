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

The full library/Solution build, separate Challenge build and all **836
transitive axiom checks** passed at
[`3471cf75db895b3ce11aa695e022190d1941b3fa`](https://github.com/demmeljosef9/admissible-euler-lean/tree/3471cf75db895b3ce11aa695e022190d1941b3fa),
[Mac ARM64 run 49139788747](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49139788747),
job `151161795714`, at 17:23:10 UTC / 18:23:10 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 836-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-restart-and-localization`.

## Continuation

The 47 continuation targets are now checked, including the actual finite-time
restart/splice, positive trace-slack blend, normalized smoothing kernel,
affine time substitution, general periodization integral, frozen stress
margins, half-mass cutoff construction and finite adapted coordinate cuboids.
Source correspondence E78–E83/G27–G29 records the precise scope.

The next gate requests **863 reports**, adding 27 DRAFT targets:
TorusL2Translation (18) and SpaceTimeCoordinates (9). They implement the actual
jointly continuous isometric translation action on solenoidal torus L² and
transport the same adapted partition to Euclidean space-time with exact volume
normalization. The concrete outer chart is identified with the source cylinder.
These 27 are outside the verified count until the complete gate passes.
The actual Bochner smoothing average and background cross-term limit are
being developed separately and are not imported or included in this count.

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

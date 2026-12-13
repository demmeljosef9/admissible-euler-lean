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

The full library/Solution build, separate Challenge build and all **789
transitive axiom checks** passed at
[`4be9ecb3b3822e7f391ea4286946027804856093`](https://github.com/demmeljosef9/admissible-euler-lean/tree/4be9ecb3b3822e7f391ea4286946027804856093),
[Mac ARM64 run 49134301770](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49134301770),
job `151144401457`, at 16:33:07 UTC / 17:33:07 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 789-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-subsolution-existence`.

## Continuation

The next gate requests **836 reports**, adding 47 DRAFT targets:
TimeTranslationTests (11), SubsolutionRestart (5), FrozenStressMargin (2),
CutoffMass (2), SmoothingKernel (9), SubsolutionSlack (4),
AffineTimeChange (9), AdaptiveCuboids (3) and PeriodizationIntegral (2).
These construct actual restart/splicing and trace slack, a normalized kernel,
the exact affine Jacobian, local stress margins, half-mass cutoffs, a finite
adapted coordinate partition and general torus periodization integrals.
All 47 remain outside the verified count until the complete gate passes.
Correspondence E78–E83/G27–G29 records their exact statements and differences.
The second compiler pass (run 49138039108 at e70763fe) compiled the time
translations, cutoffs, normalized kernel and general periodization integral;
the adapted partition remained compiled. Restart, frozen-margin continuity
and the affine derivative still need local elaboration repairs, with Slack
waiting behind Restart. The complete 836-report gate has not yet passed.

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

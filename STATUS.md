# Formalization status

Updated: 13 December 2026.

## Verified checkpoint

The full library/Solution build, separate Challenge build and all **836
transitive axiom checks** passed at
[`3471cf75db895b3ce11aa695e022190d1941b3fa`](https://github.com/demmeljosef9/admissible-euler-lean/tree/3471cf75db895b3ce11aa695e022190d1941b3fa),
[Mac ARM64 run 49139788747](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49139788747),
job `151161795714`, at 17:23:10 UTC / 18:23:10 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 836-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-restart-and-localization`.

## Mathematical status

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

## Candidate continuation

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

## Next mathematical work

1. Compile and audit the 27 translation/coordinate candidates and resolve exact diagnostics.
2. Construct variable-scale smoothing of the actual velocity and signed moments;
   prove its corrected equation, strict positivity, normalized trace, weighted
   convergence and all seven conclusions of Lemma 3 simultaneously.
3. Select finitely many cuboids, combine the actual cutoffs/waves and prove
   Lemma 4's exact energy gain and cross-term constants.
4. Construct Lemma 5's successor with rate `1−1/(128d)` and increment `3√D`,
   iterate, and discharge all inputs to the checked final representative theorem.

All Lean/Lake execution uses the Mac Actions runner. Source TeX/PDF bytes
and dependency pins are unchanged. Challenge's eight deliberate statement
holes remain separately compiled and excluded from proof-completion claims.
Counts include supporting declarations and instances, not manuscript results.
All work remains in draft PR #1. Comparator, remaining manuscript coverage,
author review, licensing and final Palomar checks remain later steps.
No merge, public release or registration has occurred.

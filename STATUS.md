# Formalization status

Updated: 13 December 2026.

## Verified checkpoint

The full library/Solution build, separate Challenge build and all **1171
transitive axiom checks** passed at
[`d3b38cb2fd1dbfb9e74428916f9ec3685174f1a2`](https://github.com/demmeljosef9/admissible-euler-lean/tree/d3b38cb2fd1dbfb9e74428916f9ec3685174f1a2),
[Mac ARM64 run 49157385467](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49157385467),
job `151217977140`, at 20:08:27 UTC / 21:08:27 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 1171-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-corrected-smoothing`.

## Mathematical status

**Lemmas 1, 2 and 4 are complete and independently AI-reviewed for source correspondence.**
The actual Galerkin subsolution allows arbitrary solenoidal L² data, nonzero
mean and singular matrix moments. Its exact initial trace, original weak
equation, positive measure defect and trace ceiling are proved. Lemma 2 gives
the energy bound at every nonnegative time. Lemma 4 constructs one actual
localized perturbation satisfying both PDE identities, strict positivity,
zero trace integral, and the exact `1/(32d)` gain and `1/8` cross bound.

The 1171-target checkpoint additionally verifies the actual corrected and
normalized smoothing moment, its genuine spatial/time covariance and strict
positivity, exact source-time trace bounds, the moving-test weak equation,
its integrability and Fubini, and one common smoothing parameter choice.
The same kernels and actual fields occur throughout; no density or stronger
continuity assumption is imposed on the original singular moments.

## Candidate continuation

**Complete proof drafts of Lemmas 3 and 5, Theorem 1 and U3 are now submitted
for a 1214-declaration gate.** The 43 new targets in sixteen modules and one
Solution wrapper identify the actual averaged equation, splice the original
prefix, close all seven smoothing conclusions, construct the actual successor
with rate `1-1/(128d)` and increment `3 sqrt(D)`, iterate it from the proved
Galerkin state, and construct one admissible Euler solution. The same solution
has the exact initial trace and equality to initial energy almost everywhere.
No analytic premise remains in the final existence statements.

These are **DRAFT, not checked completions**, until the full build and explicit
axiom audit pass. E117–E133 in the correspondence ledger record their exact
source relationships and independent AI reviews. The standalone Challenge
now exposes the full main statement with thirteen explicit canonical
definitions and nine compared theorems, including genuine time integrability.
Its nine deliberate statement holes are compiled separately and excluded
from all proof-completion counts.

## Remaining source scope

The primary target is Theorem 1 and its full proof chain. Theorem 2
(weak–strong uniqueness), U1 (the nonuniqueness/positive-deficit equivalence),
U2 (the whole-space extension) and U4 (inactivity for a global smooth solution)
remain open. U3 is only an existential a.e. energy-equality assertion; no
all-time energy equality or two-time monotonicity is claimed. Smooth periodic
lifts, real-time extensions and the auxiliary a.e.-measurability convention
are explicit in R6/R7/R9. The source bytes and dependency pins are unchanged.

## Next work

1. Compile and repair the 43 final-assembly targets, preserving their statements.
2. Verify the complete 1214-name axiom report and exact artifact/commit.
3. Refresh the principal inventory only after that full gate succeeds.
4. Run the separate official Comparator and independent-kernel checks on Linux
   Actions; review their actual outputs before asserting submission readiness.

All Lean/Lake execution uses GitHub Actions. Ordinary proof compilation runs
on the Mac ARM64 runner; the existing Comparator workflow uses Linux as
required by its sandbox. Counts include supporting declarations and instances.
All work remains in draft PR #1. Author review, licensing and release metadata
remain separate later steps. No merge, public release or registration occurred.

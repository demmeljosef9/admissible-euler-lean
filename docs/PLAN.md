# Proof plan and remaining verification

## Primary target completed

**Theorem 1, its complete proof chain in Lemmas 1–5, and the constructed
solution's almost-everywhere energy equality are proved and axiom-audited.**
Independent AI source reviews are recorded in the correspondence ledger.
For every dimension d>1 and arbitrary divergence-free Euclidean L² datum
on the unit torus, the construction gives one global weakly continuous
Euler solution with the exact initial datum and kinetic energy at most its
initial energy at every nonnegative time. No zero-mean or extra regularity
hypothesis is imposed. The same constructed solution has equality to its
initial energy almost everywhere.

The proof constructs its Galerkin subsolution, actual variable-scale
smoothing, localized oscillation, quantitative successor, iterating sequence,
weighted limit and weakly continuous representative. No analytic existence
premise remains in the final theorems. Singular input matrix moments,
original tests nonzero at time zero, common witnesses and all source
quantitative constants are retained.

The complete mathematical comparison is in
[TEX_LEAN_CORRESPONDENCE.md](TEX_LEAN_CORRESPONDENCE.md).
[STATUS.md](../STATUS.md) identifies tested commits and runs.

## Verified checkpoint

The full library/Solution build, separate Challenge build and all **1214
transitive axiom checks** passed at
[`f717bdf1cb9f4120224603fbbd564d4500a03600`](https://github.com/demmeljosef9/admissible-euler-lean/tree/f717bdf1cb9f4120224603fbbd564d4500a03600),
[Mac ARM64 run 49160854068](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49160854068),
job `151229147516`, at 20:41:46 UTC / 21:41:46 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256, exact commit and every report were
independently verified against the unchanged 1214-name audit list.
Evidence: `docs/verification/2026-12-13-main-existence`.

## Completed dependency chain

1. Construct one actual Galerkin subsolution, retaining arbitrary mean,
   exact initial trace, original tests and singular signed moments.
2. Restart and blend at one actual positive-deficit activation time. Apply
   the same actual full-lattice smoothing kernel to velocity and moments.
3. Identify the genuine averaged weak equation using inverse moving tests,
   actual pairing identities and integrability before Fubini. Normalize the
   corrected moment by the isotropic trace shift, and splice the old prefix.
4. Obtain all seven source Lemma 3 conclusions for those common witnesses:
   tail continuity and strict positivity, half-trace E, distance sqrt(D),
   deficit error D/(256d), and one compact interval carrying at least D/2.
5. Construct the actual finite local oscillation with exact 1/(32d) gain and
   1/8 cross ratio. Combine its same fields with the smoothed subsolution.
6. Prove Lemma 5 with rate 1−1/(128d), increment 3 sqrt(D), the same initial
   datum and energy ceiling. Zero deficit keeps the original pair.
7. Recursively choose the actual successors from the Galerkin state. The
   genuine weighted limit has the proved admissible representative and exact
   initial trace. Transfer zero deficit to that same representative for U3.
8. Expose T1/U3 in the standalone ambient Euclidean L² specification, with
   explicit solenoidality, original weak equation and genuine integrability.

All these declarations now passed the full build and explicit 1214-name
transitive axiom audit; their source correspondence was independently AI
reviewed. No source continuity, density or zero-mean premise was strengthened.

## Independent verification and later review

The separate official Comparator check is the next verification step.
Its Linux Actions workflow compares nine theorem types and thirteen canonical
definition bodies, checks permitted axioms, and replays exported proofs using
con-ron, Nanoda and Lean's default checker. Its outcome is not claimed before
the actual run succeeds. The nine deliberate Challenge statement holes are
compiled separately and excluded from all proof-completion claims.

All Lean/Lake execution uses GitHub Actions. Ordinary proof compilation runs
on Mac ARM64; the Comparator uses Linux for its required sandbox. PR #1 remains
draft for review. AI source review is distinct from human author review.
Licensing, final release metadata and registration remain later steps.
No merge, public release or Palomar registration has occurred.

After the Comparator run, preserve its actual logs, result and commit in the
repository and update the status. Keep source and dependency pins fixed.
Any genuine proof change requires the full Mac build/audit again. Documentation
and workflow-only commits do not change the already verified Lean statements.

## Remaining mathematical coverage

The primary target is Theorem 1 and its full proof chain. Theorem 2
(weak–strong uniqueness), U1 (nonuniqueness/positive-deficit equivalence),
U2 (the whole-space extension) and U4 (inactivity for a global smooth solution)
remain open. U3 is an existential a.e. assertion, not all-time energy equality
or a two-time energy inequality.

The formalization uses smooth periodic lifts and real-time extensions
(R6/R7), and a.e.-measurable pairings for general auxiliary moment families
(R9). These conventions and their unproved alternative-formalism equivalences
remain explicit. The L1 witness has stronger Borel moment pairings. The
final Euler predicate contains no auxiliary moment-family field. Replacement
proofs include cofinal Fourier boxes, integrated weighted convergence and a
sufficient finite dimension factor in the intermediate defect estimate.
The immutable manuscript bytes and dependency pins are unchanged.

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

The official Comparator passed at
[`0eb54e0216270a03e1b87a3f2562936b2fe587de`](https://github.com/demmeljosef9/admissible-euler-lean/tree/0eb54e0216270a03e1b87a3f2562936b2fe587de),
[Linux run 49161681914](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49161681914),
job `151231813563`, on 13 December 2026. All nine theorem types and thirteen
canonical definition bodies were accepted in separate environments. The
exported proof was accepted by con-ron, Nanoda and Lean's default kernel;
con-ron reports 72,000 accepted declarations. The downloaded artifact hash
and exact source commit were independently checked. Unchanged evidence is in
`docs/verification/2026-12-13-comparator`. The nine deliberate Challenge
statement holes remain separate from all proof-completion claims.

All Lean/Lake execution uses GitHub Actions. Ordinary proof compilation runs
on Mac ARM64; the Comparator uses Linux for its required sandbox. PR #1 remains
draft for review. AI source review is distinct from human author review.
Licensing, final release metadata and registration remain later steps.
No merge, public release or Palomar registration has occurred.

The Comparator logs, result and exact commit are now preserved and verified.
Keep source and dependency pins fixed. U1 is now complete at its separately recorded 1231-target checkpoint.
Continue T2 with genuine C1 periodic calculus, finite-cylinder fields,
C1 test approximation, the moving-test identity and relative energy.
Any genuine proof change requires the full Mac build/audit again. Documentation
and workflow-only commits do not change the already verified Lean statements.

## Remaining mathematical coverage

The primary target is Theorem 1 and its full proof chain. Theorem 2
(weak–strong uniqueness), U2 (the whole-space extension) and U4 (inactivity
for a global smooth solution) remain open. U1 is now checked at the
1231-target checkpoint described below. U3 is an existential a.e. assertion, not all-time energy equality
or a two-time energy inequality.

The formalization uses smooth periodic lifts and real-time extensions
(R6/R7), and a.e.-measurable pairings for general auxiliary moment families
(R9). These conventions and their unproved alternative-formalism equivalences
remain explicit. The L1 witness has stronger Borel moment pairings. The
final Euler predicate contains no auxiliary moment-family field. Replacement
proofs include cofinal Fourier boxes, integrated weighted convergence and a
sufficient finite dimension factor in the intermediate defect estimate.
The immutable manuscript bytes and dependency pins are unchanged.

## Verified nonuniqueness equivalence and active T2 work

Both directions of U1 passed the complete build and all 1231 axiom checks
at `f27a1d58836307eb3a8d8c8f6628e4056b059528`,
[Mac run 49169305950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49169305950),
job `151256126017`, at 21:59:56 UTC / 22:59:56 Berlin on 13 December 2026.
The artifact hash, exact source commit and every report were independently
verified. Evidence: `docs/verification/2026-12-13-nonuniqueness`.

`AdmissibleEuler.nonunique_iff_exists_positive_deficit_subsolution` proves
that, for every d>1 and arbitrary solenoidal L2 datum, admissible nonuniqueness
is equivalent to a positive-deficit subsolution with exactly the same datum
and initial-energy ceiling. Distinctness is at a nonnegative time. The
converse constructs two actual iterations while retaining a separating smooth
test pairing. No analytic or iteration premise remains. The source comparison
was independently AI-reviewed. The earlier independent Comparator evidence
applies to the primary-existence snapshot, not to the new U1 theorem.

The active T2 candidates provide genuine C1 torus calculus, pressure/transport
cancellations, a finite closed-cylinder classical Euler predicate, fixed-test
endpoint identities, continuous weak/strong pairings, and scalar Gronwall.
C1 cutoff preparation handles arbitrary exterior time extensions. These
candidates await their own Actions gate. The full C1 test-density, moving-test,
strong-energy and weak–strong uniqueness proof remain unfinished. T2/U2/U4
are not counted complete, and no global C1 extension or C-infinity premise
has been added to the source strong solution.

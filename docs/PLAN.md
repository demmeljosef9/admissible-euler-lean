# Proof plan

## Target and working rules

Prove Theorem 1 of the supplied Demmel–Wiedemann manuscript for every d>1 and
every solenoidal L² datum on the unit torus, retaining arbitrary mean, the
original tests and exact initial trace, and the energy bound at every t≥0.
The immutable manuscript and mathematical differences are recorded in
[TEX_LEAN_CORRESPONDENCE.md](TEX_LEAN_CORRESPONDENCE.md).
[STATUS.md](../STATUS.md) identifies tested commits and runs.
All Lean/Lake execution uses GitHub Actions: ordinary compilation on Mac ARM64,
and the official Comparator on its existing Linux workflow. Keep pins and
source bytes fixed. Commit code and correspondence together. Challenge holes
are excluded from completion claims.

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

## Final assembly submitted for compilation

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

The construction follows the original dependency order:

1. **Actual smoothing equation.** Pair full-lattice spatial convolution with
   the original signed moments. Identify principal and symmetric correction
   pairings with the actual moving equation, using proved integrability before
   Fubini. The isotropic trace shift vanishes against divergence-free tests.
2. **Full Lemma 3.** Splice the actual corrected/normalized density after one
   positive activation time, retain the original velocity and moment prefix,
   and cancel the exact trace in the original weak equation. The common scale
   gives continuous representatives, strict positive Reynolds stress, exact
   half-trace E, distance at most sqrt(D), deficit error at most D/(256d), and
   one compact tail interval with deficit mass at least D/2.
3. **Full Lemma 5.** Apply the checked local oscillation to those same continuous
   representatives. Genuine weighted norm/cross/trace identities transfer its
   bounds to the same actual successor. Its proved subsolution nonnegative
   deficit supplies the norm estimate. The zero-deficit case retains the pair.
4. **Actual iteration.** Start with the checked Galerkin state and use dependent
   choice followed by ordinary recursion on the actual successor. The same
   state sequence has exact deficit contraction and weighted increment bounds.
5. **Theorem 1 and U3.** Apply the checked weighted limit and representative
   construction to that sequence. Discharge every step premise internally.
   Pass zero deficit to the same representative and derive a.e. energy equality
   from genuine integrability and the strictly positive exponential weight.
6. **Independent statement.** Expose the result in ambient Euclidean L² with
   explicit distributional divergence, original weak equation, all-time energy,
   exact initial equality and a.e. equality. Check all thirteen canonical
   definition bodies and nine theorem types against the separate Challenge.

The weighted approximation uses the integrated Jensen bound, weak cross
pairing and polarization. It replaces the source's pointwise time
Lebesgue-differentiation route; pointwise a.e. strong convergence of the
smoothing approximants is not separately claimed. The spatial periodization
works for every positive radius, since the radius is unbounded on the tail.
Positive dilation is not assumed bounded on unrestricted weighted L².

## Verification sequence

Compile independent new modules in dependency order, preserving diagnostics
without rebuilding known failed dependencies. Then build the entire library
and Solution, build Challenge separately, and check all 1214 transitive axiom
reports. Independently download/hash the artifact and parse it against the
unchanged target list before any expansion. Only then close L3/L5/T1/U3 in the
principal source inventory. Run the official Linux Comparator separately.

## Source fidelity and remaining scope

The primary target is Theorem 1 and its full proof chain. Theorem 2
(weak–strong uniqueness), U1 (the nonuniqueness/positive-deficit equivalence),
U2 (the whole-space extension) and U4 (inactivity for a global smooth solution)
remain open. U3 is only an existential a.e. energy-equality assertion; no
all-time energy equality or two-time monotonicity is claimed. Smooth periodic
lifts, real-time extensions and the auxiliary a.e.-measurability convention
are explicit in R6/R7/R9. The source bytes and dependency pins are unchanged.

The formal Galerkin proof uses cofinal frequency boxes retaining zero mode;
the local-wave construction uses compactness margins and a tagged partition;
the defect-to-zero estimate allows an explicit finite dimension factor in
place of the source's sharper intermediate operator-norm constant. These
replacement proofs preserve the target statements and are recorded in detail.
AI source review is distinct from human author review. Keep PR #1 draft;
no merge, public release or Palomar registration is part of this verification.

# Formalization status

Updated: 13 December 2026.

## Verified checkpoint

The full library/Solution build, separate Challenge build and all **1067
transitive axiom checks** passed at
[`db20fcba644354375d363eaca0c88079609264fe`](https://github.com/demmeljosef9/admissible-euler-lean/tree/db20fcba644354375d363eaca0c88079609264fe),
[Mac ARM64 run 49151369657](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49151369657),
job `151198789601`, at 19:12:24 UTC / 20:12:24 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 1067-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-weighted-smoothing`.

## Mathematical status

**Lemmas 1, 2 and 4 are complete and AI-reviewed for source correspondence.**
Lemma 1 constructs one actual velocity and symmetric matrix moment for arbitrary
solenoidal L² data and every permitted generalized energy, with the original
weak equation, exact initial trace, weak continuity, positive measure defect
and exact trace ceiling. Singular moments and nonzero means are retained;
the actual witnesses have Borel moment pairings. Lemma 2 gives the energy bound
at every nonnegative time, including zero. The natural-dimension generalization
and smooth-lift/real-time-extension convention are recorded in the ledger.

`exists_local_oscillation` now supplies the full source Lemma 4: one pair of
actual smooth compactly supported perturbations, both linear equations, zero
integrated trace, strict remaining Reynolds positivity, the exact `1/(32d)`
weighted energy gain and `1/8` cross bound. One adapted spectral partition,
its cutoff family and its proved trace-mass estimate precede one common
frequency. Background continuity is required only on the source closed cylinder.
No family, mass estimate or frequency-existence conclusion is assumed.

**The main existence theorem remains open.** Lemma 3 still needs the actual
corrected smoothing moment, its equation, covariance/positivity and trace
normalization, with all seven conclusions for the same witnesses. Lemma 5
and the actual iterating sequence then remain. The checked final-limit
implication takes that sequence as an input.

## Candidate continuation

The next gate requests **1171 reports**, adding 104 DRAFT targets in fifteen
modules. These construct the full-lattice vector correction kernel and its
actual L2 translation average; the same time-averaged symmetric correction;
source-time moment mass and trace bounds; literal corrected and normalized
moments; spatial and time covariance with singular moment defects; and strict
positivity of the actual normalized Reynolds field. They also justify the
moving weak equation and genuine joint Fubini, and choose one actual restart,
blend and smoothing scale with the source restriction and arbitrary weighted
closeness. Exact statements and remaining links are in E102-E116.

These drafts use the same actual fields and kernel throughout. They add no
strong source continuity, pointwise time representative, density assumption
or positive-dilation bound on unrestricted weighted L2. The corrected weak
integrand still needs to be identified with the averaged moving equation and
spliced to the original prefix. All seven source conclusions then need one
common final witness. None of these 104 targets enters the checked count
before the complete gate passes.

## Next mathematical work

1. Compile and audit the 104 corrected-moment, covariance and equation drafts.
2. Identify the kernel-averaged weak equation with the same actual corrected
   moment, apply the isotropic cancellation and glue the original prefix.
3. Close all seven conclusions of Lemma 3 with the constructed parameter choice.
4. Construct Lemma 5's actual successor with rate `1-1/(128d)` and increment
   `3 sqrt(D)`, iterate, and discharge the checked final representative theorem.

All Lean/Lake execution uses the Mac Actions runner. Source TeX/PDF bytes
and dependency pins are unchanged. Challenge's eight deliberate statement
holes remain separately compiled and excluded from proof-completion claims.
Counts include supporting declarations and instances, not manuscript results.
All work remains in draft PR #1. Comparator, remaining manuscript coverage,
author review, licensing and final Palomar checks remain later steps.
No merge, public release or registration has occurred.

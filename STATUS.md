# Formalization status

Updated: 13 December 2026.

## Verified checkpoint

The full library/Solution build, separate Challenge build and all **991
transitive axiom checks** passed at
[`4e0c183b793017768902937b922a372af6381f0a`](https://github.com/demmeljosef9/admissible-euler-lean/tree/4e0c183b793017768902937b922a372af6381f0a),
[Mac ARM64 run 49147387885](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49147387885),
job `151186130425`, at 18:34:40 UTC / 19:34:40 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 991-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-local-oscillation`.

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

The next gate requests **1067 reports**, adding 76 DRAFT targets in twelve
modules. These construct bounded-energy affine-time estimates (5), the actual
weighted smoothing bound (3), integrated weak cross-pairing continuity (7),
the actual weighted polarization identity (6), and strong weighted convergence
of the same velocity average (3). They also construct the continuous principal
moment for singular measures (9), actual closure under a localized smooth
perturbation (2), continuous compact-support periodization (4), the exact
spatial kernel/L² translation-average identity (10), inverse moving-affine
tests (11), singular spatial-moment mass and positivity (8), and the actual
jointly continuous field representing the same variable-scale velocity (8).

The weighted convergence proof expands the paper's approximation argument
using the integrated weak cross pairing and a bounded-energy dilation estimate;
it introduces no strong source-time continuity or jointly measurable pointwise
representative. The principal moment is still only one component of the
corrected moment. These 76 declarations remain outside the checked count
until the complete gate passes. Exact statements and remaining dependencies
are recorded in E92–E101/G42–G43.

## Next mathematical work

1. Compile and audit the 76 smoothing/convergence/construction candidates,
   preserving their statements through compiler repairs.
2. Construct the actual weighted-vector velocity corrector, prove the exact
   rough weak equation by inverse moving tests, and establish covariance,
   strict positivity and trace normalization for the same smoothing witnesses.
3. Choose the source parameters to close all seven conclusions of Lemma 3.
4. Construct Lemma 5's successor with rate `1−1/(128d)` and increment `3√D`,
   iterate, and discharge all inputs to the checked final representative theorem.

All Lean/Lake execution uses the Mac Actions runner. Source TeX/PDF bytes
and dependency pins are unchanged. Challenge's eight deliberate statement
holes remain separately compiled and excluded from proof-completion claims.
Counts include supporting declarations and instances, not manuscript results.
All work remains in draft PR #1. Comparator, remaining manuscript coverage,
author review, licensing and final Palomar checks remain later steps.
No merge, public release or registration has occurred.

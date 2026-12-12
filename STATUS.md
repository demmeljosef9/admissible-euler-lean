# Formalization status

Updated: 12 December 2026, 07:00 UTC / 08:00 Berlin.

## Verified checkpoint

The latest complete build and axiom audit covers **93 declarations** at
[`f746560d89fe9e8b33effe05ac411ebe9d5c1401`](https://github.com/demmeljosef9/admissible-euler-lean/tree/f746560d89fe9e8b33effe05ac411ebe9d5c1401),
[Mac ARM64 run 48887589071](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48887589071).
The library and Solution compiled, Challenge compiled separately, and the
transitive axiom reports contain only `propext`, `Classical.choice` and
`Quot.sound`. Challenge has eight intentional statement holes, excluded from
all proof-completion claims. Original evidence is retained in
[VERIFICATION.md](docs/VERIFICATION.md) and
`docs/verification/2026-12-11-tests`.

Checked coverage includes the matrix/eigenpair argument, perpendicular
vectors, the actual torus and Euclidean L² energy, quotient derivatives and
regularity, smooth tests, genuine spatial integrability, the closed solenoidal
space H, and the every-time energy bound from weak continuity and the positive
measure defect. No zero-mean assumption is imposed; singular moments remain
allowed. The source TeX and PDF are unchanged.

**No numbered paper result is yet complete. The full existence theorem remains
open.** All work stays in draft PR #1; no merge, release or registration has
occurred.

## Integrated candidate and runner

The root imports and audit request contain **287 targets**. The 194 additions
beyond the fully audited checkpoint remain DRAFT as a package. They include
actual weak Euler/subsolution definitions, derived time integrability, signed
matrix-measure bounds, the weighted Hilbert space, conditional iteration,
local convergence, a.e. limit constraints and the actual distributional Euler
limit. Localized potential/stress modules address Lemma 4's differential
identities.

The previously queued
[run 48902007225](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48902007225),
job `150395166787` at `ea4e978ecd0e68249c1360083a0cbfa8bfc40821`, eventually
started at 00:31 UTC on 12 December. **LocalizedPotential,
MeasureDensityPairing and MeasurePositivity compiled.** Earlier runs also
compiled WeakPath, SolenoidalTopology, MeasurePairing, TensorContraction,
TorusIntegration, TestSupport and LpOperator.

Two modules still failed: QuadraticForm exhausted 800000 elaboration
heartbeats, and LocalizedStress lacked the scoped matrix norm and had three
proof-expression typing issues. The next repair uses a simpler scalar
continuity/measurability composition without increasing the heartbeat budget,
and explicitly selects the existing elementwise matrix norm for coordinate
calculus. Public theorem statements and source constants are preserved.

The listener reported **Abandoned** after the local worker finished at
00:54 UTC. GitHub had already marked the job failed by 00:41 UTC, and the
later artifact upload was rejected because the job was completed. The exact
runner source identifies Abandoned with renewal ending before worker
completion; these records do not establish the underlying cause. Recovered
logs and a checksummed record are in
`docs/verification/2026-12-12-recovery`.

A fresh build of the repaired commit is the next execution step. Check the
current branch head's run before resuming; the preceding abandoned run is
not a successful build or axiom audit. All Lean/Lake execution stays on the
Mac Actions runner. Local manuscript/source checks pass.

## Preserved candidates outside the root build

Eleven files contain **103 further public theorem candidates**, not root-imported or
included in the 287-target audit:

| Module | Theorem candidates | Actual partial scope |
|---|---:|---|
| FourierTorus | 18 | Genuine Fourier approximation in ambient real Euclidean L², retaining frequency zero. |
| WaveProfile | 18 | Exact phase, potential and cutoff-wave derivative expansions. |
| ActivationTime | 3 | Positive activation time with small prefix deficit, and compact-interval mass capture. |
| SubsolutionBlend | 14 | Convex combinations with actual signed moments and the covariance correction. |
| DenseWeakContinuity | 4 | Continuity from bounded pairings on a dense set. |
| WeakRepresentative | 4 | Reconstruction of one bounded weakly continuous representative and its initial value. |
| TemporalPrimitive | 10 | Continuous scalar primitive derived from the half-line distributional identity. |
| TimeSeparatedTests | 8 | Actual product tests and exact Euler residual factorization. |
| FixedTestPairings | 7 | Integrability, primitive identification and the exact scalar Lipschitz estimate for the weighted limit. |
| TorusIntegrationByParts | 10 | Genuine periodic integration by parts and smooth divergence-free fields' membership in the existing H. |
| WaveBounds | 7 | Explicit frequency-independent constants for actual potential and velocity remainders and the material derivative. |

Their precise statement/proof differences and remaining premises are recorded
in correspondence E30–E36 and G13–G16. Read-only mathematical/API review is not
compilation. These files remain DRAFT. Additional in-progress work is not
counted until frozen and preserved with its correspondence entry.

## Next mathematical and verification work

1. Obtain compiler feedback on the repaired 287-target base, repair concrete
   failures, then run the full build and axiom audit at an exact commit.
2. Integrate the preserved candidates in coherent batches. Complete the
   actual torus integration-by-parts and smooth-solenoidal density bridge,
   then specialize representative reconstruction to the Euler limit.
3. Complete Lemma 1: solenoidal finite-dimensional approximation, Galerkin
   evolution, global bounds and genuine signed-moment compactness.
4. Complete Lemma 3: restart and splice, variable-scale smoothing, positivity,
   weighted approximation and all seven simultaneous conclusions.
5. Complete Lemma 4: quantitative cutoff-wave estimates, support and torus
   gluing, oscillatory averaging and the exact source gain/cross-term bounds.
6. Assemble Lemma 5 with rate `1−1/(128d)` and increment `3√D`, construct the
   subsolution sequence, and discharge every input to the final limit proof.

The final theorem must use one common path with the prescribed initial datum,
actual weak continuity in H and the energy inequality at every nonnegative
time. Comparator, remaining manuscript coverage, author review and Palomar
release checks are still open. See [PLAN.md](docs/PLAN.md) and
[TEX_LEAN_CORRESPONDENCE.md](docs/TEX_LEAN_CORRESPONDENCE.md).

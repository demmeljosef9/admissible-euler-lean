# Formalization status

Updated: 11 December 2026, 23:55 UTC / 12 December, 00:55 Berlin.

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

The current root imports and audit request contain **287 targets**. The 194
additions beyond the fully audited checkpoint remain DRAFT as a package. They
include actual weak Euler/subsolution definitions, derived time integrability,
positive signed-matrix-measure bounds, the weighted Hilbert space, zero-deficit
Euler, conditional geometric iteration, local convergence, preserved a.e.
constraints and the actual distributional Euler limit. Localized potential
and stress modules derive the genuine differential identities used in Lemma 4.

The last completed attempt,
[run 48894167228](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48894167228)
at `a8f1c5e5a1a2f07d7f97509dd76c5bbde6e78776`, reached Lean at 23:02 UTC.
It compiled TensorContraction, TorusIntegration, TestSupport and LpOperator.
Earlier attempts also compiled WeakPath, SolenoidalTopology and MeasurePairing.
The operator-instance diagnostic now succeeds. Four modules still had proof
elaboration/API errors: QuadraticForm, LocalizedPotential,
MeasureDensityPairing and MeasurePositivity. Focused repairs, including a
corresponding LocalizedStress normalization, are committed; none adds a
mathematical premise.

The most recently observed job for
[run 48900624923](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48900624923)
was queued without assigned steps at 23:55 UTC. GitHub has assigned no newer
job in this repository since the completed 23:02 UTC attempt. This establishes
a job-assignment blocker, not its cause. The runner terminal status has been
requested from the author. This is not compiler evidence.
All Lean/Lake execution remains on the authorized Mac Actions runner. Local
source/manuscript checks pass. Recheck the current branch head and its run
before resuming; a newer preservation commit may supersede that queued run.

Static review also found and repaired a square-root inequality elaboration
issue in GeometricIteration. Its statement and exact source constants are
unchanged. The concrete pinned-API plan for smooth-solenoidal density and
the complete Galerkin/measure extraction is now recorded in PLAN.md; proposed
replacement arguments are explicitly distinguished from implemented proofs.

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

# Formalization status

Updated: 13 December 2026, after the first completed compiler-repair cycle.

## Verified checkpoint

**Lemma 2 is complete and source-reviewed.** The actual theorem
`AdmissibleEuler.IsSubsolution.kineticEnergy_le` gives the energy bound for the
same source subsolution at every nonnegative time, including zero. The proof
retains singular matrix-valued moments and derives the a.e. energy bound from
the positive defect and trace ceiling. Weak continuity supplies every-time
validity. The generalization to all natural dimensions and the replacement
neighborhood argument are recorded in the correspondence report.

The full library/Solution build, separate Challenge build and all **448
transitive axiom checks** passed at
[`28f9170dff729651c6ede440aa34d15ee5bb59ff`](https://github.com/demmeljosef9/admissible-euler-lean/tree/28f9170dff729651c6ede440aa34d15ee5bb59ff),
[Mac ARM64 run 48950277638](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48950277638),
job `150555577574`. The reports contain only `propext`, `Classical.choice` and
`Quot.sound`. Challenge's eight deliberate statement holes are compiled
separately and excluded from proof-completion claims. Exact logs, axiom reports
and checksums are retained in `docs/verification/2026-12-12-representative`; the earlier
Lemma 2 checkpoint remains in `docs/verification/2026-12-12-analysis`.

The checked foundation includes actual weak Euler/subsolution definitions,
derived spatial and temporal integrability, signed matrix-measure positivity
and variation bounds, the actual weighted Hilbert space, deficit stability,
zero-deficit Euler solutions, conditional geometric convergence, closed a.e.
limit constraints and passage to the distributional Euler equation for a
supplied converging subsolution sequence. Localized potential/stress identities
also compile and pass their axiom checks. Fourier approximation, periodic
integration by parts, dense-test continuity and generic representative
reconstruction are checked, together with the exact cutoff-wave expansions,
uniform frequency estimates, activation choice, actual subsolution blending
and weighted oscillatory averaging. The actual scalar primitives, smooth-H
density, final same-weighted-class admissible representative implication,
source one-step arithmetic, spatial periodization, global bounded-Lipschitz
ODEs and tight finite-measure subsequences are now checked as well. No zero-mean hypothesis is imposed.

**The main existence theorem remains open.** Lemmas 1, 3, 4 and 5 still require
their analytical constructions. The final representative implication is checked for a supplied converging
subsolution sequence, whose construction remains open. All work remains in
draft PR #1; no merge, public release or Palomar registration has occurred.
The original TeX and PDF are unchanged.

## Current integration batch

The root imports and audit now request **730 targets**. The 282 additions
since the verified checkpoint remain DRAFT until a complete build and audit pass:

| Module | Candidates | Scope |
|---|---:|---|
| EnergyConservingODE | 4 | Genuine finite-dimensional global evolution from C¹ regularity and pointwise energy cancellation. |
| SpatialAdvection | 7 | Actual periodic advection, skew-adjointness and energy cancellation, including L² embeddings. |
| GalerkinSpaces | 21 theorems + 3 instances | Actual finite transverse Fourier spaces, smooth representatives, nested projections and strong convergence. |
| GalerkinEvolution | 20 theorems + 2 standard instances | Constructed bilinear Euler vector field, scalar test identity and global projected-data trajectory with exact energy. |
| MatrixMeasurePolarization | 8 | Positive finite directional measures, exact signed-entry recovery and trace mass bounds. |
| MatrixMeasureExtraction | 3 | One common subsequence for all positive polarization measures. |
| SpaceTimePeriodization | 22 | Joint smoothness, support, genuine derivative commutation and single-chart norm/integral transfer. |
| ScalarCompactness | 3 | One subsequence for countably many scalar trajectories, uniformly on every compact set. |
| GalerkinTrajectories | 22 | The same chosen evolution, joint continuous field, dense finite-mode tests and uniform pairing bounds. |
| HilbertPathLimit | 6 | Actual vector reconstruction, weak continuity, common-sequence convergence and initial-value transfer. |
| GalerkinVelocityLimit | 1 | Actual Galerkin velocity limit with prescribed datum and every-time energy ceiling. |
| WeightedMomentTightness | 11 | Product-density moments, exact exponential tails, tightness and actual Galerkin extraction. |
| GalerkinCommonLimit | 1 | One final subsequence for the same velocity and all polarization measures. |
| PeriodizedWave | 27 theorems + 1 standard instance | Actual compactly supported torus waves, linear equations, symmetry and zero integrated stress trace. |
| WeakQuadratic | 10 | Actual weak lower semicontinuity of localized directional L² energy, with operator and integral identities. |
| WeakLpLimit | 5 | Weak convergence of the same Galerkin sequence in the genuine weighted path Hilbert space. |
| FourierTestApproximation | 31 | Finite Fourier test approximation, preserving smoothness, divergence and cutoff, with uniform field/time/spatial derivative convergence. |
| WeightedMomentMarginal | 9 | Exact summed trace budget, weak-limit order and time-marginal absolute continuity, retaining spatial singularity. |
| MomentDisintegration | 8 theorems + 2 instances | Actual finite conditional kernels, weighted-time rebasing, exact reconstruction and common a.e. diagonal sum. |
| MatrixMomentLimit | 8 | Same genuine signed matrix family, symmetry, measurability and exact a.e. half-trace ceiling. |
| ChartVolume | 12 | Exact coordinate/Euclidean measure normalization and actual one-chart scalar averaging. |
| PeriodizedWaveEstimates | 7 | Fixed-constant velocity remainder and squared-energy error bounds for the same torus wave. |
| PeriodizedWaveEnergy | 17 | Actual weighted velocity energy limit and eventual quarter-mass gain, including zero cases and time restriction. |
| GalerkinTestFunctions | 11 | One finite Galerkin space for all nonnegative slices, actual L² time differentiation and projected-path identification including time zero. |

Their mathematical differences and unsupplied construction inputs are explicit
in correspondence E42–E60/G20–G24. Source/API review is not compilation.
The 119 additions after the previous 599-target batch are coherent, source-reviewed
candidates. This repair also adds explicit reports for nine exposed supporting
proofs and three projections of existing normed structures. Those 12 reports
reflect visibility/instance repairs, not additional manuscript results.

## Current compiler repair

Run `49096475725` at `9187c6c39f7ef9a078f836acade54a4400bb5254`
completed normally on 13 December. SpatialAdvection and HilbertPathLimit
compiled, confirming the two initial repairs. Independent checks then reached
errors in GalerkinEvolution, PeriodizedWave, WeakQuadratic,
FourierTestApproximation and ChartVolume. Their descendants were marked
NOT CHECKED instead of repeatedly rebuilding those failed dependencies.

The next candidate contains reviewed repairs for all five files: supporting
declarations are exposed where required by Lean's module system; existing
normed structures supply explicit seminormed projections; actual product
measures, function operations and derivative compositions are made explicit;
the Fourier convolution proofs use the APIs at the fixed pin. Statements,
defining formulas and source constants are unchanged. The same visibility
and function-normalization repairs are propagated to two downstream uses.
No global heartbeat increase or weaker proof assumption is introduced.

The saved 718-target run `48955294704`, job `150571773910`, did start on
12 December at 09:25 UTC / 10:25 Berlin. Its full log was recovered on
13 December and is preserved in `docs/verification/2026-12-13-recovery`.
Six explicit target invocations succeeded: ScalarCompactness,
EnergyConservingODE, GalerkinSpaces, MatrixMeasurePolarization,
MatrixMeasureExtraction and SpaceTimePeriodization. These used cached builds;
the complete integration and axiom gates were not reached.

Two concrete errors were found and repaired without changing statements:
SpatialAdvection now normalizes natural scalar multiplication by two, and
HilbertPathLimit exposes the scalar evaluation hidden by the weak-space dual
pairing before applying its Riesz identity. Both narrow repairs received
independent source/API review. The job was cancelled at 10:01 UTC /
11:01 Berlin; the log does not establish why. No new proof count is certified.

Sequential compilation now records actual failed targets and skips only their
dependent targets, labelled NOT CHECKED, while continuing independent modules.
This avoids rebuilding the same failed dependency several times in one job.
Any failure or skipped dependent target still fails the build. The complete
library/Solution, separate Challenge and the complete explicit audit remain required.

Run `48950661373` at `06b5fd152d0eb81cecd1eb5c5d873772d9e3a8ab`
completed normally with compiler errors. EnergyConservingODE and GalerkinSpaces
compiled; targeted API/elaboration repairs in ScalarCompactness,
SpatialAdvection, MatrixMeasurePolarization and SpaceTimePeriodization
were applied with unchanged statements. The repair run `48951166572` at
`799f26f4b97f3daf3c69e2c796c9c19467e40f46`, job `150558493183`, was marked
completed/failure while its build step remained in progress and its later
steps remained pending. The completed-job log was not yet available. No
compiler or audit success is inferred from this attempt.

The recovery commit `d03c43b29523aca3addce18b438984badb8b2f72` requested
599 reports in run `48952994750`, job `150564382132`. It remained queued
without steps when last observed at 08:54 UTC / 09:54 Berlin. This checkpoint
supersedes that candidate with the complete 718-target source batch. Follow
the workflow associated with this commit, rather than treating the old queued
run as a compiler result. No Lean/Lake process has run in ChatGPT scratch.

## Runner recovery

The reported Abandoned job was run `48902007225`, job `150395166787`, at
`ea4e978ecd0e68249c1360083a0cbfa8bfc40821`. GitHub had marked the job terminal
before the local worker finished. The exact runner source identifies this
status with renewal ending before worker completion; the available evidence
does not identify sleep, connectivity or resource pressure as the cause.
Recovered evidence is retained in `docs/verification/2026-12-12-recovery`.

Subsequent Mac jobs completed normally. The quadratic elaboration timeout was
resolved by inferring the composition argument before propagating its expected
type; no heartbeat increase or statement change was needed. Remaining errors
were localized notation/API/elaboration repairs. The workflow now has a
verified temporary idle-sleep assertion tied to the job worker, without
persistent power-setting changes. All Lean/Lake execution stays on the Mac.

The same terminal-job/running-step pattern recurred on run `48951166572`.
The underlying cause remains unestablished. The next check compiles the new
modules in separate sequential invocations, records per-target time and memory
plus machine/swap totals, and retains the complete library, separate Challenge
and explicit axiom-audit gates. This is a diagnostic/recovery change; it makes
no claim that resource pressure caused the interruption.

The repository connection can queue verification and retrieve server results;
it cannot restart the Mac's runner process or inspect its local terminal.
The completed logs are now available and concrete compiler repair has resumed.
The verified count remains 448 until a complete build and audit passes. Do not
accumulate more uncompiled proof modules merely to increase the draft count.
The current source and its correspondence are the recovery checkpoint, not a
completed formalization.

## Next mathematical work

1. Recover the interrupted job output and compile/audit the current 730 targets.
2. Verify the actual common velocity/moment limit, disintegration and signed
   family; complete defect positivity and the integrated finite-mode equation,
   then pass to the full smooth test class and assemble every field of Lemma 1.
3. Complete Lemma 3: restart and splice, variable-scale smoothing, positivity,
   weighted approximation and all seven conclusions for common witnesses.
4. Verify the actual periodized wave, trace and one-cutoff energy candidates;
   complete the stress remainder, cutoff mass, finite cuboid assembly, strict
   positivity and exact gain/cross-term constants for the same witnesses.
5. Assemble Lemma 5 with rate `1−1/(128d)` and increment `3√D`, construct the
   sequence, and apply the checked final representative implication.

Comparator, the remaining manuscript coverage, author review and final Palomar
release checks remain open. See [PLAN.md](docs/PLAN.md),
[VERIFICATION.md](docs/VERIFICATION.md) and
[TEX_LEAN_CORRESPONDENCE.md](docs/TEX_LEAN_CORRESPONDENCE.md).

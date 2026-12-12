# Formalization status

Updated: 12 December 2026, after the 08:27 UTC / 09:27 Berlin runner interruption.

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

The root imports and audit now request **599 targets**. The 151 additions
since the verified checkpoint remain DRAFT until a complete build and audit pass:

| Module | Candidates | Scope |
|---|---:|---|
| EnergyConservingODE | 4 | Genuine finite-dimensional global evolution from C¹ regularity and pointwise energy cancellation. |
| SpatialAdvection | 7 | Actual periodic advection, skew-adjointness and energy cancellation, including L² embeddings. |
| GalerkinSpaces | 21 theorems + 3 instances | Actual finite transverse Fourier spaces, smooth representatives, nested projections and strong convergence. |
| GalerkinEvolution | 13 | Constructed bilinear Euler vector field, scalar test identity and global projected-data trajectory with exact energy. |
| MatrixMeasurePolarization | 8 | Positive finite directional measures, exact signed-entry recovery and trace mass bounds. |
| MatrixMeasureExtraction | 3 | One common subsequence for all positive polarization measures. |
| SpaceTimePeriodization | 22 | Joint smoothness, support, genuine derivative commutation and single-chart norm/integral transfer. |
| ScalarCompactness | 3 | One subsequence for countably many scalar trajectories, uniformly on every compact set. |
| GalerkinTrajectories | 22 | The same chosen evolution, joint continuous field, dense finite-mode tests and uniform pairing bounds. |
| HilbertPathLimit | 6 | Actual vector reconstruction, weak continuity, common-sequence convergence and initial-value transfer. |
| GalerkinVelocityLimit | 1 | Actual Galerkin velocity limit with prescribed datum and every-time energy ceiling. |
| WeightedMomentTightness | 10 | Product-density moments, exact exponential tails, tightness and actual Galerkin extraction. |
| GalerkinCommonLimit | 1 | One final subsequence for the same velocity and all polarization measures. |
| PeriodizedWave | 27 | Actual compactly supported torus waves, linear equations, symmetry and zero integrated stress trace. |

Their mathematical differences and unsupplied construction inputs are explicit
in correspondence E42–E53/G20–G21. Source/API review is not compilation.
Further work in progress is not included in these counts.

Run `48950661373` at `06b5fd152d0eb81cecd1eb5c5d873772d9e3a8ab`
completed normally with compiler errors. EnergyConservingODE and GalerkinSpaces
compiled; targeted API/elaboration repairs in ScalarCompactness,
SpatialAdvection, MatrixMeasurePolarization and SpaceTimePeriodization are
were applied with unchanged statements. The repair run `48951166572` at
`799f26f4b97f3daf3c69e2c796c9c19467e40f46`, job `150558493183`, was marked
completed/failure while its build step remained in progress and its later
steps remained pending. The completed-job log was not yet available. No
compiler or audit success is inferred from this attempt.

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

## Next mathematical work

1. Recover the interrupted job output and compile/audit the current 599 targets.
2. Verify the constructed common velocity/moment limit; preserve the exact
   summed trace budget, disintegrate the limit and pass the full source test
   equation, completing Lemma 1.
3. Complete Lemma 3: restart and splice, variable-scale smoothing, positivity,
   weighted approximation and all seven conclusions for common witnesses.
4. Verify the actual periodized wave equations and trace, then complete finite
   cuboid assembly, strict positivity and the exact gain/cross-term constants.
5. Assemble Lemma 5 with rate `1−1/(128d)` and increment `3√D`, construct the
   sequence, and apply the checked final representative implication.

Comparator, the remaining manuscript coverage, author review and final Palomar
release checks remain open. See [PLAN.md](docs/PLAN.md),
[VERIFICATION.md](docs/VERIFICATION.md) and
[TEX_LEAN_CORRESPONDENCE.md](docs/TEX_LEAN_CORRESPONDENCE.md).

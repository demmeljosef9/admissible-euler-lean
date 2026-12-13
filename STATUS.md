# Formalization status

Updated: 13 December 2026, with the next build queued and a small follow-on proof batch prepared.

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

The root imports and audit now request **744 targets**. The 296 additions
since the verified checkpoint remain DRAFT until a complete build and audit pass:

| Module | Candidates | Scope |
|---|---:|---|
| EnergyConservingODE | 4 | Genuine finite-dimensional global evolution from C¹ regularity and pointwise energy cancellation. |
| SpatialAdvection | 7 | Actual periodic advection, skew-adjointness and energy cancellation, including L² embeddings. |
| GalerkinSpaces | 21 theorems + 3 instances | Actual finite transverse Fourier spaces, smooth representatives, nested projections and strong convergence. |
| GalerkinEvolution | 20 theorems + 1 continuity instance | Constructed bilinear Euler vector field, scalar test identity and global projected-data trajectory with exact energy. |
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
| VelocityMomentKernel | 6 | Actual directional velocity-density kernel, measurable set-mass identities and exact uniform mass bound. |
| KernelOrder | 2 | Continuous-test measure order and one common a.e. kernel order from product-measure domination. |
| GalerkinWeakEquation | 3 | Actual finite-mode weak equation, time-zero boundary term with projected datum and one cutoff for all regularized tests. |
| PeriodizedStressEstimates / PeriodizedWave | 4 | Same-wave stress decomposition, actual material-potential bound and explicit elementwise stress remainder. |

Their mathematical differences and unsupplied construction inputs are explicit
in correspondence E42–E63/G20–G25. Source/API review is not compilation.
The 119 additions after the previous 599-target batch are coherent, source-reviewed
candidates. This repair also adds explicit reports for nine exposed supporting
proofs, one existing matrix norm structure and one inherited continuity property.
Those eleven reports
reflect visibility/instance repairs, not additional manuscript results.

## Current compiler repair

The earlier repair jobs were processed and completed normally. Run
[`49100085054`](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49100085054)
at `9083fd5ebf4ff836a1249593e473f231e283b068`, job `151035962156`,
compiled FourierTestApproximation and PeriodizedWaveEnergy. Previous repair
runs compiled SpatialAdvection, HilbertPathLimit, WeakQuadratic, ChartVolume,
PeriodizedWave and PeriodizedWaveEstimates.

Run [`49101841679`](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49101841679)
at `f2137249333e6007d9f57a67fc6811fa8c151c50`, job `151041518482`,
compiled GalerkinTrajectories in 20 seconds. Ten new modules have now compiled
individually during recovery. Four newly reached modules reported errors:
GalerkinVelocityLimit, WeightedMomentTightness, WeakLpLimit and
GalerkinTestFunctions. Their focused repairs are ready for compilation.

The velocity and weighted-L² repairs expose the actual composed functions and
continuous inclusion. The moment repair makes previously omitted section
hypotheses explicit: measurability, equality to the actual slice L² class and
the energy ceiling. The identical common-limit hypothesis omission is repaired
in WeightedMomentMarginal and MatrixMomentLimit. These are corrections to
DRAFT auxiliary signatures, recorded precisely in E52/E57/E59; the Galerkin
construction already supplies the hypotheses, with the same measures and exact
trace bound. The test-function repair uses typed derivative helpers and actual
integrability; its one index for all nonnegative slices and its endpoint-zero
conclusion are unchanged. Focused peer reviews found no concrete blocker.

The next sequential diagnostic list contains the eight unresolved targets and
four small follow-on modules. Previously built targets remain dependencies of
the full library/Solution gate. No result from those follow-on modules has
been compiled or axiom-audited.
The temporary instance diagnostic is retired; its original raw failures remain
preserved. No successful full audit is inferred from individual module builds.

No heartbeat or transparency override is introduced. Descendants of actual
failures remain NOT CHECKED. Full library/Solution, separate Challenge and every
requested axiom report are required. No Lean/Lake process has run in ChatGPT
scratch. All 296 reports beyond the fully verified 448 remain DRAFT.

The previously interrupted 718-target job's complete log was recovered on
13 December and is preserved in `docs/verification/2026-12-13-recovery`.
The older Abandoned-job evidence is in `docs/verification/2026-12-12-recovery`;
its cause was not established. These historical interruptions do not describe
those successfully assigned repair jobs. The 729-target successor run
49103517568 at `cc866f34caa2ee160e5bc26197e9c36cd05906dd`, job
`151046797284`, remained queued with no job steps through 11:37 UTC / 12:37
Berlin. That is a lack of compiler feedback, not a new Lean failure; the
runner's underlying state has not been established. A runner-status question
was sent to the author. During that wait, the four coherent follow-on modules
above were prepared and source-reviewed. They add 15 DRAFT reports; the
complete verification gates and fixed pins remain unchanged. Further expansion
is held while this concrete batch awaits compiler feedback.

## Next mathematical work

1. Compile and audit the current 744 targets; repair the newly reached descendants.
2. Verify the actual common velocity/moment limit, disintegration, signed
   family, velocity-density kernel, order bridge and finite-mode equation.
   Prove the localized limiting inequality and defect positivity; pass the
   equation to the same limits and full smooth test class, then assemble
   every field of Lemma 1.
3. Complete Lemma 3: restart and splice, variable-scale smoothing, positivity,
   weighted approximation and all seven conclusions for common witnesses.
4. Verify the actual periodized wave, trace and one-cutoff energy candidates;
   verify the stress remainder, then complete cutoff mass, finite cuboid assembly, strict
   positivity and exact gain/cross-term constants for the same witnesses.
5. Assemble Lemma 5 with rate `1−1/(128d)` and increment `3√D`, construct the
   sequence, and apply the checked final representative implication.

Comparator, the remaining manuscript coverage, author review and final Palomar
release checks remain open. See [PLAN.md](docs/PLAN.md),
[VERIFICATION.md](docs/VERIFICATION.md) and
[TEX_LEAN_CORRESPONDENCE.md](docs/TEX_LEAN_CORRESPONDENCE.md).

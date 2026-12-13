# Formalization status

Updated: 13 December 2026, after recovering the first 744-target compiler result.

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

The Mac accepted the saved checkpoint and completed
[run 49105069855](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49105069855)
at `d51d826fdeb4ab1319e1e0f7095e7cf20efa3bbf`, job `151051698633`.
The build ran on 13 December at 11:47–11:50 UTC / 12:47–12:50 Berlin;
its log was recovered when work resumed at 14:25 UTC / 15:25 Berlin.

GalerkinVelocityLimit, WeakLpLimit and PeriodizedStressEstimates compiled.
PeriodizedWave rebuilt with the actual stress-decomposition wrapper, and
PeriodizedWaveEstimates rebuilt successfully too. Thirteen new modules have
now compiled individually during recovery. The complete build remains blocked
by exactly two reported errors at this dependency layer:

- WeightedMomentTightness: its bundled finite-measure mass proof needs an
  explicit unfolding of the same underlying measure.
- GalerkinTestFunctions: the last derivative-identification proof has an
  elaboration timeout when composing the Galerkin-valued derivative. The next
  proof composes the same projection/inclusions directly on the ambient L² path.

Run [49121740953](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49121740953)
at `ff11300d58b74bcd6185cef20279356ed8ec068f`, job `151104396789`,
completed at 14:31 UTC / 15:31 Berlin. It removed the derivative timeout and
reported two explicit conversion mismatches. The finite-measure proof now
uses the pinned `FiniteMeasure.toMeasure_mk` constructor bridge. The derivative
proof carries its generic derivative directly into half-line uniqueness,
avoiding an intermediate concrete annotation with a different inherited
additive/module instance path. The same canonical operations are retained.

These repairs preserve the public statements, actual witnesses, energy
constants and endpoint zero. No new audit target, hypothesis, norm instance
or heartbeat/transparency override is introduced. Descendants of those failed
targets remain NOT CHECKED. Full library/Solution, separate Challenge and every
one of the 744 requested axiom reports still must pass; all 296 additions beyond
the fully checked 448 remain DRAFT. The unchanged manuscript passed its hash
check, and no Lean/Lake process has run in ChatGPT scratch.

The earlier queued job was superseded normally by the saved checkpoint; the
subsequent Mac run supplies actual compiler feedback. Historical queue and
Abandoned-job observations remain in the verification record, with no claimed
cause. Further module expansion is held until the concrete errors in the
current batch are resolved.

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

# Formalization status

Updated: 13 December 2026, after the complete 744-target build and axiom audit.

## Verified checkpoint

**Lemma 2 is complete and source-reviewed.** The actual theorem
`AdmissibleEuler.IsSubsolution.kineticEnergy_le` gives the energy bound for the
same source subsolution at every nonnegative time, including zero. The proof
retains singular matrix-valued moments and derives the a.e. energy bound from
the positive defect and trace ceiling. Weak continuity supplies every-time
validity. The generalization to all natural dimensions and the replacement
neighborhood argument are recorded in the correspondence report.

The full library/Solution build, separate Challenge build and all **744
transitive axiom checks** passed at
[`13ad5c3f01636fe96d2e2d7193c740ef91edf95d`](https://github.com/demmeljosef9/admissible-euler-lean/tree/13ad5c3f01636fe96d2e2d7193c740ef91edf95d),
[Mac ARM64 run 49125820106](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49125820106),
job `151117213377`. The audit completed at 15:10:49 UTC / 16:10:49 Berlin.
Every report contains only `propext`, `Classical.choice` and `Quot.sound`.
The saved reports were independently parsed against the unchanged 744-name
list. Challenge's eight deliberate statement holes are compiled separately
and excluded from proof-completion claims. Exact logs, axiom reports and
checksums are retained in `docs/verification/2026-12-13-galerkin-waves`;
earlier verified checkpoints remain in the verification history.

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

## Newly checked construction components

The following 296 additional targets are now compiled and axiom-audited,
beyond the earlier 448-target checkpoint. Conditional results retain their
explicit construction inputs; this count is not a count of manuscript lemmas.

| Module | Audited targets | Scope |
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

Their exact mathematical differences and remaining construction inputs are
recorded in correspondence E42–E63/G20–G25. The count includes nine supporting
proof witnesses exposed for public definitions, one existing matrix norm
structure and one inherited continuity property. These reports do not count
as additional manuscript results.

## Recovery outcome

All targets in the prior 744 batch now pass together. The checked chain
constructs actual Galerkin paths, one common velocity/moment subsequence,
time disintegration preserving spatial singularities, a symmetric measurable
signed matrix family with the exact half-trace ceiling, the finite-mode weak
equation, the actual velocity-density kernel, and a common-null-set order
bridge. The same localized torus waves have checked linear equations, zero
integrated stress trace, remainder bounds and one-cutoff weighted energy gain.

The limiting positive defect and full-test weak equation are still missing
from Lemma 1. No new numbered source result is declared complete. The original
TeX/PDF bytes and all pins are unchanged. Compiler repairs and historical
runner observations are retained in the verification record, without an
inferred cause for the Abandoned job. No Lean/Lake process ran locally.

## Current follow-on batch

The next build requests **757 reports**, adding 13 DRAFT theorems to the
verified 744-target base. Four new modules preserve the existing constructions:

| Module | New reports | Exact scope |
|---|---:|---|
| GalerkinMomentLowerBound | 2 | Actual velocity-kernel localized Fatou inequality along the same Galerkin sequence. |
| RationalMeasurePositivity | 2 | Rational whole-measure inequalities imply matrix positivity outside one common time-null set. |
| PolarizationCombination | 7 | Exact finite positive/negative quadratic combinations and their convergence along the same common moment limits. |
| GalerkinFullTestEquation | 2 | Uniform test-residual error and vanishing full smooth-test Galerkin residual, retaining projected initial data. |

The first expanded Mac run, `49128071338` at `b11b6ad4818797e09a0ce3600d1f59614e8f4831`,
compiled RationalMeasurePositivity. The other three modules failed on scalar
coercions, finite-sum syntax, finite-measure coercions and elaboration; the
complete gate and axiom audit therefore remain pending. The next repair keeps
all 13 public statements unchanged. Correspondence E64–E67 records their exact
statements, replacement arguments and remaining inputs. The second run,
`49128994504` at `95249447b56130c814831049fb728eb96919b23d`, also compiled
GalerkinMomentLowerBound. PolarizationCombination and GalerkinFullTestEquation
still need small scalar/bundle and tolerance coercion repairs; the earlier
full-test timeout is resolved. The 757-report audit remains pending. In particular, they do not yet combine the Fatou inequality with the
polarization limits, prove actual defect positivity, or pass the nonlinear
residual to the signed limiting family. Lemma 1 remains OPEN.

## Next mathematical work

1. Prove localized Fatou lower semicontinuity for the actual velocity kernel;
   combine the same finite polarization limits and obtain defect positivity
   on one common time-null set.
2. Prove the full smooth-test Galerkin residual tends to zero, pass that same
   residual to the common velocity/moment limit, then assemble every field
   of Lemma 1. The four follow-on modules are DRAFT and remain outside the verified
   744-count until the complete 757-target gate passes.
3. Complete Lemma 3: restart and splice, variable-scale smoothing, positivity,
   weighted approximation and all seven conclusions for common witnesses.
4. Use the checked wave estimates to prove strict Reynolds positivity, cutoff
   mass, finite cuboid assembly and exact gain/cross-term constants.
5. Assemble Lemma 5 with rate `1−1/(128d)` and increment `3√D`, construct the
   sequence, and apply the checked final representative implication.

Comparator, the remaining manuscript coverage, author review and final Palomar
release checks remain open. See [PLAN.md](docs/PLAN.md),
[VERIFICATION.md](docs/VERIFICATION.md) and
[TEX_LEAN_CORRESPONDENCE.md](docs/TEX_LEAN_CORRESPONDENCE.md).

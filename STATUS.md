# Formalization status

Updated: 13 December 2026, after the complete 757-target verification.

## Verified checkpoint

The full library/Solution build, separate Challenge build and all **757
transitive axiom checks** passed at
[`0eb5fd2fd00c5c6578a19e67f47e140dc3ff0225`](https://github.com/demmeljosef9/admissible-euler-lean/tree/0eb5fd2fd00c5c6578a19e67f47e140dc3ff0225),
[Mac ARM64 run 49129507014](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49129507014),
job `151129032363`. The audit completed at 15:46:33 UTC / 16:46:33 Berlin.
Every report contains only `propext`, `Classical.choice` and `Quot.sound`.
The saved reports were independently parsed against the unchanged 757-name
list before any further expansion. Exact logs, reports and checksums are in
`docs/verification/2026-12-13-galerkin-tests`. The earlier 744-target evidence
remains in `docs/verification/2026-12-13-galerkin-waves`.

**Lemma 2 is complete and source-reviewed.**
`AdmissibleEuler.IsSubsolution.kineticEnergy_le` gives the energy bound for
the same source subsolution at every nonnegative time, including zero,
retaining singular matrix-valued moments. Its generalization to every natural
dimension and replacement neighborhood argument are recorded in the ledger.

**The main existence theorem remains open.** Lemmas 1, 3, 4 and 5 still need
their remaining construction steps. The declaration count includes supporting
lemmas and instances; it is not a count of manuscript results. Challenge's
eight deliberate statement holes are compiled separately and excluded from
proof-completion claims. The original TeX/PDF bytes and all dependency pins
are unchanged. All Lean/Lake execution uses the Mac Actions runner.

## Checked mathematical components

| Component | Checked scope and limits |
|---|---|
| Definitions and analysis | Actual torus, Euclidean L², solenoidal space, source tests, weak Euler/subsolutions, genuine signed-measure pairings and spatial/time integrability. No zero-mean hypothesis. |
| Galerkin construction | Actual finite Fourier spaces, global energy-conserving trajectories, prescribed projected data, one common velocity/moment subsequence, weak continuity and every-time energy bound. |
| Limiting moments | Exact summed trace marginal, finite conditional kernels preserving spatial singularities, symmetric measurable signed matrix family and exact a.e. half-trace ceiling. |
| Localized lower bound | Actual directional velocity kernel, localized weak lower semicontinuity and time-integrated Fatou inequality on the same sequence. |
| Polarization and order tools | Exact positive/negative finite combinations and their convergence; continuous-test measure order, common-null-set kernel order and rational whole-measure positivity. Their final combination into the actual defect is still a draft. |
| Galerkin weak equation | Finite-mode equation, source-test regularization, uniform residual comparison and vanishing residual for every original smooth divergence-free test, with P_Nu₀ retained until the limit. |
| Localized waves | Actual spatial periodization, linear equations, zero integrated stress trace, fixed-constant velocity/stress remainders and one-cutoff weighted energy gain. Strict positivity and finite assembly remain open. |
| Final limit implication | Weighted convergence and the actual admissible representative for a supplied converging subsolution sequence. Constructing that sequence remains open. |

The 13 additions in the successful 757 batch are GalerkinMomentLowerBound (2),
RationalMeasurePositivity (2), PolarizationCombination (7) and
GalerkinFullTestEquation (2). Correspondence E64–E67 records their statements,
replacement arguments and exact remaining inputs. Earlier E42–E63/G20–G25
retain the complete 744-target evidence. All elaboration repairs preserved
the public statements, coefficients, constants, witnesses and endpoints;
no heartbeat, transparency or replacement norm was introduced.

## Recovered candidate work

The branch at `0f6607b082d321ac9e2df078128ed1adaf9bd9a3` was recovered
from the previous chat together with four unpublished proof drafts. Run
49131824037 failed only on a measure-order elaboration in GalerkinMomentOrder;
VelocityQuadraticMeasure compiled. The repair preserves every statement.

The next build requests **789 reports**: the prior 18 candidate targets plus
14 in GalerkinNonlinearLimit, GalerkinLimitEquation, GalerkinSubsolution and
PeriodizedWavePositivity. The first three draft modules assemble an actual
Lemma 1 witness, including its nonlinear weak equation and every source
field, for arbitrary initial data and every permitted generalized energy.
The wave module absorbs the actual remainders after the leading quarter-margin
is supplied. These are recovered candidates, outside the verified 757 count
until the complete build and audit pass. E68–E77/G26 record exact scope.

Run 49133077086 compiled the actual positive defect. Four nonlinear-limit
and five wave-positivity elaboration errors are repaired without changing
their public statements. The source existence theorem now additionally
exposes the constructed Borel measurable moment pairings. Run 49133785024
compiled the nonlinear limit and all seven wave-positivity targets. One
residual-expression rewrite in the limiting equation is repaired; the
complete 789-target gate remains pending.

## Next mathematical work

1. Compile and audit the actual product order, kernel reconstruction and
   positive-defect assembly, retaining the same u₀, v, index map and ν.
2. Pass the original nonlinear test term to the same signed moment family,
   combine the linear limits and vanishing Galerkin residual, and assemble
   every field of Lemma 1. Recover every generalized energy Ebar≥E[u₀].
3. Complete Lemma 3: restart/splice, variable-scale smoothing, strict
   positivity, weighted approximation and all seven conclusions.
4. Complete Lemma 4: actual-wave positivity, cutoff mass, finite cuboid
   assembly and exact energy/cross-term constants.
5. Assemble Lemma 5 with rate `1−1/(128d)` and increment `3√D`, construct the
   source sequence and apply the checked final representative implication.

All work remains in draft PR #1. Comparator, remaining manuscript coverage,
author review, release licensing and final Palomar checks remain open.
No merge, public release or Palomar registration has occurred.
See [PLAN.md](docs/PLAN.md), [VERIFICATION.md](docs/VERIFICATION.md) and
[TEX_LEAN_CORRESPONDENCE.md](docs/TEX_LEAN_CORRESPONDENCE.md).

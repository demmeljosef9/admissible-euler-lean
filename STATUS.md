# Formalization status

Updated: 13 December 2026.

## Verified main-existence checkpoint

The full library/Solution build, separate Challenge build and all **1214
transitive axiom checks** passed at
[`f717bdf1cb9f4120224603fbbd564d4500a03600`](https://github.com/demmeljosef9/admissible-euler-lean/tree/f717bdf1cb9f4120224603fbbd564d4500a03600),
[Mac ARM64 run 49160854068](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49160854068),
job `151229147516`, at 20:41:46 UTC / 21:41:46 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256, exact commit and every report were
independently verified against the unchanged 1214-name audit list.
Evidence: `docs/verification/2026-12-13-main-existence`.

## Mathematical completion

**Theorem 1, its complete proof chain in Lemmas 1–5, and the constructed
solution's almost-everywhere energy equality are proved and axiom-audited.**
Independent AI source reviews are recorded in the correspondence ledger.
For every dimension d>1 and arbitrary divergence-free Euclidean L² datum
on the unit torus, the construction gives one global weakly continuous
Euler solution with the exact initial datum and kinetic energy at most its
initial energy at every nonnegative time. No zero-mean or extra regularity
hypothesis is imposed. The same constructed solution has equality to its
initial energy almost everywhere.

The proof constructs its Galerkin subsolution, actual variable-scale
smoothing, localized oscillation, quantitative successor, iterating sequence,
weighted limit and weakly continuous representative. No analytic existence
premise remains in the final theorems. Singular input matrix moments,
original tests nonzero at time zero, common witnesses and all source
quantitative constants are retained.

| Source result | Lean declaration | Module |
|---|---|---|
| Lemma 1 | `exists_subsolution_measurable_moment` | `GalerkinSubsolution` |
| Lemma 2 | `IsSubsolution.kineticEnergy_le` | `Subsolution` |
| Lemma 3 | `IsSubsolution.exists_smoothing` | `Smoothing` |
| Lemma 4 | `exists_local_oscillation` | `LocalOscillation` |
| Lemma 5 | `IsSubsolution.exists_perturbation_step` | `ConvexIntegrationStep` |
| Theorem 1 | `exists_admissible_weak_euler_solution`, `globalAdmissibleEulerExistence` | `AdmissibleExistence` |
| A.e. energy equality U3 | `exists_admissible_weak_euler_solution_energy_eq_ae` | `AdmissibleEnergyEquality` |
| Explicit standalone T1/U3 statement | `main_existence_specification` | `Solution` |

All names have namespace prefix `AdmissibleEuler.`

## Remaining source scope

The primary target is Theorem 1 and its full proof chain. Theorem 2
(weak–strong uniqueness), U1 (nonuniqueness/positive-deficit equivalence),
U2 (the whole-space extension) and U4 (inactivity for a global smooth solution)
remain open. U3 is an existential a.e. assertion, not all-time energy equality
or a two-time energy inequality.

The formalization uses smooth periodic lifts and real-time extensions
(R6/R7), and a.e.-measurable pairings for general auxiliary moment families
(R9). These conventions and their unproved alternative-formalism equivalences
remain explicit. The L1 witness has stronger Borel moment pairings. The
final Euler predicate contains no auxiliary moment-family field. Replacement
proofs include cofinal Fourier boxes, integrated weighted convergence and a
sufficient finite dimension factor in the intermediate defect estimate.
The immutable manuscript bytes and dependency pins are unchanged.

## Independent verification and continuation

The official Comparator passed at
[`0eb54e0216270a03e1b87a3f2562936b2fe587de`](https://github.com/demmeljosef9/admissible-euler-lean/tree/0eb54e0216270a03e1b87a3f2562936b2fe587de),
[Linux run 49161681914](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49161681914),
job `151231813563`, on 13 December 2026. All nine theorem types and thirteen
canonical definition bodies were accepted in separate environments. The
exported proof was accepted by con-ron, Nanoda and Lean's default kernel;
con-ron reports 72,000 accepted declarations. The downloaded artifact hash
and exact source commit were independently checked. Unchanged evidence is in
`docs/verification/2026-12-13-comparator`. The nine deliberate Challenge
statement holes remain separate from all proof-completion claims.

All Lean/Lake execution uses GitHub Actions. Ordinary proof compilation runs
on Mac ARM64; the Comparator uses Linux for its required sandbox. PR #1 remains
draft for review. AI source review is distinct from human author review.
Licensing, final release metadata and registration remain later steps.
No merge, public release or Palomar registration has occurred.

## Verified forward U1 and active converse

The forward implication of U1 and its initial-trace/tensor-moment bridges
passed the full build and all 1222 axiom checks at
`8f97a3475942628cf155e0e11365f579c8851bdd`,
[Mac run 49167830688](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49167830688),
job `151251395966`, at 21:45:13 UTC / 22:45:13 Berlin on 13 December 2026.
Its artifact hash, exact source commit and every axiom report were independently
verified. Evidence: `docs/verification/2026-12-13-nonuniqueness-forward`.

The converse is implemented as nine new candidate declarations (E139–E145):
arbitrary-small smoothing, small pairing for one local wave, a strengthened
actual successor, summable pairing-preserving iteration, actual subsolution
separation, and the final two-solution construction and equivalence.
The 1231-target build/audit is pending. These candidates are not counted as
checked. The next step is Actions compilation, any compiler corrections,
and the exact full-gate artifact review. T2/U2/U4 remain open.

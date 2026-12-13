# Admissible Euler in Lean

Formalization of Josef Demmel and Emil Wiedemann, **Global existence of
admissible weak solutions for the incompressible Euler equations**,
[arXiv:2612.15427v1](https://arxiv.org/abs/2612.15427v1).

## Proved primary result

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

## Verification

The full library/Solution build, separate Challenge build and all **1214
transitive axiom checks** passed at
[`f717bdf1cb9f4120224603fbbd564d4500a03600`](https://github.com/demmeljosef9/admissible-euler-lean/tree/f717bdf1cb9f4120224603fbbd564d4500a03600),
[Mac ARM64 run 49160854068](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49160854068),
job `151229147516`, at 20:41:46 UTC / 21:41:46 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256, exact commit and every report were
independently verified against the unchanged 1214-name audit list.
Evidence: `docs/verification/2026-12-13-main-existence`.

## Main declarations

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

## Source coverage and conventions

The primary target is Theorem 1 and its full proof chain. Theorem 2
(weak–strong uniqueness), U2 (the whole-space extension) and U4 (inactivity
for a global smooth solution) remain open. U1 is now checked at the
1231-target checkpoint described below. U3 is an existential a.e. assertion, not all-time energy equality
or a two-time energy inequality.

The formalization uses smooth periodic lifts and real-time extensions
(R6/R7), and a.e.-measurable pairings for general auxiliary moment families
(R9). These conventions and their unproved alternative-formalism equivalences
remain explicit. The L1 witness has stronger Borel moment pairings. The
final Euler predicate contains no auxiliary moment-family field. Replacement
proofs include cofinal Fourier boxes, integrated weighted convergence and a
sufficient finite dimension factor in the intermediate defect estimate.
The immutable manuscript bytes and dependency pins are unchanged.

## Independent verification and review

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

## Verified nonuniqueness equivalence and active T2 work

Both directions of U1 passed the complete build and all 1231 axiom checks
at `f27a1d58836307eb3a8d8c8f6628e4056b059528`,
[Mac run 49169305950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49169305950),
job `151256126017`, at 21:59:56 UTC / 22:59:56 Berlin on 13 December 2026.
The artifact hash, exact source commit and every report were independently
verified. Evidence: `docs/verification/2026-12-13-nonuniqueness`.

`AdmissibleEuler.nonunique_iff_exists_positive_deficit_subsolution` proves
that, for every d>1 and arbitrary solenoidal L2 datum, admissible nonuniqueness
is equivalent to a positive-deficit subsolution with exactly the same datum
and initial-energy ceiling. Distinctness is at a nonnegative time. The
converse constructs two actual iterations while retaining a separating smooth
test pairing. No analytic or iteration premise remains. The source comparison
was independently AI-reviewed. The earlier independent Comparator evidence
applies to the primary-existence snapshot, not to the new U1 theorem.

The active T2 candidates provide genuine C1 torus calculus, pressure/transport
cancellations, a finite closed-cylinder classical Euler predicate, fixed-test
endpoint identities, continuous weak/strong pairings, and scalar Gronwall.
C1 cutoff preparation handles arbitrary exterior time extensions. These
candidates await their own Actions gate. The full C1 test-density, moving-test,
strong-energy and weak–strong uniqueness proof remain unfinished. T2/U2/U4
are not counted complete, and no global C1 extension or C-infinity premise
has been added to the source strong solution.

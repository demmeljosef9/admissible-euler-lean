# Admissible Euler in Lean

Formalization of Josef Demmel and Emil Wiedemann, **Global existence of
admissible weak solutions for the incompressible Euler equations**,
[arXiv:2612.15427v1](https://arxiv.org/abs/2612.15427v1).

## Proved results

For every d>1 and arbitrary divergence-free Euclidean L² datum on the unit
torus, the construction gives one global weakly continuous Euler solution
with the prescribed initial datum and kinetic energy bounded by its initial
energy at every nonnegative time. The same constructed solution has equality
to its initial energy almost everywhere. No zero-mean or extra regularity
hypothesis is imposed.

The full Lemmas 1–5 proof chain constructs the Galerkin subsolution, actual
smoothing, localized oscillation, quantitative successor, iterating sequence,
weighted limit and weakly continuous representative. No analytic existence
premise remains in the final theorem.

U1 is also complete: admissible nonuniqueness for any fixed datum is equivalent
to existence of a positive-deficit subsolution with that same datum and exact
initial-energy ceiling. Distinctness is at a nonnegative time. The forward
proof uses the actual midpoint; the converse constructs two solutions while
preserving one separating smooth test pairing through the iterations.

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
| Nonuniqueness criterion U1 | `nonunique_iff_exists_positive_deficit_subsolution` | `Nonuniqueness` |
| Standalone T1/U3 statement | `main_existence_specification` | `Solution` |

All names have namespace prefix `AdmissibleEuler.`

## Verification

The full library/Solution build, separate Challenge and all **1231 explicit
transitive axiom checks** passed at
[`f27a1d58836307eb3a8d8c8f6628e4056b059528`](https://github.com/demmeljosef9/admissible-euler-lean/tree/f27a1d58836307eb3a8d8c8f6628e4056b059528),
[Mac run 49169305950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49169305950),
job `151256126017`, at 21:59:56 UTC / 22:59:56 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The artifact ZIP hash, exact source commit and every report were independently
verified against the unchanged 1231-name list; parsed JSON equals the saved
artifact JSON. Original evidence is in `docs/verification/2026-12-13-nonuniqueness`.

## Independent primary-existence verification

The primary-existence snapshot passed the official Comparator at
[`0eb54e0216270a03e1b87a3f2562936b2fe587de`](https://github.com/demmeljosef9/admissible-euler-lean/tree/0eb54e0216270a03e1b87a3f2562936b2fe587de),
[Linux run 49161681914](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49161681914).
All nine theorem types and thirteen canonical definitions were accepted in
separate environments, and con-ron, Nanoda and Lean's default kernel accepted
the exported proof. Con-ron reports 72,000 accepted declarations. Evidence:
`docs/verification/2026-12-13-comparator`.

That independent-kernel result applies to its exact primary-existence snapshot.
The new U1 theorem has the separate full Mac build and 1231-target axiom
verification above; an independent Comparator check of U1 is not claimed.
Nine deliberate Challenge statement holes remain separate from all Solution
proof-completion claims. Source comparison was independently AI-reviewed;
human author review is not claimed.

## Source coverage and conventions

Theorem 2 is **excluded at the user's explicit request** on 13 December 2026.
Its unfinished candidate development was removed from the active proof tree
and preserved in commit history at
[`d8113d0e`](https://github.com/demmeljosef9/admissible-euler-lean/tree/d8113d0e0bbffbff1f91766c673eb6649fe048d4).
No T2 candidate is counted as a proved result or a blocker to the requested scope.

The informal whole-space extension U2 and global-smooth-solution inactivity
interpretation U4 are not formalized. U3 is almost-everywhere energy equality,
not all-time equality or a two-time energy inequality. The periodic-lift and
real-time-extension conventions R6/R7 and a.e.-measurable auxiliary moment
convention R9 remain explicit in the correspondence ledger. Their alternative
formalism equivalences are not claimed. Source bytes and dependency pins are
unchanged.

## Review

All Lean/Lake execution runs through GitHub Actions. Ordinary builds use the
Mac ARM64 runner; Comparator uses Linux. [PR #1](https://github.com/demmeljosef9/admissible-euler-lean/pull/1)
remains draft. Licensing, final release review and Palomar registration remain
later steps. No merge, release or registration has occurred.

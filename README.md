# Admissible weak Euler solutions in Lean

A Lean 4 formalization of the main theorem and its proof in

> Josef Demmel and Emil Wiedemann, *Global Existence of Admissible Weak
> Solutions for the Incompressible Euler Equations*,
> [arXiv:2612.15427v1](https://arxiv.org/abs/2612.15427v1).

The development proves Theorem 1, global admissible existence on the torus,
through the complete construction in Lemmas 1–5. It also proves the
construction's almost-everywhere energy equality. As an additional formalized
result, it proves the introduction's nonuniqueness criterion. The development
uses Lean and Mathlib with fixed dependency versions.

**[Paper–Lean correspondence and proof differences](CORRESPONDENCE.md)**
gives the precise scope, the declaration for each result, and the changes in
representation and proof. The reference [PDF](paper/2612.15427v1.pdf) and
[TeX source](paper/main.tex) are included.

## Theorem 1: global admissible existence

Let $d>1$, let $\mathbb T^d=(\mathbb R/\mathbb Z)^d$, and let
$H\subset L^2(\mathbb T^d;\mathbb R^d)$ be the space of distributionally
divergence-free fields. For every $u_0\in H$, there is
$u\in C_w([0,\infty);H)$ with $u(0)=u_0$ satisfying

$$
\int_0^\infty \int_{\mathbb T^d}
u\cdot\partial_t\varphi+(u\otimes u):\nabla\varphi\,dx\,dt
+\int_{\mathbb T^d}u_0\cdot\varphi(0)\,dx=0
$$

for every smooth, compactly supported, divergence-free test on the time
half-line, and

$$
E[u(t)]\le E[u_0]\quad(t\ge0),
\qquad E[v]:=\frac12\int_{\mathbb T^d}|v|^2\,dx.
$$

The construction also yields $E[u(t)]=E[u_0]$ for almost every $t\ge0$
for the same solution.
The datum may have any mean. The theorem does not impose additional spatial
regularity on $u_0$.

The main declarations are
`AdmissibleEuler.exists_admissible_weak_euler_solution` in
[AdmissibleExistence.lean](AdmissibleEuler/AdmissibleExistence.lean) and
`AdmissibleEuler.exists_admissible_weak_euler_solution_energy_eq_ae` in
[AdmissibleEnergyEquality.lean](AdmissibleEuler/AdmissibleEnergyEquality.lean).
[Solution.lean](Solution.lean) exposes the combined conclusion with
solenoidality, the weak formulation, integrability and energy conclusions
written explicitly. [Challenge.lean](Challenge.lean) supplies the independent
Mathlib-only specification.

## Additional result: the introductory nonuniqueness criterion

The project also formalizes the introduction's nonuniqueness remark as an
**additional result, separate from Theorem 1**. For fixed initial data, two
distinct admissible solutions exist if and only if a subsolution with the same
datum and initial-energy ceiling has positive weighted deficit. Distinctness
is witnessed at a nonnegative time. The forward proof uses the solutions'
midpoint; the converse preserves a separating smooth test pairing through
two iterations.

This additional result is exposed as
`AdmissibleEuler.nonuniqueness_specification` in [Solution.lean](Solution.lean)
and [Challenge.lean](Challenge.lean), with transparent solution and subsolution
predicates included in the independent definition comparison.

## Correspondence with the paper

Lean names below are relative to the `AdmissibleEuler` namespace.

| Paper | Lean declaration | Proof file |
|---|---|---|
| Lemma 1: initial subsolution | `exists_subsolution_measurable_moment` | [GalerkinSubsolution](AdmissibleEuler/GalerkinSubsolution.lean) |
| Lemma 2: energy bound at every time | `IsSubsolution.kineticEnergy_le` | [Subsolution](AdmissibleEuler/Subsolution.lean) |
| Lemma 3: smoothing after energy loss | `IsSubsolution.exists_smoothing` | [Smoothing](AdmissibleEuler/Smoothing.lean) |
| Lemma 4: localized oscillations | `exists_local_oscillation` | [LocalOscillation](AdmissibleEuler/LocalOscillation.lean) |
| Lemma 5: quantitative iteration step | `IsSubsolution.exists_perturbation_step` | [ConvexIntegrationStep](AdmissibleEuler/ConvexIntegrationStep.lean) |
| Theorem 1: global admissible existence | `exists_admissible_weak_euler_solution` | [AdmissibleExistence](AdmissibleEuler/AdmissibleExistence.lean) |
| Introduction: a.e. energy equality | `exists_admissible_weak_euler_solution_energy_eq_ae` | [AdmissibleEnergyEquality](AdmissibleEuler/AdmissibleEnergyEquality.lean) |
| Introduction remark: additional nonuniqueness criterion | `nonunique_iff_exists_positive_deficit_subsolution` | [Nonuniqueness](AdmissibleEuler/Nonuniqueness.lean) |

## Scope and differences

The proof follows the paper's Galerkin, variable-scale smoothing, localized
plane-wave and geometric-iteration construction. The principal replacements
are the finite Fourier cutoff, the compactness/disintegration implementation,
and the strong-convergence arguments. The quantitative conclusions of
Lemmas 3–5 retain their source constants. A dimension-dependent loss occurs
in an intermediate estimate used only to make the final equation error tend
to zero. Each point is explained in [CORRESPONDENCE.md](CORRESPONDENCE.md).

Smooth torus tests are defined through periodic Euclidean lifts; smooth
half-line tests are restrictions of smooth real-time extensions. Auxiliary
matrix-measure families use a.e.-measurable continuous-test pairings. The
comparison records the proved bridges and the equivalences to alternative
test/measurability conventions that have not been formalized. Lemma 1 supplies
a moment family with the stronger Borel measurability property.

The informal whole-space extension and the global-smooth-solution inactivity
remark are not formalized.
Almost-everywhere energy equality does not assert equality at every time or
the two-time energy inequality.

## Verification

The public submission snapshot
`b1340832cff179ed0e2c52313873816d6e89a0c8` passed the
[official Palomar full preflight](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49517713329)
under `palomar-standard-v1`. The official report records high-trust Challenge
provenance, no untrusted dependencies, successful isolated proof checking
and no errors.

The same commit passed the complete library/Solution build, separate
Challenge build and all **1,234 explicit transitive axiom checks** in
[project verification run 49517712540](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49517712540).
The audited proofs depend only on `propext`, `Classical.choice` and `Quot.sound`.
The proof development has no `sorry` or custom axiom.

Comparator accepted **ten theorem targets and fifteen transparent definitions**,
including the standalone main existence/a.e.-energy statement and the
separate additional nonuniqueness result. Lean's default kernel, con-ron and NanoDa accepted
the exported proof. The ten intentional Challenge statement holes remain
separate from the proved Solution environment.

Original reports, logs and checked archive digests are preserved in
[the public verification record](docs/verification/2026-12-15-public-preflight/).
[docs/VERIFICATION.md](docs/VERIFICATION.md) distinguishes the official
preflight from the project audit and records the one nonblocking Challenge
length advisory. The repository is ready for submission using the exact
verified SHA in [docs/PALOMAR.md](docs/PALOMAR.md); preflight success is not
a Palomar registry entry.

## Repository guide

| Path | Contents |
|---|---|
| [CORRESPONDENCE.md](CORRESPONDENCE.md) | Mathematical comparison, statement map and proof differences |
| [AdmissibleEuler/](AdmissibleEuler/) | Definitions, supporting analysis and proved results |
| [AdmissibleEuler.lean](AdmissibleEuler.lean) | Import of the complete library |
| [Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean), [comparator.json](comparator.json) | Independent specification and statement comparison |
| [paper/](paper/) | Unmodified reference manuscript and recorded hashes |
| [docs/VERIFICATION.md](docs/VERIFICATION.md), [docs/verification/](docs/verification/) | Checked snapshots and original evidence |
| [STATUS.md](STATUS.md) | Current development checkpoint |
| [docs/PALOMAR.md](docs/PALOMAR.md) | Verified submission commit, fields and release checks |
| [docs/WORKFLOW.md](docs/WORKFLOW.md), [AGENTS.md](AGENTS.md) | Contribution and proof-fidelity requirements |
| [docs/archive/](docs/archive/) | Historical plans and development records |

All Lean/Lake execution for this project runs through GitHub Actions. The
ordinary workflow uses the Mac ARM64 runner; Comparator uses Linux.
[lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and
[lake-manifest.json](lake-manifest.json) pin Lean `v4.35.0-rc2` and Mathlib
commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

## Attribution and review

The paper is by Josef Demmel and Emil Wiedemann. The Lean development was
produced with AI assistance under Josef Demmel's project direction. Independent
AI reviews compared statements and proof dependencies with the manuscript.
On 15 December 2026, Josef Demmel inspected the repository and Lean sources
and confirmed that he was satisfied with them. Details are in
[formalization.yaml](formalization.yaml).

The original formalization and project documentation are licensed under
[Apache-2.0](LICENSE). The reference manuscript retains CC-BY-4.0;
third-party attributions are in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
Submission fields and release instructions are in
[docs/PALOMAR.md](docs/PALOMAR.md).

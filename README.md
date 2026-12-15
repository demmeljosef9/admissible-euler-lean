# Admissible weak Euler solutions in Lean

A Lean 4 formalization of the main theorem and its proof in

> Josef Demmel and Emil Wiedemann, *Global Existence of Admissible Weak
> Solutions for the Incompressible Euler Equations*,
> [arXiv:2612.15427v1](https://arxiv.org/abs/2612.15427v1).

The development proves global admissible existence on the torus, the complete
construction in Lemmas 1–5, and two further claims from the introduction:
almost-everywhere energy equality and the nonuniqueness criterion. It is built
on Lean and Mathlib, with fixed dependency versions.

**[Paper–Lean correspondence and proof differences](CORRESPONDENCE.md)**
gives the precise scope, the declaration for each result, and the changes in
representation and proof. The reference [PDF](paper/2612.15427v1.pdf) and
[TeX source](paper/main.tex) are included.

## The main theorem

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

The same solution satisfies $E[u(t)]=E[u_0]$ for almost every $t\ge0$.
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
Mathlib-only specification. It also includes the explicit nonuniqueness
criterion `AdmissibleEuler.nonuniqueness_specification`, with transparent
solution and subsolution predicates compared against their Solution bodies.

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
| Introduction: nonuniqueness criterion | `nonunique_iff_exists_positive_deficit_subsolution` | [Nonuniqueness](AdmissibleEuler/Nonuniqueness.lean) |

For fixed initial data, the last theorem proves that two distinct admissible
solutions exist if and only if a subsolution with the same datum and initial
energy ceiling has positive weighted deficit. The forward proof uses their
midpoint. The converse preserves a separating smooth test pairing through
two iterations.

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

The release candidate at `affcf7277fb0a9eba532d5f0e2eea88e08b0480b` passed
the complete library/Solution build, separate Challenge build and all
**1,234 explicit transitive axiom checks** in
[Linux run 49504701375](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49504701375).
The audited proofs depend only on `propext`, `Classical.choice` and `Quot.sound`.
The proof development has no `sorry` or custom axiom.

Comparator accepted **ten theorem targets and fifteen transparent definitions**,
including the standalone main existence/a.e.-energy statement and the
nonuniqueness criterion. Lean's default kernel, con-ron and NanoDa accepted
the exported proof. The ten intentional Challenge statement holes remain
separate from the proved Solution environment.

These are private project preparation checks using pinned official Palomar
components. The full official public-source preflight is a separate release
step. Exact commits, original evidence and historical verification scopes are
recorded in [docs/VERIFICATION.md](docs/VERIFICATION.md).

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
| [docs/PALOMAR.md](docs/PALOMAR.md) | Release candidate, submission fields and preparation checks |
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

The private release candidate proposes [Apache-2.0](LICENSE) for the original
formalization and project documentation. The reference manuscript retains
CC-BY-4.0; third-party attributions are in
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). Submission fields and the
remaining public-release steps are in [docs/PALOMAR.md](docs/PALOMAR.md).

# Admissible Euler in Lean

Formalization of Josef Demmel and Emil Wiedemann, **Global existence of
admissible weak solutions for the incompressible Euler equations**,
[arXiv:2612.15427v1](https://arxiv.org/abs/2612.15427v1).

## Current scope

The current checked snapshot has **93 audited declarations**, covering the
matrix/eigenpair arguments, actual torus and Euclidean L² energy, spatial
quotient derivatives and regularity, perpendicular directions, and the all-time
energy estimate derived from the positive measure defect and trace bound, plus
smooth tests, genuine spatial integrability and the closed solenoidal space.
The Mac build, separate Challenge build and transitive axiom audit passed at
`f746560d89fe9e8b33effe05ac411ebe9d5c1401`.

[Verification record and original evidence](docs/VERIFICATION.md).

The next candidate adds weak-path bounds and measurability, actual velocity-space
separability, continuity and time integrability of the quadratic term, and
signed-measure test pairings. The growing 287-target candidate also states the actual
weak Euler/subsolution predicates, supplies their integrability and measure
bridges, and develops weighted deficit identities. All additions beyond the
93-target snapshot remain DRAFT pending the integrated build and audit. No numbered source result is complete.

Eleven further construction candidates (103 public theorem declarations) are preserved
without root imports while that build is repaired. Their exact scope and
remaining hypotheses appear in the correspondence report; they are uncompiled.

- [Current status](STATUS.md)
- [TeX–Lean correspondence and differences](docs/TEX_LEAN_CORRESPONDENCE.md)
- [Mathematical dependency plan](docs/PLAN.md)
- [Proposed faithful Euler definitions](docs/SPECIFICATION_PLAN.md)
- [Agreed development workflow](docs/WORKFLOW.md)
- [Exact manuscript baseline](paper/BASELINE.json)

## Verification

Lean compilation runs through GitHub Actions on the author's Mac ARM64 runner.
The project pins Lean and mathlib. The normal workflow builds the completed
library and Solution, builds Challenge separately, and audits actual proof
dependencies. Build and axiom failures are fatal; artifact uploads are best-effort
because the runner initially could not resolve the artifact endpoint. The job
logs retain the verification output. The deliberate statement holes in Challenge are not proofs.

Challenge and Solution deliberately repeat the selected theorem names in
separate compilation environments; neither imports the other. The main library
does not import Challenge. All custom mathematical content of the current
Challenge is written directly in the statement using standard mathlib objects.

The manual Linux workflow runs the sandboxed Palomar Comparator with independent
kernels. It is an additional check, not a registry submission. Eventual
submission uses <https://submit.palomar-registry.org/> and an exact public commit.

## Attribution and release

The original paper is retained unchanged under `paper/`; its authorship is
distinct from formalization contributions. Initial Lean development is
AI-assisted under Josef Demmel's direction. Review and automation details are
recorded in `formalization.yaml`. No human review of the new Lean code is
claimed. The release licence will be finalized before public release.

The dependency pins and Comparator script are adapted from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/2891de4c48955af824969a263d31b25e7a9a1406),
whose reusable material is licensed under Apache-2.0; see
[third-party notices](THIRD_PARTY_NOTICES.md).

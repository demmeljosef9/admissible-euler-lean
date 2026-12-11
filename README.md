# Admissible Euler in Lean

Formalization of Josef Demmel and Emil Wiedemann, **Global existence of
admissible weak solutions for the incompressible Euler equations**,
[arXiv:2612.15427v1](https://arxiv.org/abs/2612.15427v1).

## Current scope

The first matrix results are checked: cancellation, associated trace identities,
eigenvector selection with the trace bound, and rank-one positivity in Lemma 4.
The Mac Actions build and transitive axiom audit passed for 17 helper theorems
and three exported statements. No numbered lemma or theorem is complete;
the Euler existence theorem remains open.

[Verification record and exact checked commit](docs/VERIFICATION.md).

The next candidate adds the actual torus and Euclidean L² energy, the passage
from weak continuity and an almost-everywhere energy bound to a bound at every
time, the perpendicular direction/antisymmetric matrix in Lemma 4, and spatial
derivative descent from periodic Euclidean lifts.
These additions are DRAFT until the new Actions run and axiom audit pass.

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

The current continuation also drafts the measure-valued energy argument:
`MeasureEnergy.lean` uses genuine finite signed measures, allows singular
moments, proves tensor-density integrability and the trace identity, then
derives the every-time bound from positive defect and trace control.
`TorusRegularity.lean` derives derivative continuity and compact bounds from
smooth Euclidean lifts. These additions remain DRAFT pending Actions.

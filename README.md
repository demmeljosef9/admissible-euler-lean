# Admissible Euler in Lean

Formalization of Josef Demmel and Emil Wiedemann, **Global existence of
admissible weak solutions for the incompressible Euler equations**,
[arXiv:2612.15427v1](https://arxiv.org/abs/2612.15427v1).

## Current scope

**Lemma 2 is complete:** every actual subsolution satisfies the kinetic-energy
bound at every nonnegative time, including zero. Its formal statement and
proof differences have been reviewed against the supplied TeX.

The current checked snapshot has **757 audited declarations**. The full
library/Solution build, separate Challenge build and all explicit transitive
axiom reports passed at
`0eb5fd2fd00c5c6578a19e67f47e140dc3ff0225`,
[Mac run 49129507014](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49129507014).
The audit completed on 13 December 2026 at 15:46:33 UTC / 16:46:33 Berlin.
The saved reports contain only `propext`, `Classical.choice` and `Quot.sound`.

The checked construction now includes genuine Galerkin evolution, one common
velocity/moment subsequence, disintegration retaining spatial singularities,
and a symmetric measurable signed moment family with the exact half-trace
bound. It also includes finite-mode weak equations, smooth finite-Fourier test
approximation, an actual velocity-density kernel and a common-null-set order
bridge. The localized torus waves have checked linear equations, zero integrated
stress trace, remainder estimates and one-cutoff weighted energy gain.

**The full existence theorem is still open.** Lemma 1 needs the positive defect
and the full limiting weak equation. Lemma 3 needs its smoothing construction;
Lemma 4 needs strict positivity, cutoff mass and finite assembly. The actual
iteration in Lemma 5 is not yet constructed. The checked final-limit implication
takes a converging source subsolution sequence as an explicit input. No new
numbered paper lemma is declared complete by the larger audit count.

The original TeX/PDF and all pins are unchanged. The exact mathematical
statement differences, replacement arguments and remaining inputs are recorded
in the correspondence report. The localized Fatou inequality, rational-direction
positivity bridge, finite polarization combinations and full-test Galerkin
residual convergence are now included in the verified 757-target snapshot.
The next batch requests 775 reports: 18 DRAFT additions connect the actual
measure comparison, kernel reconstruction, positive defect and linear limits.
They remain outside the verified count until their complete build and audit pass.

[Verification record and original evidence](docs/VERIFICATION.md).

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

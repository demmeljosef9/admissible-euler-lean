# Admissible Euler in Lean

Formalization of Josef Demmel and Emil Wiedemann, **Global existence of
admissible weak solutions for the incompressible Euler equations**,
[arXiv:2612.15427v1](https://arxiv.org/abs/2612.15427v1).

## Current scope

**Lemma 2 is complete:** every actual subsolution satisfies the kinetic-energy
bound at every nonnegative time, including zero. Its formal statement and
proof differences have been reviewed against the supplied TeX.

The current checked snapshot has **448 audited declarations**. It includes the
actual torus, Euclidean L² and solenoidal spaces, weak Euler/subsolution
predicates, their integral and measure bridges, weighted deficit and convergence
arguments, and localized differential identities. The library/Solution,
separate Challenge and transitive axiom audit passed at
`28f9170dff729651c6ede440aa34d15ee5bb59ff`,
[Mac run 48950277638](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48950277638).

**The full existence theorem is still open.** Its Galerkin, smoothing and
localized oscillation constructions remain necessary. The checked final-limit
implication takes a converging source subsolution sequence as an explicit input.

Fourier approximation, periodic integration by parts, dense-test continuity and
general representative reconstruction are checked, as are the wave expansions,
frequency bounds, activation choice, subsolution blending and oscillatory
averaging. The actual smooth-H density, scalar primitives and final admissible
representative implication for a supplied converging subsolution sequence are
now checked. Spatial gluing, exact one-step arithmetic, bounded-Lipschitz global
ODEs and finite-measure subsequences are checked too. The current integration
requests 744 reports; its 296 additions remain DRAFT. These include actual
Galerkin trajectories and one common velocity/moment subsequence, exact trace
passage and disintegration into a measurable symmetric signed matrix family,
smooth finite-Fourier test approximation with actual L² differentiation, and
localized torus waves with linear equations, zero integrated trace and the
one-cutoff weighted energy gain. The limiting defect positivity and weak
equation, complete smoothing and assembled perturbation remain open. The next
15 DRAFT reports add the actual velocity-density kernel, a common-null-set
kernel order bridge, the finite-mode weak identity with projected initial
datum, and the same-wave stress remainder estimate.
Recovered logs led to focused compiler repairs. Ten further modules have
now compiled individually, most recently GalerkinTrajectories in run 49101841679.
The build reached the actual velocity-limit, moment-tightness, weighted-L² and
test-function modules. Focused repairs are ready, including explicit intended
hypotheses in three DRAFT moment interfaces. Their exact signature changes are
recorded in E52/E57/E59; the actual Galerkin fields supply those inputs.
The successor Mac job remained queued without assigned steps for over twelve
minutes on 13 December. The 15 follow-on candidates were prepared during that
wait and still require compiler feedback. The complete build and audit are
pending, and the last fully checked count remains 448.
Exact scope and differences are recorded below.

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

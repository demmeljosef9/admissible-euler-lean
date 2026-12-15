# Palomar submission

The public submission snapshot is ready at
`b1340832cff179ed0e2c52313873816d6e89a0c8`. It passed
[official full preflight 49517713329](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49517713329)
and [project preparation run 49517712540](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49517712540)
at that same commit. The project run confirms the full builds, 1,234-target
axiom audit, ten-theorem/fifteen-definition comparison and
Lean/con-ron/NanoDa checks. The original reports and logs are preserved in
[the public preflight evidence](verification/2026-12-15-public-preflight/).

Josef Demmel approved the Apache-2.0 licence and public release on
15 December 2026. No Palomar submission or registration has been made.
This document gives the fields for submitting the checked snapshot; the
mathematical comparison is in [CORRESPONDENCE.md](../CORRESPONDENCE.md).

## Submission fields

| Field | Value |
|---|---|
| Repository | `demmeljosef9/admissible-euler-lean` |
| Commit | `b1340832cff179ed0e2c52313873816d6e89a0c8` |
| Project directory | Repository root; leave the optional field blank |
| Comparator configuration | `comparator.json` |
| Formalization metadata | `formalization.yaml` |
| Maintainer relationship | Josef Demmel is a responsible maintainer of this formalization |
| Existing Palomar ID | Leave blank for the first submission |

Use this exact public commit even when `main` contains newer documentation
or archived evidence. A branch name such as `main` does not identify the
submitted snapshot. The submission form is at
[submit.palomar-registry.org](https://submit.palomar-registry.org/).

## Mathematical package

The independent [Challenge](../Challenge.lean) contains two separate
standalone statements:

- `main_existence_specification` expresses Theorem 1 for arbitrary
  divergence-free Euclidean L² data on the unit torus in every dimension
  greater than one, together with the construction's same-solution
  almost-everywhere energy equality.
- `nonuniqueness_specification` formalizes the introduction's nonuniqueness
  remark as an additional result, separate from Theorem 1.

Both statements, their defining predicates and the supporting targets are
listed in [comparator.json](../comparator.json). The independently compiled
[Solution](../Solution.lean) proves them using the complete development.

The source manuscript and all statement/proof differences remain available
in the repository. The completed author review is recorded in
[formalization.yaml](../formalization.yaml).

## Release licence

The release uses the full [Apache-2.0 licence](../LICENSE) for the
original formalization and project documentation. The reference manuscript
retains its published CC-BY-4.0 licence; see
[THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md).

The maintainer approved this licence and public release on 15 December 2026.
The release checks have passed; Palomar submission and registration remain
separate actions.

## Verification

All Lean execution runs through GitHub Actions. The project keeps its
verified Lean `v4.35.0-rc2` and Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55` pins. Ordinary proof compilation,
the separate Challenge build and the transitive axiom audit use
[Lean proof checks](../.github/workflows/lean.yml).

The [project preparation workflow](../.github/workflows/comparator.yml)
validates the current metadata and licence, inspects all submitted Lean source
files, builds the full development and separate Challenge, audits 1,234
declarations, compares ten theorem targets and fifteen definition targets,
and replays the exported proofs with the supported independent checkers.
It uses official verifier components at
`e54accd4d2753bddebc7a485cad6f6ca73ec6df5`. At the selected public commit,
the successful project run used con-ron as the mandatory second checker;
NanoDa also accepted, and no con-leche fallback was needed. Its original
payloads are in [project preparation evidence](verification/2026-12-15-public-preflight/project/).

The [Official Palomar full preflight](../.github/workflows/palomar-preflight.yml)
runs automatically when its workflow file changes on `main`. It also supports
manual dispatch on a selected branch or tag. Each run checks the exact event
commit with the pinned official public-source verifier and its standard
execution profile. The successful official run above includes its
source-provenance and sandbox verification. Its unchanged
[mechanical report](verification/2026-12-15-public-preflight/official/mechanical-report.json)
is retained separately from the project preparation evidence.

[docs/VERIFICATION.md](VERIFICATION.md) records the exact runs and artifacts.
The earlier private candidate at `affcf7277fb0a9eba532d5f0e2eea88e08b0480b`
remains documented in [its historical evidence](verification/2026-12-15-palomar-candidate/).

Palomar's own submission review also runs on the public submitted commit.
A successful preparation or preflight check is not a registry entry.

## Current requirements

The preparation follows the official
[submission guide](https://palomar-registry.org/how-to-submit),
[submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
and [verification implementation](https://github.com/PalomarRegistry/PalomarSubmission).

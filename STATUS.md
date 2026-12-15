# Current checkpoint

Updated: 15 December 2026.

## Mathematical scope

Theorem 1, Lemmas 1–5 and the construction's same-solution a.e. energy
equality are proved and axiom-audited. The introduction's nonuniqueness remark
is also proved in both directions as an additional formalized result,
separate from Theorem 1. The explicit conventions are recorded in
[CORRESPONDENCE.md](CORRESPONDENCE.md).

The informal whole-space extension and global-smooth-solution inactivity
remark are not formalized.

## Verification

The public submission snapshot at
`b1340832cff179ed0e2c52313873816d6e89a0c8` passed
[official full preflight 49517713329](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49517713329).
The same commit passed
[project preparation run 49517712540](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49517712540),
which supplies the detailed build, audit and kernel results below.

| Check | Result |
|---|---|
| Metadata, root licence, submitted source and Comparator configuration | Passed |
| Complete library/Solution and separate Challenge builds | Passed |
| Explicit transitive axiom audit | 1,234 declarations; only `propext`, `Classical.choice`, `Quot.sound` |
| Independent statement and definition comparison | Ten theorem targets and fifteen definitions accepted |
| Exported proof | Accepted by Lean's default kernel, con-ron and NanoDa |

Original reports, logs and checksums are in
[the public preflight evidence](docs/verification/2026-12-15-public-preflight/),
with the official report and project preparation payloads kept separately.
[docs/VERIFICATION.md](docs/VERIFICATION.md) records exact jobs, artifacts,
checker revisions and historical snapshots with their original scopes.

## Palomar submission readiness

The repository is public, and the checked snapshot is ready for submission.
The release package was integrated through
[PR #4](https://github.com/demmeljosef9/admissible-euler-lean/pull/4).
Metadata follows v0.4. The formalization is licensed under Apache-2.0;
the reference manuscript retains CC-BY-4.0. Josef Demmel approved the
Apache-2.0 licence and public release on 15 December 2026.

Submission uses the exact checked commit
`b1340832cff179ed0e2c52313873816d6e89a0c8`, even when `main` contains newer
documentation or archived evidence. No Palomar submission or registration
has been made.
See [docs/PALOMAR.md](docs/PALOMAR.md) for the exact submission fields.

## Review and continuation

On 15 December 2026, Josef Demmel inspected the repository and Lean sources
and confirmed that he was satisfied with them. Independent AI source review
also checked the new standalone nonuniqueness statement and representation
bridges against the existing definitions and manuscript.

The initial formalization and companion files were integrated on `main`
through [PR #1](https://github.com/demmeljosef9/admissible-euler-lean/pull/1)
at the user's request on 14 December 2026. Subsequent changes use development
branches and pull requests. Any future mathematical change requires an
updated correspondence entry and its own Actions verification.

Start with [README.md](README.md) and [CORRESPONDENCE.md](CORRESPONDENCE.md).
Entries in [docs/archive/](docs/archive/) retain their historical statuses and
are not an active task list.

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

The release candidate at `affcf7277fb0a9eba532d5f0e2eea88e08b0480b` passed
[Linux run 49504701375](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49504701375).

| Check | Result |
|---|---|
| Metadata, root licence, submitted source and Comparator configuration | Passed |
| Complete library/Solution and separate Challenge builds | Passed |
| Explicit transitive axiom audit | 1,234 declarations; only `propext`, `Classical.choice`, `Quot.sound` |
| Independent statement and definition comparison | Ten theorem targets and fifteen definitions accepted |
| Exported proof | Accepted by Lean's default kernel, con-ron and NanoDa |

Original reports, logs and checksums are in
[the candidate evidence](docs/verification/2026-12-15-palomar-candidate/).
[docs/VERIFICATION.md](docs/VERIFICATION.md) records exact jobs, artifacts,
checker revisions and historical snapshots with their original scopes.

The candidate adds the standalone nonuniqueness specification, two transparent
predicates and two proved representation bridges. The existing main existence
statement, analytical definitions and proofs, dependency pins and reference
manuscript are unchanged.

## Palomar release candidate

The release package is tracked in
[PR #4](https://github.com/demmeljosef9/admissible-euler-lean/pull/4).
Metadata follows v0.4. The formalization is licensed under Apache-2.0;
the reference manuscript retains CC-BY-4.0. Josef Demmel approved the
Apache-2.0 licence and public release on 15 December 2026.

The checks above use pinned official Palomar components for private project
preparation. The full official public-source preflight is the final release
check. No Palomar submission or registration has been made.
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

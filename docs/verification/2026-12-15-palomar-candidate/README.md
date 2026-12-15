# Verified private Palomar release candidate

The private preparation checks passed for
`demmeljosef9/admissible-euler-lean` at commit
`affcf7277fb0a9eba532d5f0e2eea88e08b0480b` in
[Linux run 49504701375](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49504701375),
attempt 1. The proof report completed on 15 December 2026 at
09:36:14.984480 UTC / 10:36:14.984480 Berlin.

## Original artifacts

| Check | Job | Artifact | ZIP size | Extracted files |
|---|---|---|---|---|
| Metadata, candidate licence and source requirements | [152403759192](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49504701375/job/152403759192) | `16861367994` | 3,203 bytes | [readiness](readiness/) |
| Builds, axiom audit, Comparator and kernels | [152403758764](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49504701375/job/152403758764) | `16864710077` | 54,168 bytes | [comparator](comparator/) |

The downloaded ZIP SHA-256 values are:

- Readiness: `d7759c7323a21dbfa108d01cf7aea057c94c9ec6f0fa8ba10dccb35be25e7ee3`.
- Comparator: `c0557fa9af8f358843fbd961016b7f3e5b2f9a5839415cbf8c9a7ac64219caac`.

The original extracted files in both directories are unchanged.
[provenance.json](provenance.json) records the source commit, run, jobs,
artifact identities, digests and verification scope. Both ZIP digests and
every entry in the original [readiness manifest](readiness/SHA256SUMS) and
[Comparator manifest](comparator/SHA256SUMS) were independently verified.

## Results and coverage

The [readiness report](readiness/report.json) records passed metadata,
licence and source checks. The proposed Apache-2.0 root licence was detected
and matched the metadata. The [proof report](comparator/report.json) records:

- Complete library/Solution and separate Challenge builds passed.
- All **1,234 explicit transitive axiom reports** passed, using only
  `propext`, `Classical.choice` and `Quot.sound`.
- Comparator accepted **ten theorem targets and fifteen definitions**,
  including the standalone main existence/a.e.-energy result and
  separate additional nonuniqueness result with its two explicit predicates.
- Positive and negative controls passed.
- Lean's default kernel, con-ron and NanoDa accepted; the warnings list is empty.
- Con-ron accepted **72,057 declarations** with `--verified`. No con-leche
  fallback was needed for the project export.

The complete [axiom log](comparator/axioms.log) was independently reparsed
against all 1,234 requested declarations. The resulting JSON exactly
matched the original [axiom report](comparator/axioms.json).

## Verifier and limits

The adapter uses unmodified official components from
`PalomarRegistry/PalomarSubmission` at
`e54accd4d2753bddebc7a485cad6f6ca73ec6df5`. The authenticated con-ron
checker came from `v4.37.0-rc2`, as selected by that verifier; the project's
Lean toolchain remains `v4.35.0-rc2`. Exact checker revisions and binary
hashes are preserved in the proof report.

These checks used an authenticated private checkout and the project's build
configuration. Both reports explicitly set `official_full_preflight` and
`official_execution_profile` to `false`. They do not establish public-source
intake, canonical Challenge dependency provenance, candidate-build
confinement or the full official runner profile. They are not a Palomar
submission or registration.

The artifacts retain reports, stage logs, audit data and export hashes and
sizes. The raw Challenge and Solution export payloads were temporary files
and are not included. The ten deliberate Challenge theorem holes belong to
its separate specification environment.

See [the verification record](../../VERIFICATION.md) for historical scopes
and [the release guide](../../PALOMAR.md) for the separate licensing,
publication and official-preflight steps.

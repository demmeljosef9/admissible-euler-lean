# Verification

The proof development is checked separately from its mathematical comparison
with the paper. [CORRESPONDENCE.md](../CORRESPONDENCE.md) records that comparison;
this page records the exact mechanical evidence.

## Current verified release candidate

The private release candidate at
`affcf7277fb0a9eba532d5f0e2eea88e08b0480b` passed
[Linux run 49504701375](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49504701375).
The proof report completed on 15 December 2026 at 09:36:14.984480 UTC
/ 10:36:14.984480 Berlin. Both original extracted artifacts, their manifests
and provenance are preserved in
[2026-12-15-palomar-candidate](verification/2026-12-15-palomar-candidate/).

| Check | Result | Original evidence |
|---|---|---|
| Metadata, candidate licence and source requirements | Passed; the detected Apache-2.0 identifier matches the metadata | [Readiness report](verification/2026-12-15-palomar-candidate/readiness/report.json) |
| Complete library/Solution and separate Challenge builds | Passed | [Solution build](verification/2026-12-15-palomar-candidate/comparator/solution-build.log), [Challenge build](verification/2026-12-15-palomar-candidate/comparator/challenge-build.log) |
| Explicit transitive axiom audit | All **1,234** requested declarations passed | [Audit JSON](verification/2026-12-15-palomar-candidate/comparator/axioms.json), [original audit log](verification/2026-12-15-palomar-candidate/comparator/axioms.log) |
| Statement and definition comparison | All **ten theorem targets and fifteen definitions** accepted | [Comparator log](verification/2026-12-15-palomar-candidate/comparator/comparator.log) |
| Positive and negative controls | Passed | [Proof report](verification/2026-12-15-palomar-candidate/comparator/report.json) |
| Proof kernels | Lean default, con-ron and NanoDa accepted; no warnings | [Kernel outcomes and authenticated revisions](verification/2026-12-15-palomar-candidate/comparator/report.json) |

Con-ron accepted **72,057 declarations** with `--verified`. The con-leche
fallback was not needed for the project export. NanoDa, which the pinned
verifier treats as advisory, also accepted.

The current [Comparator configuration](../comparator.json) includes the
standalone main existence/a.e.-energy statement and the separate additional
nonuniqueness result from the introduction. Its fifteen compared definitions include
`AdmissiblePathSpecification` and `SubsolutionSpecification`. The new
nonuniqueness wrapper and both representation bridges are included in the
1,234-target audit. Every audited declaration uses only `propext`,
`Classical.choice` and `Quot.sound`; no custom axiom or `sorryAx` occurs
in their proof dependencies. The ten intentional Challenge statement holes
belong to its separate specification environment.

## What the current checks establish

The [private preparation workflow](../.github/workflows/comparator.yml) uses
official Palomar components pinned at
`e54accd4d2753bddebc7a485cad6f6ca73ec6df5`. One job checks metadata, detects the
root licence, checks submitted source requirements and validates the
Comparator configuration. The other builds the complete library/Solution
and separate Challenge, checks every axiom report, compares all selected
statements and definitions, and replays the exported proof. It checks
positive and negative controls before the project proofs.

The mandatory independent checker was con-ron from the authenticated
`v4.37.0-rc2` checker release selected by the pinned verifier. The project
itself remains on Lean `v4.35.0-rc2`. The report records both the bundled
tool digests and the independently selected checker revision and binary hash.

These are preparation checks using an authenticated private checkout and
the project's build configuration. They do not establish the full official
public-source intake, canonical Challenge dependency provenance,
candidate-build confinement or standard execution profile. Both reports
explicitly record `official_full_preflight: false` and
`official_execution_profile: false`.

The [official full preflight](../.github/workflows/palomar-preflight.yml) calls
the pinned Palomar workflow for the public release. It runs automatically
when its workflow file changes on `main` and also supports manual dispatch;
each run checks its exact event commit. Josef Demmel approved Apache-2.0 and
public release on 15 December 2026. Release and submission steps are described
in [PALOMAR.md](PALOMAR.md). No Palomar submission or registration is claimed
by this evidence.

The ordinary [Lean proof checks workflow](../.github/workflows/lean.yml)
also checks manuscript hashes, builds the full library and Solution, builds
Challenge separately, runs [Audit.lean](../scripts/Audit.lean), and checks
that every requested axiom report is present exactly once and contains only
the permitted axioms.

Neither compilation nor Comparator establishes correspondence with an
informal manuscript by itself. Independent AI source reviews are recorded
in the correspondence document. On 15 December 2026, Josef Demmel inspected
the repository and Lean sources and confirmed that he was satisfied with them.

## Historical verified snapshots

These records retain the scope and counts of their own checked commits.

| Snapshot | Coverage | Checks and result | Original evidence |
|---|---|---|---|
| `561164a7c89d38e8e748f3d0e33bcd455ca1dc08` | Complete Theorem 1/Lemmas 1–5/a.e.-energy/nonuniqueness proof tree | [Mac run 49171383223](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49171383223): complete library/Solution, separate Challenge and 1,231 transitive axiom reports passed | GitHub job `151262755862`; identical proof files to the following saved artifact |
| `f27a1d58836307eb3a8d8c8f6628e4056b059528` | Completed nonuniqueness equivalence and all preceding results | [Mac run 49169305950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49169305950): complete build and 1,231-target audit passed | [2026-12-13-nonuniqueness](verification/2026-12-13-nonuniqueness/) |
| `f717bdf1cb9f4120224603fbbd564d4500a03600` | Theorem 1, Lemmas 1–5 and same-solution a.e. energy equality | [Mac run 49160854068](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49160854068): complete build and 1,214-target audit passed | [2026-12-13-main-existence](verification/2026-12-13-main-existence/) |
| `0eb54e0216270a03e1b87a3f2562936b2fe587de` | Independent primary-existence specification: nine theorem targets and thirteen definitions | [Linux run 49161681914](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49161681914): Comparator and bundled kernel checks passed | [2026-12-13-comparator](verification/2026-12-13-comparator/) |

The `561164a7` Mac run records success on 13 December 2026 at 22:18:29 UTC
/ 23:18:29 Berlin. Its job log explicitly records
`Axiom audit passed for 1231 declarations`. The earlier primary-existence
Comparator log records acceptance by con-ron, NanoDa and Lean's default
kernel; con-ron accepted 72,000 declarations in verified mode. That
nine-theorem/thirteen-definition check did not include the later standalone
nonuniqueness statement.

The earlier documentation reorganization preserved the proof files,
checking scripts, workflows, dependency pins and manuscript at that
checkpoint. The subsequent release preparation added the standalone
nonuniqueness package, expanded audit and Linux preparation workflow.
The analytical definitions and proofs, existing main existence statement,
dependency pins and manuscript remain unchanged.

## Evidence integrity

For the current release candidate, both downloaded ZIP digests and every
entry in both original `SHA256SUMS` manifests were independently verified.
The source commit matches the reports. The complete axiom log was reparsed
against all 1,234 requested declarations, and the resulting JSON exactly
matched the original `axioms.json`. The extracted artifact files are
preserved unchanged; the accompanying README and provenance record identify
their origin and scope.

| Original artifact | ZIP SHA-256 |
|---|---|
| Current private readiness, artifact `16861367994` | `d7759c7323a21dbfa108d01cf7aea057c94c9ec6f0fa8ba10dccb35be25e7ee3` |
| Current private Comparator, artifact `16864710077` | `c0557fa9af8f358843fbd961016b7f3e5b2f9a5839415cbf8c9a7ac64219caac` |
| Historical full nonuniqueness, artifact `16698942861` | `fe79b9ead274c2c8785802bb65a77d843a02b6a37c06781c8cd5079bba9d8d6c` |
| Historical primary Comparator, artifact `16697101871` | `e110eb10b5fb5766c70efabdfd5fdcc8bf6c7ee97c9a359d3307f836ecad2b2b` |

The historical nonuniqueness artifact was likewise checked against its exact
source commit and all 1,231 names in that audit; the independently parsed
JSON matched its original artifact JSON.

The current artifacts retain stage logs, reports, audit data and export
digests and sizes. Raw export payloads were temporary verifier files and
are not included. Earlier evidence remains under [verification/](verification/),
with its chronology in [archive/VERIFICATION.md](archive/VERIFICATION.md).
Dated failures, drafts and smaller audit counts there do not describe the
current verified candidate.

## Reproducing the checks

All Lean/Lake execution for this project runs through GitHub Actions.

1. Select the development branch in the
   [Lean proof checks workflow](https://github.com/demmeljosef9/admissible-euler-lean/actions/workflows/lean.yml).
   Pushes affecting proof sources, pins or checking scripts also trigger it.
   The job runs on the configured Mac ARM64 runner.
2. Run the separate
   [private preparation workflow](https://github.com/demmeljosef9/admissible-euler-lean/actions/workflows/comparator.yml)
   for metadata, licence, source, full build, audit and independent
   statement/kernel checks. It runs on Linux. Check the report's selected
   declarations and actual kernel outcomes before attributing coverage.
3. Record the exact commit and inspect the completed build, Challenge and
   axiom stages. Download the saved artifacts and verify their provenance
   before recording a new checked snapshot.

Lean is pinned by [lean-toolchain](../lean-toolchain), Mathlib by
[lakefile.toml](../lakefile.toml), and transitive dependencies by
[lake-manifest.json](../lake-manifest.json). These pins are unchanged.

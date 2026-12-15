# Verification

The public submission snapshot is
`b1340832cff179ed0e2c52313873816d6e89a0c8`. It passed both the official
Palomar full preflight and the project's complete build and axiom audit
on 15 December 2026. Use this exact SHA for submission; later documentation
and evidence commits do not change the identity of the checked snapshot.

[CORRESPONDENCE.md](../CORRESPONDENCE.md) records the mathematical comparison
with the paper. The original mechanical evidence is preserved in
[2026-12-15-public-preflight](verification/2026-12-15-public-preflight/).

## Official public-source preflight

[Official run 49517713329](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49517713329)
passed using `PalomarRegistry/PalomarSubmission` at
`e54accd4d2753bddebc7a485cad6f6ca73ec6df5`, in `full` mode with
`palomar-standard-v1`. The original schema-2
[mechanical report](verification/2026-12-15-public-preflight/official/mechanical-report.json)
records `status: pass`, `stage: complete` and no errors. Its checked time is
15 December 2026 at 10:39:53 UTC / 11:39:53 Berlin. The report upload and the
workflow's final verification gate both succeeded.

| Check | Official result |
|---|---|
| Immutable public source | Exact repository and commit above fetched and checked |
| Metadata, licence and source requirements | Passed; Apache-2.0 and the declared metadata agree; 183 Lean source files checked |
| Canonical Challenge provenance | `trust_level: high`; no untrusted sources; direct import `Mathlib` |
| Build confinement and canonical Challenge | Initial/final sandbox probes and the protected Challenge build completed |
| Statement and definition comparison | All ten theorem targets and fifteen definitions accepted |
| Lean default kernel | Accepted in the Comparator log |
| Mandatory independent checker | con-ron accepted 72,057 declarations with `--verified`; no con-leche fallback used |
| Additional independent checker | NanoDa accepted |
| Standard execution profile | Passed on the official Ubuntu 24.04 x86_64 profile |

The report contains one nonblocking advisory: Challenge exceeds the preferred
300-line review surface. The actual source has **348 lines and 16,511 bytes**,
within the hard limits of 1,000 lines and 100 KiB and below the preferred
32 KiB size. This advisory does not change the passing result.

The original report records the profile and tool hashes, observed host,
canonical Challenge hash, protected configuration, checker revisions and
resource measurements. Its `build_log_tail` and `comparator_log_tail` are
bounded excerpts. The complete downloaded
[verification job log](verification/2026-12-15-public-preflight/official/verify-job.log),
[profile job log](verification/2026-12-15-public-preflight/official/profile-job.log)
and GitHub run/job/artifact metadata are preserved alongside it.

This reusable workflow performs the official mechanical preflight. It has
not submitted or registered the project with Palomar. The report's
`submission_id: preflight001` identifies this preflight's evidence.

## Complete project build and axiom audit

The same public commit passed
[project run 49517712540](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49517712540).
This supplies the explicit audit of the full development in addition to the
official submission checks. Its proof report completed at 10:35:41.003743 UTC
/ 11:35:41.003743 Berlin on 15 December 2026.

| Check | Result | Original evidence |
|---|---|---|
| Metadata, licence and source | Passed | [Readiness report](verification/2026-12-15-public-preflight/project/readiness/report.json) |
| Complete library/Solution and separate Challenge builds | Passed | [Solution build](verification/2026-12-15-public-preflight/project/comparator/solution-build.log), [Challenge build](verification/2026-12-15-public-preflight/project/comparator/challenge-build.log) |
| Explicit transitive axiom audit | All 1,234 requested declarations passed | [Audit JSON](verification/2026-12-15-public-preflight/project/comparator/axioms.json), [original audit log](verification/2026-12-15-public-preflight/project/comparator/axioms.log) |
| Statement and definition comparison | Ten theorem targets and fifteen definitions accepted | [Comparator log](verification/2026-12-15-public-preflight/project/comparator/comparator.log) |
| Positive and negative controls | Passed | [Proof report](verification/2026-12-15-public-preflight/project/comparator/report.json) |
| Proof kernels | Lean default, con-ron and NanoDa accepted; no warnings in this project report | [Proof report](verification/2026-12-15-public-preflight/project/comparator/report.json) |

Every audited declaration uses only `propext`, `Classical.choice` and
`Quot.sound`. No custom axiom or `sorryAx` occurs in their proof dependencies.
The ten intentional Challenge holes belong to its separate specification
environment. The compared targets include the standalone main existence/
a.e.-energy statement and the separate additional nonuniqueness result from
the introduction. The fifteen definitions include `AdmissiblePathSpecification`
and `SubsolutionSpecification`; the wrapper and both representation bridges
are included in the 1,234-target audit.

These project reports retain their original `private-readiness` and
`private-comparator` kind names. They use an authenticated project checkout
and correctly record `official_full_preflight: false` and
`official_execution_profile: false`, even though this source commit is public.
The separate official report above establishes those additional checks.

Both runs retain Lean `v4.35.0-rc2` and Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. The mandatory con-ron binary comes
from the authenticated `v4.37.0-rc2` checker release selected by the pinned
verifier; this does not change the proof compiler. No con-leche fallback was
needed in either verification run.

## Evidence integrity

The three original ZIP archives are retained with their unchanged extracted
reports. Their sizes and SHA-256 digests match GitHub's artifact metadata.
Every entry in the project artifacts' original `SHA256SUMS` manifests was
verified. The official JSON exactly matches its archive member, and its
protected configuration hash was recomputed from the literal UTF-8 bytes.

| Artifact | ID | Original ZIP SHA-256 |
|---|---|---|
| Official mechanical report | `16869335957` | `70fee40c75e1577bddb2b958172a2af107744bfcf69723e1b18c2255734e8f42` |
| Project readiness | `16868310388` | `c8503acfe5c8a023a401ce441db004646a71475b726d7b5116a2b126a2886905` |
| Project Comparator and audit | `16869381384` | `a6456475268da046eb3f676f3f606393ccefca0788312c9ee1325e6b2c501f36` |

The project axiom log was independently reparsed against all 1,234 requested
declarations; the resulting JSON exactly matches the original `axioms.json`.
The source, configuration and pipeline identities were checked against the
GitHub runs and repository files. Derived provenance and validation summaries
are clearly separated from the original reports and logs.

The official report does not contain the project's 1,234-target audit or raw
proof-export hashes. Those audit data and export digests/sizes belong to the
project report. Raw proof-export payloads were temporary verifier files and
are not included in this repository record.

## Historical verified snapshots

Earlier records keep their own checked commits, counts and scopes.

| Snapshot | Coverage and result | Original evidence |
|---|---|---|
| `affcf7277fb0a9eba532d5f0e2eea88e08b0480b` | Private preparation: full build, 1,234-target audit, ten theorem/fifteen definition comparison, Lean/con-ron/NanoDa; [run 49504701375](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49504701375) | [2026-12-15-palomar-candidate](verification/2026-12-15-palomar-candidate/) |
| `561164a7c89d38e8e748f3d0e33bcd455ca1dc08` | Complete Theorem 1/Lemmas 1–5/a.e.-energy/nonuniqueness proof tree; full build and 1,231-target audit; [Mac run 49171383223](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49171383223) | Job `151262755862`; identical proof files to the following saved artifact |
| `f27a1d58836307eb3a8d8c8f6628e4056b059528` | Completed nonuniqueness equivalence and preceding results; full build and 1,231-target audit; [Mac run 49169305950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49169305950) | [2026-12-13-nonuniqueness](verification/2026-12-13-nonuniqueness/) |
| `f717bdf1cb9f4120224603fbbd564d4500a03600` | Theorem 1, Lemmas 1–5 and same-solution a.e. energy equality; full build and 1,214-target audit; [Mac run 49160854068](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49160854068) | [2026-12-13-main-existence](verification/2026-12-13-main-existence/) |
| `0eb54e0216270a03e1b87a3f2562936b2fe587de` | Independent primary-existence specification: nine theorem targets and thirteen definitions; Comparator and bundled kernels; [Linux run 49161681914](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49161681914) | [2026-12-13-comparator](verification/2026-12-13-comparator/) |

The earlier nine-theorem/thirteen-definition comparison did not include the
later standalone nonuniqueness statement. The subsequent release preparation
added that specification and its representation bridges, expanded the audit,
and introduced the Linux preparation and public preflight workflows. Existing
main-existence and analytical proofs, dependency pins and manuscript were
preserved. Historical plans under [archive/](archive/) are not the current
release status.

## Review and reproduction

Compilation, axioms and Comparator check the formal statements. Their
comparison with the informal paper is a separate mathematical review recorded
in [CORRESPONDENCE.md](../CORRESPONDENCE.md). On 15 December 2026, Josef Demmel
inspected the repository and Lean sources and confirmed that he was satisfied
with them. The completed author review and independent AI source comparisons
are recorded in [formalization.yaml](../formalization.yaml).

All Lean/Lake execution runs through GitHub Actions:

1. [Lean proof checks](https://github.com/demmeljosef9/admissible-euler-lean/actions/workflows/lean.yml)
   builds the library/Solution and separate Challenge and runs the explicit
   axiom audit on the configured Mac ARM64 runner.
2. [Project preparation](https://github.com/demmeljosef9/admissible-euler-lean/actions/workflows/comparator.yml)
   runs the metadata, licence, source, full build, audit, statement and kernel
   checks on Linux.
3. [Official full preflight](https://github.com/demmeljosef9/admissible-euler-lean/actions/workflows/palomar-preflight.yml)
   runs the pinned public-source verifier under its standard profile. It
   supports manual dispatch and runs automatically when its own workflow file
   changes on `main`. Every run checks its exact event commit.
4. Inspect the terminal reports and gates, retain original artifacts and
   verify their source identities and checksums before recording a new snapshot.

The exact SHA to submit and form fields are in [PALOMAR.md](PALOMAR.md).

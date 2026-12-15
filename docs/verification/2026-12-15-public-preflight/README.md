# Public Palomar preflight — 15 December 2026

This record preserves the successful checks of the public submission snapshot
`b1340832cff179ed0e2c52313873816d6e89a0c8` in
[`demmeljosef9/admissible-euler-lean`](https://github.com/demmeljosef9/admissible-euler-lean/tree/b1340832cff179ed0e2c52313873816d6e89a0c8).
Both runs use official verifier components pinned at
`e54accd4d2753bddebc7a485cad6f6ca73ec6df5`.

## Official full preflight

[Run 49517713329](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49517713329)
passed in `full` mode under `palomar-standard-v1`. The profile job is
`152448673885`; the verification job is `152448755122`. The original
[mechanical report](official/mechanical-report.json) records schema 2,
`status: pass`, `stage: complete` and no errors at 10:39:53 UTC
/ 11:39:53 Berlin on 15 December 2026.

It records Challenge trust level `high` with no untrusted sources, ten
compared theorem targets and fifteen definitions, Lean default kernel
acceptance, con-ron acceptance of 72,057 declarations with `--verified`,
and NanoDa acceptance. No con-leche fallback was needed. The report upload
and final workflow gate both succeeded.

The sole advisory concerns the preferred 300-line Challenge review surface.
The checked source has 348 lines and 16,511 bytes; it passes the hard size
limits. The original warning is retained without alteration.

- [Original artifact ZIP](official/mechanical-report-preflight001.zip), artifact `16869335957`.
- [Original extracted report](official/mechanical-report.json).
- [Complete verification job log](official/verify-job.log) and [profile log](official/profile-job.log).
- GitHub [run](official/github-run.json), [jobs](official/github-jobs.json) and [artifact](official/github-artifacts.json) metadata.
- Separate derived [integrity validation](official/derived/evidence-validation.json) and [checksum manifest](official/derived/SHA256SUMS).

The official artifact contains only `mechanical-report.json`. The complete
job logs and GitHub metadata were retrieved separately. The report's build
and Comparator log tails are bounded excerpts. Its `submission_id` identifies
this preflight request; no Palomar registry submission or registration was
performed.

## Complete project build and audit

[Run 49517712540](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49517712540)
passed on the same public source commit. Readiness job `152448671438` and
proof job `152448670821` completed successfully. The proof report finished
at 10:35:41.003743 UTC / 11:35:41.003743 Berlin.

- [Readiness report](project/readiness/report.json), [original ZIP](project/readiness.zip), artifact `16868310388`.
- [Proof/Comparator report](project/comparator/report.json), [original ZIP](project/comparator.zip), artifact `16869381384`.
- [Axiom JSON](project/comparator/axioms.json) and [original log](project/comparator/axioms.log): all 1,234 requested declarations passed.
- Original [readiness](project/readiness/SHA256SUMS) and [proof](project/comparator/SHA256SUMS) checksum manifests.
- Derived [project provenance](project/provenance.json) and separately retrieved [terminal GitHub metadata](project/project-run.json).

The full library/Solution and separate Challenge builds passed. Ten theorem
targets and fifteen definitions were compared. Lean default, con-ron and
NanoDa accepted; positive and negative controls passed. These project reports
have no warnings. Their original `private-readiness` / `private-comparator`
kind names and false official-preflight/profile flags are preserved. They
record an authenticated project preparation path, while the separate official
report above establishes the public-source and standard-profile checks.

## Integrity and scope

| Original archive | Bytes | SHA-256 |
|---|---:|---|
| Official mechanical report | 9,627 | `70fee40c75e1577bddb2b958172a2af107744bfcf69723e1b18c2255734e8f42` |
| Project readiness | 3,204 | `c8503acfe5c8a023a401ce441db004646a71475b726d7b5116a2b126a2886905` |
| Project Comparator and audit | 53,984 | `a6456475268da046eb3f676f3f606393ccefca0788312c9ee1325e6b2c501f36` |

All archive digests and sizes were checked against GitHub artifact metadata.
The official JSON is byte-identical to its archive member, and every entry
in the project artifacts' original manifests was checked. The literal UTF-8
protected configuration reproduces the official report's recorded digest.
The project axiom log was reparsed against the exact 1,234 requested targets;
its resulting object equals the original audit JSON.

The source SHA, pinned pipeline and terminal workflow gates were checked
independently. The submitted Challenge, Solution and Comparator hashes match
the checked source. Original artifacts and logs are copied unchanged; the
summaries, provenance and additional integrity checks are identified as derived.
[provenance.json](provenance.json) binds these files to the source and runs.

Raw proof exports are not retained. The project report records their digests
and sizes; the official report does not supply raw export hashes or the
separate 1,234-target project audit. Later commits add this evidence and update
documentation without replacing the exact checked submission SHA.

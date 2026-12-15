# Verification

The proof development is checked separately from its mathematical comparison
with the paper. [CORRESPONDENCE.md](../CORRESPONDENCE.md) records that comparison;
this page records the exact mechanical evidence.

## Verified snapshots

| Snapshot | Coverage | Checks and result | Original evidence |
|---|---|---|---|
| `561164a7c89d38e8e748f3d0e33bcd455ca1dc08` | Complete Theorem 1/Lemmas 1–5/a.e.-energy/nonuniqueness proof tree | [Mac run 49171383223](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49171383223): complete library/Solution, separate Challenge and 1,231 transitive axiom reports passed | GitHub job `151262755862`; identical proof files to the following saved artifact |
| `f27a1d58836307eb3a8d8c8f6628e4056b059528` | Completed nonuniqueness equivalence and all preceding results | [Mac run 49169305950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49169305950): complete build and 1,231-target audit passed | [2026-12-13-nonuniqueness](verification/2026-12-13-nonuniqueness/) |
| `f717bdf1cb9f4120224603fbbd564d4500a03600` | Theorem 1, Lemmas 1–5 and same-solution a.e. energy equality | [Mac run 49160854068](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49160854068): complete build and 1,214-target audit passed | [2026-12-13-main-existence](verification/2026-12-13-main-existence/) |
| `0eb54e0216270a03e1b87a3f2562936b2fe587de` | Independent specification of the preceding primary-existence results | [Linux run 49161681914](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49161681914): Comparator and bundled kernel checks passed | [2026-12-13-comparator](verification/2026-12-13-comparator/) |

The last complete Mac run records success on 13 December 2026 at 22:18:29 UTC
/ 23:18:29 Berlin. Its job log explicitly records
`Axiom audit passed for 1231 declarations`. Every report permits only
`propext`, `Classical.choice` and `Quot.sound`.

The documentation reorganization preserves every Lean file, proof-check
script, workflow, dependency pin and manuscript byte from the verified proof
tree. It therefore does not introduce a new proof-compilation claim.

## What the checks establish

The ordinary [Lean proof checks workflow](../.github/workflows/lean.yml)
checks manuscript hashes, builds the full library and Solution, builds
Challenge separately, runs [Audit.lean](../scripts/Audit.lean), and checks
that every requested axiom report is present exactly once and contains only
the permitted axioms. The audit includes the final nonuniqueness equivalence.

The independent [Comparator workflow](../.github/workflows/comparator.yml)
uses [comparator.json](../comparator.json) to compare nine theorem targets
and thirteen explicit canonical definitions in separate Challenge/Solution
environments. Its original log records acceptance by con-ron, Nanoda and
Lean's default kernel, ending with `Your solution is okay!`. Con-ron reports
72,000 accepted declarations in verified mode. No unrun paranoid-mode option
is claimed.

That independent result applies to its exact primary-existence snapshot.
**The later nonuniqueness theorem is not a configured Comparator target.**
Its verification is the complete Mac build and transitive axiom audit
listed above. The nine intentional Challenge statement holes are
specification placeholders, not gaps in the Solution dependency tree.

Neither compilation nor the Comparator establishes correspondence with an
informal manuscript by itself. Independent AI source reviews are recorded
in the correspondence document. On 15 December 2026, Josef Demmel inspected
the repository and Lean sources and confirmed that he was satisfied with them.

## Evidence integrity

The saved nonuniqueness artifact was checked against its exact source commit
and all 1,231 names in the audit. Every report was parsed independently and
the resulting JSON matched the original artifact JSON.

| Original artifact | ZIP SHA-256 |
|---|---|
| Full nonuniqueness, artifact `16698942861` | `fe79b9ead274c2c8785802bb65a77d843a02b6a37c06781c8cd5079bba9d8d6c` |
| Primary Comparator, artifact `16697101871` | `e110eb10b5fb5766c70efabdfd5fdcc8bf6c7ee97c9a359d3307f836ecad2b2b` |

The directories above retain the original logs and provenance. Earlier
evidence remains under [verification/](verification/). Its chronology is
preserved in [archive/VERIFICATION.md](archive/VERIFICATION.md); dated failures,
drafts and smaller audit counts there do not describe the current scope.

## Reproducing the checks

All Lean/Lake execution for this project runs through GitHub Actions.

1. Select the development branch in the
   [Lean proof checks workflow](https://github.com/demmeljosef9/admissible-euler-lean/actions/workflows/lean.yml).
   Pushes affecting proof sources, pins or checking scripts also trigger it.
   The job runs on the configured Mac ARM64 runner.
2. Run the separate
   [Comparator workflow](https://github.com/demmeljosef9/admissible-euler-lean/actions/workflows/comparator.yml)
   when independent statement/kernel verification is required. It runs on
   Linux. Check its configured target list before attributing coverage.
3. Record the exact commit and inspect the completed build, Challenge and
   axiom stages. Download the saved artifact before describing a new
   mathematical result as checked.

Lean is pinned by [lean-toolchain](../lean-toolchain), Mathlib by
[lakefile.toml](../lakefile.toml), and transitive dependencies by
[lake-manifest.json](../lake-manifest.json). These pins are unchanged.

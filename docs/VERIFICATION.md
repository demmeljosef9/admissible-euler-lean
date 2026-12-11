# First checked matrix milestone

## Exact checked snapshot

- Code commit: [`c69a176514caa1ef1a8b9d3e77249b2029e0c374`](https://github.com/demmeljosef9/admissible-euler-lean/tree/c69a176514caa1ef1a8b9d3e77249b2029e0c374).
- Workflow: [Lean proof checks, run 48804166950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48804166950), job `150049967239`.
- Date: 11 December 2026. Axiom check completed at 14:41 UTC / 15:41 Berlin.
- Runner: macOS ARM64. No Lean or Lake execution was performed in the ChatGPT scratch environment.
- Lean: `4.35.0-rc2`, source commit `11acb17ec6b07a8f9e9173e6845197929540936b`.
- mathlib: `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

The later documentation-only commit records this result. The checked code
snapshot is the explicit commit above, not an unspecified moving branch tip.

## Gates and original evidence

| Check | Result | Preserved evidence |
|---|---|---|
| Supplied TeX/PDF bytes and hashes; source structure | Passed | Workflow log and `paper/BASELINE.json` at the checked commit |
| `lake build AdmissibleEuler Solution` | Passed | [build.txt](verification/2026-12-11/build.txt) |
| `lake build Challenge` | Passed, with three deliberate statement-hole warnings | [challenge.txt](verification/2026-12-11/challenge.txt) |
| `lake env lean scripts/Audit.lean` and Python audit | Passed for all 20 requested declarations | [axioms.txt](verification/2026-12-11/axioms.txt), [axioms.json](verification/2026-12-11/axioms.json) |
| Checked source commit | Confirmed | [commit.txt](verification/2026-12-11/commit.txt) |
| Artifact upload | Passed | [Artifact 16534061932](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48804166950/artifacts/16534061932) |

These five small evidence files were downloaded from the original Actions
artifact and preserved unchanged. The downloaded ZIP matched the recorded
SHA-256 `5f6b2594e44eae32cafeae103ca93a92ba4f42e7bf02ea57fd945c0aa2790b98`.

The 20 declarations consist of 17 matrix helpers and three transparent exported
theorems. Every report lists only `propext`, `Classical.choice`, and `Quot.sound`.
No report includes `sorryAx`, `Lean.ofReduceBool`, or a custom axiom. The audit
requires a report for every named target and fails on missing or duplicate
reports. Challenge is a separate specification environment; Solution does not
import its three intentional statement holes.

## Meaning of the checked mathematics

The development proves the stress cancellation identity, trace identities,
and the quadratic lower bound for the rank-one update. It constructs a unit
eigenpair from a positive definite real matrix on a nonempty finite index type,
with positive eigenvalue at least trace divided by dimension, and supplies
positivity of the actual Reynolds stress for every allowed amplitude.

The proof chooses a maximal eigenvalue internally. Its public existential
statement exports the needed eigenpair and numerical bound; it does not export
a separate maximality certificate. The exact hypotheses and comparison with
the paper are in [TEX_LEAN_CORRESPONDENCE.md](TEX_LEAN_CORRESPONDENCE.md).

No complete numbered lemma or theorem of the manuscript is checked yet.
There is no localized PDE perturbation, rough-subsolution construction,
smoothing theorem, or Euler existence proof. The proposed analytic definitions
are still a proposal. The Linux Palomar Comparator and independent kernels have
not run; author review and final source equivalence remain open.

## Initial runner issue

[Run 48800269775](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48800269775)
failed before compilation when the Lean release redirector timed out; its
artifact endpoint also encountered a DNS error. The superseded second run was
cancelled. The workflow now supports a pinned, SHA-256-verified official GitHub
release fallback without changing `lean-toolchain` or shell profiles.

The successful run reused an already installed exact toolchain, validating
its local version, source commit and architecture. Therefore this run checks
the reuse branch of the bootstrap; it does not exercise a fresh ZIP download.
Mathlib preparation, both builds, the proof audit and artifact upload all
subsequently succeeded. Build and audit failures remain fatal; artifact upload
is best-effort so an upload outage cannot obscure the compiler outcome.

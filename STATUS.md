# Formalization status

Updated: 11 December 2026.

## Current milestone

The supplied TeX and PDF are preserved byte for byte. The matrix module contains
17 draft helper theorems: cancellation and frozen-background identities, trace
identities, the half-quadratic bound, positive definiteness of the rank-one
update, and eigenvector selection with a positive eigenvalue and trace bound.
The existential result constructs one direction that works for every allowed
amplitude; it does not assume the direction exists.

Three separate Challenge/Solution targets expose cancellation, conditional
positivity, and the constructed perturbation. All remain **DRAFT** until compiler
and transitive-axiom checks pass. No numbered lemma or theorem is complete.
The full Euler statement and its analytical definitions are not yet encoded.
Their proposed faithful interface is in [SPECIFICATION_PLAN.md](docs/SPECIFICATION_PLAN.md).

## Runner evidence and repair

[Initial run 48800269775](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48800269775)
checked manuscript integrity successfully, then failed before compilation:
`releases.lean-lang.org:443` timed out while downloading Lean. The artifact
endpoint also failed with `ENOTFOUND`. This is environment feedback, not a
Lean proof check.

The workflow now stages the unchanged pinned Lean release from its official
GitHub asset, verifies its published SHA-256 digest, and registers it through
elan without editing shell profiles. Build and axiom checks remain fatal;
artifact upload is best-effort, with verification output also in the job logs.
The superseding run must be inspected before any result is marked CHECKED.

## Next actions

1. Obtain actual compiler feedback on the current snapshot and fix any errors.
2. Record the successful build, exact commit and actual axiom dependencies.
3. Implement and review the mathematical definitions of weak Euler solutions.
4. Continue Lemma 4 with finite localization, perpendicular directions,
   exact differential identities and quantitative averaging.
5. Develop the analytical dependencies for rough subsolutions and smoothing.

The full Linux Comparator/independent-kernel check is configured separately
and has not run. The project is not ready for Palomar registration.
The release licence remains to be finalized before public release.

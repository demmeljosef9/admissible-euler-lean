# Formalization status

Updated: 11 December 2026.

## Checked milestone

**The first matrix development is checked.** Mac ARM64
[Actions run 48804166950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48804166950)
passed for code commit `c69a176514caa1ef1a8b9d3e77249b2029e0c374`.
The proof library and Solution compiled, Challenge compiled separately, and
all 20 requested axiom reports passed. See [VERIFICATION.md](docs/VERIFICATION.md)
for the original build and axiom evidence.

The 17 helper theorems cover the cancellation and frozen-background identities,
trace identities, the half-quadratic bound, positive definiteness of the
rank-one update, and eigenvector selection with a positive eigenvalue and
trace bound. One constructed direction works for every allowed amplitude.
Three exported statements expose the corresponding matrix results.

The audit found only `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorryAx` or custom axiom in any audited proof. The three deliberate
statement holes in the separate Challenge are not proofs and are not imported
by Solution. The source TeX and PDF passed their exact integrity checks.

**No numbered lemma or theorem of the paper is complete.** The full Euler
statement and its analytical definitions are not yet encoded. Their proposed
faithful interface is in [SPECIFICATION_PLAN.md](docs/SPECIFICATION_PLAN.md).
The complete mathematical differences are tracked in
[TEX_LEAN_CORRESPONDENCE.md](docs/TEX_LEAN_CORRESPONDENCE.md).

## Current continuation candidate

The continuation modules are DRAFT, pending a successful Mac build and audit:

- `MeasureEnergy.lean`: actual finite matrix-valued signed measures, integrable
  velocity-tensor densities, their trace integral, and the all-time energy
  bound from the positive measure defect and trace bound.
- `TorusRegularity.lean`: continuity of descended spatial derivatives and
  uniform operator-norm bounds on compact time intervals, derived from smooth
  lifts through the actual quotient map.
- `TorusDerivative.lean`: quotient projection, representative-independent
  spatial derivative, and its actual derivative under smoothness.
- `TorusEnergy.lean`: product torus volume, actual Euclidean-valued L² classes,
  squared-norm integrability and the kinetic-energy integral identities.
- `AllTimeBound.lean`: derive weak lower semicontinuity and extend the energy
  bound from almost every nonnegative time to every time, including zero.
- `EnergyBound.lean`: specialize that argument to the actual torus L² space
  and its kinetic-energy integral.
- `PerpendicularDirection.lean`: construct a perpendicular unit direction for
  d>1 and prove the normalized antisymmetric matrix identities from Lemma 4.

The expanded audit lists 65 declarations: 56 helpers, eight exported theorems,
and the probability-measure instance. Only the earlier 20 are presently CHECKED.
The eight Challenge holes remain separate from the proof library.

## Recovery checkpoint

The latest proof/workflow snapshot is
[`4ab8b84c0ef15372d3a27cc24d5d1fb25fb5148a`](https://github.com/demmeljosef9/admissible-euler-lean/tree/4ab8b84c0ef15372d3a27cc24d5d1fb25fb5148a).
All source and correspondence changes are preserved in draft PR #1.
[Replacement run 48822224018](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48822224018)
is queued for the self-hosted Mac ARM64 runner at this checkpoint. The
previous stalled run is now marked cancelled.

Run 48816874041 compiled TorusEnergy, PerpendicularDirection, TorusDerivative
and MatrixPerturbation, then reported one composition-elaboration error in
AllTimeBound. That error was corrected in commit `5cdbed8e`. The integrated
65-declaration snapshot has not passed the complete build and audit yet.
The previous job 150106714331 / run 48819863181 stopped reporting progress in
dependency preparation and was subsequently marked cancelled without a
completed proof build or audit. Runner availability is the current blocker;
the Mac/runner process needs checking if the replacement job remains queued.
See [VERIFICATION.md](docs/VERIFICATION.md) for precise distinctions between
compiled helpers, the previous completed audit and this pending snapshot.

## Next mathematical work

1. Compile and audit this candidate, fixing any type or proof errors. The
   connection recovery preserved every file and published commit `b1b0f6d`.
   Its run 48816874041 passed dependency preparation and reached Lean; the
   proof build failed, so new results remain DRAFT. The revised workflow uses
   job-scoped HTTP/1.1, three retries and a 60-second Git idle-transfer
   timeout. Mathlib reuses its existing
   downloaded cache on the runner; the additional 2 GB Actions cache upload
   was removed after it delayed compiler feedback. The next workflow retains
   only `.lake/` on the dedicated runner while resetting tracked sources and
   cleaning other generated files; Lake still uses the fixed dependency pins.
2. Define smooth tests and their descended derivatives, the solenoidal space,
   and the actual weak Euler equation, with the required equivalence proofs.
3. Check the drafted measure-defect estimate and connect it to the actual
   solenoidal subsolution space once Definition 2 is implemented.
4. Continue Lemma 4 with localization, differential identities and averaging.
5. Develop the rough-subsolution and smoothing dependencies.

The Linux Comparator and independent kernels have not run. Author review and
Palomar registration remain open. The release licence is to be finalized before
public release. Development remains in draft PR #1.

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

The new modules are DRAFT, pending the next Mac build:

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

The expanded audit lists 50 declarations: 42 helpers, seven exported theorems,
and the probability-measure instance. Only the earlier 20 are presently CHECKED.
The seven Challenge holes remain separate from the proof library.

## Next mathematical work

1. Compile and audit this candidate, fixing any type or proof errors. The
   first continuation attempt failed during a mathlib Git fetch (HTTP/2 early
   EOF), before Lean compilation. Its retry also failed connecting to GitHub. The
   revised workflow uses job-scoped HTTP/1.1, bounded in-job retries and a cache
   keyed to the exact dependency configuration.
2. Define smooth tests and their descended derivatives, the solenoidal space,
   and the actual weak Euler equation, with the required equivalence proofs.
3. Derive the almost-everywhere energy estimate from the measure-valued defect;
   the time-extension argument alone does not complete Lemma 2.
4. Continue Lemma 4 with localization, differential identities and averaging.
5. Develop the rough-subsolution and smoothing dependencies.

The Linux Comparator and independent kernels have not run. Author review and
Palomar registration remain open. The release licence is to be finalized before
public release. Development remains in draft PR #1.

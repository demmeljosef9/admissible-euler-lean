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

## Next mathematical work

1. Encode the torus, Euclidean-valued L² space and energy, then the actual test
   functions, solenoidal space, weak continuity and weak Euler equation.
2. Prove the representation and integrability bridges listed in the specification.
3. Continue Lemma 4 with finite localization, perpendicular directions,
   exact differential identities and quantitative averaging.
4. Develop the analytical dependencies for rough subsolutions and smoothing.

The Linux Comparator and independent kernels have not run. Author review and
Palomar registration remain open. The release licence is to be finalized before
public release. Development remains in draft PR #1.

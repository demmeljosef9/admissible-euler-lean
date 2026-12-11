# Formalization status

Updated: 11 December 2026, 23:13 Berlin / 22:13 UTC.

## Checked development

**The recovered continuation is checked:** code commit
[`aecf9b172c1ec5abd7a02b9c51bda975f17c4da2`](https://github.com/demmeljosef9/admissible-euler-lean/tree/aecf9b172c1ec5abd7a02b9c51bda975f17c4da2),
[Mac ARM64 run 48886599137](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48886599137).
The proof library and Solution compiled, Challenge compiled separately, and
all 65 requested transitive axiom reports passed. The audit contains only
`propext`, `Classical.choice` and `Quot.sound`.

Checked modules cover the matrix/eigenpair package, perpendicular direction,
actual torus and Euclidean L² energy, representative-independent spatial
derivatives, quotient descent of continuity and compact bounds, and the
all-time energy bound derived from weak continuity and a positive finite
matrix-measure defect with the paper's trace bound. Singular moments are allowed.
The 65 targets are 56 helper theorems, eight exports and one measure instance.
Challenge has eight intentional statement holes and is separate from all proofs.

Original logs and axiom reports are preserved in
[VERIFICATION.md](docs/VERIFICATION.md), together with the earlier matrix milestone.
The exact source TeX and PDF remain unchanged.

**No numbered lemma or theorem is complete.** The full weak Euler and subsolution
predicates, the rough-subsolution construction, smoothing and localized
oscillation analysis remain open. The source comparison and exact outstanding
bridges are in [TEX_LEAN_CORRESPONDENCE.md](docs/TEX_LEAN_CORRESPONDENCE.md).

## Next integrated candidate

The next batch adds three modules, all DRAFT pending their complete Mac build:

- `SmoothTests.lean`: actual smooth-lift tests, true time derivatives,
  derivative continuity and compact bounds, upper-cutoff inheritance, spatial
  divergence, and a divergence-free bump test equal to any prescribed constant
  vector at time zero. No vanishing condition near zero is imposed.
- `SpatialIntegrals.lean`: continuous fields embedded in actual L², integrability
  and Hilbert identification of the linear spatial term, derived integrability
  of the quadratic operator term, and independence of a.e. representatives.
- `Solenoidal.lean`: distributional-divergence functionals, their integral
  formula, the closed kernel intersection defining H, completeness of its
  inherited inner product, and continuous inclusion of the actual weak spaces.
  There is no zero-mean or extra velocity-regularity assumption.

The expanded audit requests 93 declarations. The 28 additions remain DRAFT;
the 65-target snapshot above is the latest completed verification.

## Continuing work

1. Compile and audit the test/integral/solenoidal batch, correcting actual errors.
2. Prove local bounds and strong measurability for weakly continuous paths;
   establish time integrability of the actual Euler test terms.
3. Implement Definition 1 and Definition 2 with their real analytical objects,
   including genuine matrix-measure test pairings and time measurability.
4. Close the energy lemma's source-space bridge, then continue the Galerkin,
   smoothing, localization and convergence dependencies of the main theorem.

The runner is active. The earlier offline-runner checkpoint is historical;
its completed successor verification is recorded above. CI retains pinned
Lake dependencies on the dedicated Mac and does not change the toolchain.
No Lean or Lake process is run in the ChatGPT workspace.

Development remains in draft PR #1. The Linux Comparator/independent kernels,
author review, release licence and Palomar registration remain open.

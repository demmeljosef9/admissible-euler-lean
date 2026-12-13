# Formalization status

Updated: 13 December 2026.

## Verified checkpoint

The full library/Solution build, separate Challenge build and all **905
transitive axiom checks** passed at
[`fa04c42d4bd2faf7ff40c6a43a7b7bf5c03d335f`](https://github.com/demmeljosef9/admissible-euler-lean/tree/fa04c42d4bd2faf7ff40c6a43a7b7bf5c03d335f),
[Mac ARM64 run 49143203711](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49143203711),
job `151172681139`, at 17:55:35 UTC / 18:55:35 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 905-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-averaging-and-finite-waves`.

## Mathematical status

**Lemmas 1 and 2 are complete and source-reviewed.**
`exists_subsolution_measurable_moment` constructs one velocity and matrix
moment for arbitrary solenoidal L² data and every generalized energy at
least its initial energy. The same witnesses satisfy weak continuity, exact
initial trace, symmetry, genuinely Borel measurable moment pairings, the
full original test equation, a.e. positive defect and exact half-trace ceiling.
Singular moments and nonzero mean are retained. The two simpler existence
wrappers are checked. The natural-dimension generalization and expanded
weighted Galerkin/disintegration proof are recorded in E42–E77, under the
shared smooth-lift/extension convention. Lemma 2 gives the energy bound at
every nonnegative time, including zero.

**The main existence theorem remains open.** Lemmas 3–5 still require
variable-scale smoothing, the final finite-family construction and actual iteration witnesses.
The checked final-limit implication takes the converging subsolution sequence
as an input; construction of that sequence is not yet complete.

The actual localized torus waves have checked linear equations, zero integrated
stress trace, remainder estimates, one-cutoff energy gain and eventual actual
positivity after the source leading quarter-margin. This supporting result
has constants fixed before frequency. The finite assembly now has checked
regularity, linear equations and energy/cross estimates for supplied cutoffs;
selection from the background and the full Lemma 4 conclusion remain open.

## Candidate continuation

The actual kernel moments and solenoidal Bochner average are now checked,
including its source formula, energy ceiling and exact activation trace.
The checked finite waves have both linear equations, zero integrated stress
trace, exact energy additivity and simultaneous gain/cross bounds at one
common frequency. Source correspondence E85/E86/G31–G33 records their scope.
The finite family is still supplied to those checked statements.

The next gate requests **953 reports**, adding 48 DRAFT targets:
VariableScaleVelocityContinuity (7), ScaledSpatialKernel (18),
FiniteWavePositivity (9), TorusCylinderIntegral (8), PartitionCutoffs (1),
AdaptedSpectralPartition (1), and WaveNormBridge (4).
These prove weak continuity and activation splicing of the actual average;
construct the normalized spatial kernel for every positive radius; derive
finite-wave support and positivity; select actual adapted spectral cells and
one cutoff family; and connect actual cylinder integrals and wave energy to
the source torus measure and weighted L² norm. All 48 remain outside the
verified count until the complete gate passes. The finite trace-mass estimate
and final same-witness Lemma 4 assembly are the next construction steps.

## Next mathematical work

1. Compile and audit the 48 smoothing/finite-family candidates and resolve exact diagnostics.
2. Construct variable-scale smoothing of the actual velocity and signed moments;
   prove its corrected equation, strict positivity, normalized trace, weighted
   convergence and all seven conclusions of Lemma 3 simultaneously.
3. Select finitely many cuboids, combine the actual cutoffs/waves and prove
   Lemma 4's exact energy gain and cross-term constants.
4. Construct Lemma 5's successor with rate `1−1/(128d)` and increment `3√D`,
   iterate, and discharge all inputs to the checked final representative theorem.

All Lean/Lake execution uses the Mac Actions runner. Source TeX/PDF bytes
and dependency pins are unchanged. Challenge's eight deliberate statement
holes remain separately compiled and excluded from proof-completion claims.
Counts include supporting declarations and instances, not manuscript results.
All work remains in draft PR #1. Comparator, remaining manuscript coverage,
author review, licensing and final Palomar checks remain later steps.
No merge, public release or registration has occurred.

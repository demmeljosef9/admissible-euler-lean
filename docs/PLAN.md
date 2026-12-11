# Proof plan

## Target and working rules

Prove Theorem 1 of the supplied Demmel–Wiedemann manuscript: every
divergence-free L² datum on `(ℝ/ℤ)^d`, for every integer `d>1`, admits a global
weakly continuous Euler solution with the prescribed initial datum and
kinetic energy bounded by its initial energy at every nonnegative time.
Retain the zero Fourier mode. Singular matrix-valued moments are allowed.

The immutable source, full inventory and exact mathematical differences are
recorded in [TEX_LEAN_CORRESPONDENCE.md](TEX_LEAN_CORRESPONDENCE.md).
[STATUS.md](../STATUS.md) is authoritative for tested commits and runs.
All principal numbered results remain OPEN. The full theorem cannot be
replaced by a statement conditional on its missing analytical constructions.

All Lean/Lake execution uses the authorized GitHub Actions runner. Keep the
Lean, mathlib and transitive pins fixed. Distinguish source/API review from
compiler and axiom evidence. Preserve code and its mathematical correspondence
in the same commits. The separate Challenge's deliberate holes are never
included in proof-completion claims.

## Current dependencies

The fully audited checkpoint contains 93 declarations. The integrated
287-target candidate includes actual weak Euler and subsolution definitions,
time-integrability bridges, the weighted Hilbert space, conditional geometric
convergence, closed limit constraints and passage to the distributional Euler
equation. Eleven preserved modules contain a further 103 public theorem
candidates outside the root build. They include actual Fourier approximation,
periodic integration by parts, wave expansions and bounds, activation and
convex blending, and the scalar/representative part of the final limit proof.
These additions must be compiled and audited before they become checked work.

| Milestone | Mathematical obligation | Remaining completion criterion |
|---|---|---|
| M1 — Specification | Actual torus, Euclidean energy, H, tests, weak Euler and subsolution meanings. | Complete source bridges and check the actual definitions, without hidden regularity or mean restrictions. |
| M2 — Basic analysis | Source all-time energy estimate, measure positivity/variation and weighted deficit. | Compile and audit the integrated candidates; reconcile the full D2 well-posedness and source convention. |
| M3 — Rough existence | Lemma 1 Galerkin solutions and the common velocity/moment limit. | Construct the witnesses and prove every field of IsSubsolution. |
| M4 — Smoothing | Lemma 3 and its seven simultaneous conclusions. | Restart/splice, variable-scale convolution, positivity and quantitative weighted convergence for one common construction. |
| M5 — Oscillations | Lemma 4 localized perturbation. | Support, torus gluing, positivity, moment trace, averaging and exact gain/cross-term constants. |
| M6 — Iteration and limit | Lemma 5 and Theorem 1. | Construct the sequence with rate `1−1/(128d)` and increment `3√D`, then discharge all final-limit inputs. |
| M7 — Remaining coverage and release | Theorem 2 and remaining inventoried claims; Palomar preparation. | Reconcile advertised scope, complete the applicable checks and record the exact reviewed release snapshot. |

## Immediate compiler cycle

Repair the integrated 287-target build first. Its latest attempted execution
compiled several independent new modules but stopped on four proof/API errors;
targeted repairs are committed. Integrate preserved candidates in coherent
batches once the base is sound. Use compiler failures to guide repairs rather
than adding more uncompiled layers indefinitely. Preserve exact logs and axiom
reports at a successful commit. Keep the PR draft while the theorem is open.

## Smooth solenoidal density and the final representative

The final scalar argument is represented by TimeSeparatedTests,
FixedTestPairings and TemporalPrimitive: actual separated Euler tests give a
continuous primitive for each smooth divergence-free pairing, with its initial
term and the exact `2 C E |t−s|` bound. WeakRepresentative constructs one
bounded weakly continuous Hilbert-valued representative from such pairings
on a dense linear domain, using bounded functional extension and Riesz.
It handles one common a.e. exceptional set by a countable dense subset.

The missing spatial bridge has a concrete order:

1. Differentiate each actual multivariate Fourier mode through its Euclidean
   exponential lift. The pinned library has the Fourier basis and L² series
   theorem; the multivariate derivative is a project proof.
2. Test the existing gradient-kernel definition of H with the real and imaginary
   parts of a negative-frequency mode. Derive coefficient transversality
   `Σᵢ kᵢ ûᵢ(k)=0`, including the unrestricted zero mode.
3. Differentiate the existing finite real Fourier polynomials and prove their
   pointwise divergence zero. Use TorusIntegrationByParts to place their actual
   L² classes in H, then transfer ambient convergence to H.
4. Package the dense real submodule of H whose elements have actual smooth
   divergence-free representatives. Prove closure under zero/addition/scalars;
   a bare abstract span is insufficient for the source test construction.
5. Apply the scalar and representative candidates to the same weighted Euler
   limit. Transport the a.e. equation to that representative, retain the
   prescribed initial datum, and use the all-time weak energy bound.

Primary pinned basis support is in
[AddCircleMulti.lean](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Fourier/AddCircleMulti.lean).
This completes the final-limit implication only after its input subsolution
sequence has actually been constructed.

## Lemma 1: concrete construction route

The following routes have been checked against pinned library support but
are **plans, not implemented claims**. Record any adopted proof change in the
correspondence ledger together with its code.

**Finite-dimensional evolution.** Choose an increasing symmetric frequency
exhaustion and construct its genuine solenoidal finite-dimensional subspaces
and orthogonal projections. Rectangular boxes would be a recorded replacement
for the source's spherical truncation. Define the quadratic vector field
inside each space by its Riesz pairing
`⟨Q_N(v),g⟩ = ∫ (v⊗v):∇g`. Prove polynomial regularity and energy cancellation
by actual periodic integration by parts. The pinned
[ODE existence/uniqueness module](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/ODE/ExistUnique.lean)
supplies local solutions. Globalization remains a proof: a smooth cutoff
outside an energy-containing ball gives a bounded globally Lipschitz field;
finite-interval solutions glue by uniqueness, and energy conservation keeps
the cutoff inactive. No global-solution hypothesis is permitted.

**Velocity compactness.** Use fixed finite Fourier-polynomial tests initially.
After the truncation contains a test's support, its projected test is exactly
itself, giving a uniform pairing Lipschitz estimate without first proving the
source's full smooth-test Fourier bound. Extract one subsequence on a countable
dense family and all compact time intervals. Extend the resulting bounded
linear functionals and use Riesz to obtain the actual weakly continuous path,
carrying the projected initial values to the same initial datum.

**Moment compactness.** A possible replacement for separate finite-time
extractions is to use the existing strictly positive exponential time weight.
Extract the finitely many positive space-time measures with densities `vᵢ²`
and `(vᵢ+vⱼ)²` relative to weighted time and torus volume, then recover signed
off-diagonals by polarization. Energy supplies bounded mass and uniform
exponential tails. Finite-measure extraction can split a convergent mass
subsequence into zero-limit mass and positive-limit mass cases; the latter
uses normalized probability measures and tightness. The pinned
[normalization module](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/MeasureTheory/Measure/ProbabilityMeasure.lean)
provides the actual normalization and mass reconstruction identities. Spatial
concentration must remain allowed throughout.

**Disintegration and source bounds.** The pinned
[standard-Borel disintegration module](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Probability/Kernel/Disintegration/StandardBorel.lean)
supplies a genuine conditional kernel. It is relative to the measure's own
time marginal. Prove marginal domination, use its Radon–Nikodym density to
rebase to weighted Lebesgue time, and construct finite spatial signed moments
at every time with harmless choices on exceptional sets. Prove weak
measurability, the exact a.e. trace ceiling, and setwise positive semidefiniteness
of the defect on one common full-measure set. Space-time positivity alone is
insufficient for that last conclusion: use countable dense spatial tests and
rational directions, then continuity and measure regularity. Pointwise weak L²
convergence, bounded multiplication by the square root of the nonnegative test,
lower semicontinuity and Fatou supply the localized quadratic inequality.

**Full test class.** Polynomial tests are useful for extraction but do not
replace Definition 2's tests. A genuine C¹ test-approximation or Fourier-decay
argument must control both the time derivative and spatial gradient, preserve
divergence freedom and the time cutoff, and pass to all source tests. Ambient
L² Fourier convergence does not prove this. Compactly supported tests permit
the explicit `exp(t)` conversion from weighted moment convergence to the
unweighted weak equation.

## Lemmas 3–5

ActivationTime and SubsolutionBlend address only the positive-time selection
and convex-mixture algebra. Lemma 3 still needs the actual restart supplied by
Lemma 1, splicing, variable-scale smoothing `h(t−a)`, the moment correction,
strict positivity and all seven conclusions for one choice of parameters.
The activation proof allows the gap to vanish on an initial interval.

The matrix/eigenpair and perpendicular-direction helpers for Lemma 4 are
checked. LocalizedPotential/LocalizedStress, WaveProfile and WaveBounds address
the actual differential identities, exact wave expansions and fixed-constant
frequency estimates. Cutoff selection, local-to-torus gluing, trace cancellation
and oscillatory averaging remain. The source constants `1/(32d)` and `1/8`
must be obtained from the same perturbation.

Lemma 5 combines these constructions with the weighted energy identity.
Treat zero deficit separately, retain the source smoothing tolerance, derive
the exact rate `1−1/(128d)` and the bound `3√D`, and only then invoke the
conditional geometric convergence helper. The initial subsolution, every
iteration witness and the limit must all have the same initial datum.

## Final fidelity and Palomar checks

The final Challenge must state the actual theorem and transparent meanings of
weak solution, initial data and every-time admissibility using permitted
imports. Compile it separately from Solution. Audit every advertised proof's
transitive axioms; no custom axiom, sorryAx or native reduction may enter.
Reconcile all inventory entries and mathematical differences, including any
replacement construction above. Complete the applicable Comparator and
independent checks, author review, attribution/licensing and exact release
snapshot. No public release or Palomar registration is authorized by the
ongoing development task, and neither has occurred.

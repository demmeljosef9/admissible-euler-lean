# Formalization status

Updated: 12 December 2026, following the successful 07:53 UTC / 08:53 Berlin audit.

## Verified checkpoint

**Lemma 2 is complete and source-reviewed.** The actual theorem
`AdmissibleEuler.IsSubsolution.kineticEnergy_le` gives the energy bound for the
same source subsolution at every nonnegative time, including zero. The proof
retains singular matrix-valued moments and derives the a.e. energy bound from
the positive defect and trace ceiling. Weak continuity supplies every-time
validity. The generalization to all natural dimensions and the replacement
neighborhood argument are recorded in the correspondence report.

The full library/Solution build, separate Challenge build and all **377
transitive axiom checks** passed at
[`af8de7b351d0870d8068b8f3b03aeb8acda5e095`](https://github.com/demmeljosef9/admissible-euler-lean/tree/af8de7b351d0870d8068b8f3b03aeb8acda5e095),
[Mac ARM64 run 48949168075](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48949168075),
job `150552016877`. The reports contain only `propext`, `Classical.choice` and
`Quot.sound`. Challenge's eight deliberate statement holes are compiled
separately and excluded from proof-completion claims. Exact logs, axiom reports
and checksums are retained in `docs/verification/2026-12-12-waves`; the earlier
Lemma 2 checkpoint remains in `docs/verification/2026-12-12-analysis`.

The checked foundation includes actual weak Euler/subsolution definitions,
derived spatial and temporal integrability, signed matrix-measure positivity
and variation bounds, the actual weighted Hilbert space, deficit stability,
zero-deficit Euler solutions, conditional geometric convergence, closed a.e.
limit constraints and passage to the distributional Euler equation for a
supplied converging subsolution sequence. Localized potential/stress identities
also compile and pass their axiom checks. Fourier approximation, periodic
integration by parts, dense-test continuity and generic representative
reconstruction are checked, together with the exact cutoff-wave expansions,
uniform frequency estimates, activation choice, actual subsolution blending
and weighted oscillatory averaging. No zero-mean hypothesis is imposed.

**The main existence theorem remains open.** Lemmas 1, 3, 4 and 5 still require
their analytical constructions. The conditional limit theorem does not supply
that sequence or its weakly continuous representative. All work remains in
draft PR #1; no merge, public release or Palomar registration has occurred.
The original TeX and PDF are unchanged.

## Current integration batch

The root imports and audit now request **448 targets**. The next 71 reports
remain DRAFT until this batch's complete build and audit pass:

| Module | Candidates | Scope |
|---|---:|---|
| TemporalPrimitive | 10 | Scalar primitives derived from the genuine half-line weak identity. |
| TimeSeparatedTests | 8 | Actual product tests and exact residual factorization. |
| FixedTestPairings | 7 | Continuous scalar pairings and their exact Lipschitz bound. |
| FourierSolenoidal | 13 | Mode derivatives, coefficient transversality, general transverse finite polynomials and actual H approximation. |
| SmoothSolenoidal | 7 | Actual smooth solenoidal representatives and density in H. |
| EulerRepresentative | 3 | Same-weighted-class admissible representative with exact initial value; supplied-sequence specialization. |
| PerturbationStep | 3 | Exact weighted deficit expansion and source contraction/increment constants from supplied estimates. |
| TorusPeriodization | 15 | Compact-support-derived smooth periodic gluing and derivative/divergence commutation. |
| GlobalODE | 3 | Actual global trajectories for bounded globally Lipschitz fields, constructed by uniqueness and gluing. |
| FiniteMeasureCompactness | 2 | Normalized tightness and subsequential convergence of actual bounded tight finite positive measures. |

Their mathematical differences and unsupplied construction inputs are explicit
in correspondence E33–E41/G18–G19. Source/API review is not compilation.
Further work in progress is not included in these counts.

## Runner recovery

The reported Abandoned job was run `48902007225`, job `150395166787`, at
`ea4e978ecd0e68249c1360083a0cbfa8bfc40821`. GitHub had marked the job terminal
before the local worker finished. The exact runner source identifies this
status with renewal ending before worker completion; the available evidence
does not identify sleep, connectivity or resource pressure as the cause.
Recovered evidence is retained in `docs/verification/2026-12-12-recovery`.

Subsequent Mac jobs completed normally. The quadratic elaboration timeout was
resolved by inferring the composition argument before propagating its expected
type; no heartbeat increase or statement change was needed. Remaining errors
were localized notation/API/elaboration repairs. The workflow now has a
verified temporary idle-sleep assertion tied to the job worker, without
persistent power-setting changes. All Lean/Lake execution stays on the Mac.

## Next mathematical work

1. Compile and audit the scalar, density, representative, perturbation arithmetic,
   periodization, global ODE and finite-measure compactness modules.
2. Prove actual Fourier coefficient transversality for H, finite-mode solenoidal
   preservation and density of actual smooth divergence-free representatives.
   Specialize the scalar primitive and representative results to the same
   weighted Euler limit.
3. Complete Lemma 1: genuine finite-dimensional Galerkin evolution, global
   energy bounds, velocity compactness and signed-moment disintegration.
4. Complete Lemma 3: restart and splice, variable-scale smoothing, positivity,
   weighted approximation and all seven conclusions for common witnesses.
5. Complete Lemma 4: support and torus gluing, oscillatory averaging, trace
   cancellation, strict positivity and the exact gain/cross-term constants.
6. Assemble Lemma 5 with rate `1−1/(128d)` and increment `3√D`, construct the
   sequence, and discharge all inputs to the final existence proof.

Comparator, the remaining manuscript coverage, author review and final Palomar
release checks remain open. See [PLAN.md](docs/PLAN.md),
[VERIFICATION.md](docs/VERIFICATION.md) and
[TEX_LEAN_CORRESPONDENCE.md](docs/TEX_LEAN_CORRESPONDENCE.md).

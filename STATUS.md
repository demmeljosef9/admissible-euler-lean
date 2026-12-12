# Formalization status

Updated: 12 December 2026, following the successful 07:37 UTC / 08:37 Berlin audit.

## Verified checkpoint

**Lemma 2 is complete and source-reviewed.** The actual theorem
`AdmissibleEuler.IsSubsolution.kineticEnergy_le` gives the energy bound for the
same source subsolution at every nonnegative time, including zero. The proof
retains singular matrix-valued moments and derives the a.e. energy bound from
the positive defect and trace ceiling. Weak continuity supplies every-time
validity. The generalization to all natural dimensions and the replacement
neighborhood argument are recorded in the correspondence report.

The full library/Solution build, separate Challenge build and all **323
transitive axiom checks** passed at
[`35a054a25d4131f2ed3050285c3b24d20b600444`](https://github.com/demmeljosef9/admissible-euler-lean/tree/35a054a25d4131f2ed3050285c3b24d20b600444),
[Mac ARM64 run 48947780271](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48947780271),
job `150547583030`. The reports contain only `propext`, `Classical.choice` and
`Quot.sound`. Challenge's eight deliberate statement holes are compiled
separately and excluded from proof-completion claims. Exact logs, axiom reports
and checksums are retained in `docs/verification/2026-12-12-fourier`; the earlier
Lemma 2 checkpoint remains in `docs/verification/2026-12-12-analysis`.

The checked foundation includes actual weak Euler/subsolution definitions,
derived spatial and temporal integrability, signed matrix-measure positivity
and variation bounds, the actual weighted Hilbert space, deficit stability,
zero-deficit Euler solutions, conditional geometric convergence, closed a.e.
limit constraints and passage to the distributional Euler equation for a
supplied converging subsolution sequence. Localized potential/stress identities
also compile and pass their axiom checks. Fourier approximation, periodic
integration by parts, dense-test continuity and generic representative
reconstruction are now checked as well. No zero-mean hypothesis is imposed.

**The main existence theorem remains open.** Lemmas 1, 3, 4 and 5 still require
their analytical constructions. The conditional limit theorem does not supply
that sequence or its weakly continuous representative. All work remains in
draft PR #1; no merge, public release or Palomar registration has occurred.
The original TeX and PDF are unchanged.

## Current integration batch

The root imports and audit now request **377 targets**. The next 54 reports
cover WaveProfile (18), WaveBounds (7), ActivationTime (3), SubsolutionBlend
(14), and OscillatoryAveraging (11 theorems plus its local Haar instance).
They remain DRAFT until this batch's complete build and audit pass.

Eight preserved modules contain **65 further public theorem candidates**
outside root imports/audit:

| Module | Candidates | Scope |
|---|---:|---|
| TemporalPrimitive | 10 | Scalar primitives derived from the genuine half-line weak identity. |
| TimeSeparatedTests | 8 | Actual product tests and exact residual factorization. |
| FixedTestPairings | 7 | Continuous scalar pairings and their exact Lipschitz bound. |
| FourierSolenoidal | 12 | Actual mode derivatives, coefficient transversality and finite-polynomial preservation of H. |
| SmoothSolenoidal | 7 | Real submodule of actual smooth solenoidal representatives and density in H. |
| EulerRepresentative | 3 | Same-weighted-class admissible representative with exact initial value; supplied-sequence specialization. |
| PerturbationStep | 3 | Exact weighted deficit expansion and source contraction/increment constants from supplied smoothing/wave estimates. |
| TorusPeriodization | 15 | Genuine compact-support-derived smooth periodic gluing and derivative/divergence commutation. |

Their mathematical differences and unsupplied construction inputs are explicit
in correspondence E33–E39/G17–G19. Source/API review is not compilation.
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

1. Compile and audit the wave/activation/averaging batch, then the scalar,
   density, representative, perturbation arithmetic and periodization modules.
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

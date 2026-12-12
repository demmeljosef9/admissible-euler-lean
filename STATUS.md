# Formalization status

Updated: 12 December 2026, following the successful 07:21 UTC / 08:21 Berlin audit.

## Verified checkpoint

**Lemma 2 is complete and source-reviewed.** The actual theorem
`AdmissibleEuler.IsSubsolution.kineticEnergy_le` gives the energy bound for the
same source subsolution at every nonnegative time, including zero. The proof
retains singular matrix-valued moments and derives the a.e. energy bound from
the positive defect and trace ceiling. Weak continuity supplies every-time
validity. The generalization to all natural dimensions and the replacement
neighborhood argument are recorded in the correspondence report.

The full library/Solution build, separate Challenge build and all **287
transitive axiom checks** passed at
[`4d43128631555f00461ff4882d67fe75143d5fd3`](https://github.com/demmeljosef9/admissible-euler-lean/tree/4d43128631555f00461ff4882d67fe75143d5fd3),
[Mac ARM64 run 48946400403](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48946400403),
job `150543141522`. The reports contain only `propext`, `Classical.choice` and
`Quot.sound`. Challenge's eight deliberate statement holes are compiled
separately and excluded from proof-completion claims. Exact logs, axiom reports
and checksums are retained in `docs/verification/2026-12-12-analysis`.

The checked foundation includes actual weak Euler/subsolution definitions,
derived spatial and temporal integrability, signed matrix-measure positivity
and variation bounds, the actual weighted Hilbert space, deficit stability,
zero-deficit Euler solutions, conditional geometric convergence, closed a.e.
limit constraints and passage to the distributional Euler equation for a
supplied converging subsolution sequence. Localized potential/stress identities
also compile and pass their axiom checks. No zero-mean hypothesis is imposed.

**The main existence theorem remains open.** Lemmas 1, 3, 4 and 5 still require
their analytical constructions. The conditional limit theorem does not supply
that sequence or its weakly continuous representative. All work remains in
draft PR #1; no merge, public release or Palomar registration has occurred.
The original TeX and PDF are unchanged.

## Current integration batch

The root imports and audit now request **323 targets**. The next 36 declarations
are DRAFT until their own complete build and axiom audit passes:

| Module | New theorem targets | Scope |
|---|---:|---|
| FourierTorus | 18 | Actual ambient real Euclidean L² Fourier approximation, retaining frequency zero. |
| TorusIntegrationByParts | 10 | Periodic integration by parts and membership of smooth divergence-free fields in the existing H. |
| DenseWeakContinuity | 4 | Weak continuity from a uniformly bounded path and continuous dense-test pairings. |
| WeakRepresentative | 4 | Construction of one weakly continuous representative, with a.e. equality and the initial value. |

The next compiler cycle checks this batch. The remaining seven preserved
modules contain **67** further public theorem candidates outside the root
imports/audit: WaveProfile (18), WaveBounds (7), ActivationTime (3),
SubsolutionBlend (14), TemporalPrimitive (10), TimeSeparatedTests (8), and
FixedTestPairings (7). Their exact claims and remaining inputs are in
correspondence E30–E36/G13–G16. Source/API review is not compilation.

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

1. Compile and audit the 36-target batch, then the remaining preserved modules.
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

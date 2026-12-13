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
Lemma 2 is complete at the recorded 287-target checkpoint. The other numbered
results remain OPEN. The full theorem cannot be
replaced by a statement conditional on its missing analytical constructions.

All Lean/Lake execution uses the authorized GitHub Actions runner. Keep the
Lean, mathlib and transitive pins fixed. Distinguish source/API review from
compiler and axiom evidence. Preserve code and its mathematical correspondence
in the same commits. The separate Challenge's deliberate holes are never
included in proof-completion claims.

## Current dependencies

The fully audited checkpoint contains 744 declarations at
`13ad5c3f01636fe96d2e2d7193c740ef91edf95d`, run 49125820106. It includes
Lemma 2, the actual spaces and analytical bridges, Galerkin evolution and one
common velocity/moment subsequence, exact trace passage, conditional kernels
and the signed matrix family, finite-mode test equations, and actual localized
torus-wave estimates. The final admissible representative implication is
checked for a supplied converging subsolution sequence. Lemma 1 still needs
the limiting full-test equation and positive defect; the smoothing and full
perturbation constructions remain open.

| Milestone | Mathematical obligation | Remaining completion criterion |
|---|---|---|
| M1 — Specification | Actual torus, Euclidean energy, H, tests, weak Euler and subsolution meanings. | Complete source bridges and check the actual definitions, without hidden regularity or mean restrictions. |
| M2 — Basic analysis | Source all-time energy estimate, measure positivity/variation and weighted deficit. | Lemma 2 and its actual D2 energy specialization are checked; remaining definition conventions are tracked under M1. |
| M3 — Rough existence | Lemma 1 Galerkin solutions and the common velocity/moment limit. | Construct the witnesses and prove every field of IsSubsolution. |
| M4 — Smoothing | Lemma 3 and its seven simultaneous conclusions. | Restart/splice, variable-scale convolution, positivity and quantitative weighted convergence for one common construction. |
| M5 — Oscillations | Lemma 4 localized perturbation. | Support, torus gluing, positivity, moment trace, averaging and exact gain/cross-term constants. |
| M6 — Iteration and limit | Lemma 5 and Theorem 1. | Construct the sequence with rate `1−1/(128d)` and increment `3√D`, then discharge all final-limit inputs. |
| M7 — Remaining coverage and release | Theorem 2 and remaining inventoried claims; Palomar preparation. | Reconcile advertised scope, complete the applicable checks and record the exact reviewed release snapshot. |

## Next mathematical cycle

Four candidates now implement the first parts of this cycle:
GalerkinMomentLowerBound (2 reports), RationalMeasurePositivity (2),
PolarizationCombination (7) and GalerkinFullTestEquation (2). The next audit
requests 757 reports. The 13 additions remain DRAFT until full verification;
the exact 744-target evidence is already saved independently.

The full 744-target library/Solution, separate Challenge and axiom audit passed.
Its exact reports are preserved before expanding the target list. Develop small
coherent continuations from this checked base:

1. Actual velocity-kernel Fatou inequality, with spatial weak L² lower
   semicontinuity and the actual joint Galerkin field. No joint pointwise
   representative of the limiting velocity is assumed.
2. Positive/negative finite polarization combinations for the same common
   moment limits. Transfer product-measure order to kernels and use countably
   many rational directions to obtain one null set for defect positivity.
3. Uniform full-test error for the actual Galerkin residual and its convergence
   to zero. Then pass the same residual to the existing velocity and signed
   moment witnesses, retaining the exact initial datum.

For the weak equation, approximate tests before taking the moment limit; this
avoids a second approximation-continuity proof for singular limiting moments.
Use bounded continuous exp-weighted derivative extensions obtained by clamping
time to one compact interval. No negative-time growth assumption or new
subsequence is added. Integrability is established before each integral identity.

After Lemma 1, continue restart/splicing and smoothing, and the actual-wave
strict-positivity and finite-assembly arguments. The compact-sphere coercivity
and structured Reynolds remainder route is prepared for the latter.

Every new module needs a source comparison, targeted compilation, full build
and expanded explicit audit. Keep verified and draft counts separate. The PR
remains draft while the full existence theorem is open.

## Smooth solenoidal density and the final representative

The final scalar argument is represented by TimeSeparatedTests,
FixedTestPairings and TemporalPrimitive: actual separated Euler tests give a
continuous primitive for each smooth divergence-free pairing, with its initial
term and the exact `2 C E |t−s|` bound. WeakRepresentative constructs one
bounded weakly continuous Hilbert-valued representative from such pairings
on a dense linear domain, using bounded functional extension and Riesz.
It handles one common a.e. exceptional set by a countable dense subset.

The spatial bridge in FourierSolenoidal and SmoothSolenoidal and the actual
EulerRepresentative specialization are now checked. Their proof order is:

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

The finite-dimensional evolution, scalar compactness and finite positive
measure extraction portions below now have concrete candidate implementations
in the current candidate batch. Actual velocity reconstruction, weighted moment
tightness and a common velocity/moment subsequence are now implemented as
candidates. Exact trace-budget passage, disintegration, symmetric signed
reconstruction, full smooth-test approximation and finite-mode test paths now
have source-complete candidates too. Defect positivity and passage of the equation to the limiting
velocity/moment family remain open; the finite-mode identity is DRAFT in E63. None closes L1
until the same witnesses satisfy every actual subsolution field.

**Finite-dimensional evolution.** Choose an increasing symmetric frequency
exhaustion and construct its genuine solenoidal finite-dimensional subspaces
and orthogonal projections. The candidates use rectangular boxes, a recorded replacement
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
dense family and all compact time intervals. The actual candidate uses
sequential Banach–Alaoglu and Riesz at each time to identify one bounded
vector. A uniform dense-test estimate proves that the original common
subsequence converges against every H test, uniformly on compact time sets.
Thus the auxiliary pointwise subsequences do not replace the common sequence.
Weak continuity and the prescribed initial value follow for that same path.

**Moment compactness.** The candidate replaces separate finite-time
extractions with the existing strictly positive exponential time weight.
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
supplies a genuine conditional kernel relative to the measure's own time
marginal. WeightedMomentMarginal sums the actual coordinate moments before
bounding them, retaining the exact trace ceiling without a dimension factor.
MomentDisintegration rebases the actual conditional trace kernel with capped
Radon–Nikodym densities, after proving a.e. equality with the uncapped density.
It proves exact product reconstruction and common a.e. identities as full
spatial measures. MatrixMomentLimit uses symmetric polarization to construct
the same genuine signed matrix family, with symmetry at every time, measurable
pairings and the exact a.e. half-trace bound. All remain DRAFT pending CI.

**Remaining positivity proof, not implemented.** For a fixed real direction a,
the signed combination representing `aᵀVa` has coordinate coefficients
`−aᵢ Σⱼaⱼ` and ordered-pair coefficients `aᵢaⱼ/2`. Before extraction this is
exactly the positive density `(a·u_N)²`. Split each coefficient into its positive
and negative parts; pass the resulting order between two positive finite
measures through their common weak limits using E57. To transport product
measure order to kernels, reweight the dominating kernel by the capped
Radon–Nikodym derivative of the smaller product measure. Its pointwise bound
is one; exact product reconstruction and finite-kernel uniqueness give the
a.e. kernel order. Countably intersect rational directions as full measure
inequalities, then use continuity of each finite quadratic form to extend to
real directions. This route needs no further extraction or set-dependent
spatial exceptional sets. It establishes moment positivity only after written
and checked; it does not yet establish the stronger defect inequality.

For `V−v⊗v ≥ 0`, WeakQuadratic supplies the actual spatial weighted quadratic
lower semicontinuity candidate. WeakLpLimit supplies convergence of the same
sequence in the actual weighted path Hilbert space via dominated convergence.
Complete either the time-integrated localized inequality with Fatou, or the
corresponding bounded operator on that path space, and compare the resulting
product measures before transferring their order to kernels. Do not assume a
joint representative or an unproved L² Fubini identification.

VelocityMomentKernel now drafts the genuine kernel `(a · v(t))² dx` for
that same limit. Each measurable-set mass is the squared norm of an actual
bounded indicator-direction operator on L²; weak lower semicontinuity gives
measurability without a joint representative. KernelOrder drafts the two order
bridges: nonnegative continuous tests determine finite-measure order, and
product-measure domination gives full kernel domination on one time-null set.
The next missing argument is the localized time-integrated lower bound, then
the rational-direction intersection and real-direction extension. Neither
new module itself proves positive defect.

**Full test class.** Polynomial tests are useful for extraction but do not
replace Definition 2's tests. FourierTestApproximation constructs a positive
finite trigonometric approximate identity from normalized peak powers. Actual
convolution derivative identities give uniform convergence of the field,
time derivative and spatial gradient on every compact time cylinder, while
preserving divergence freedom and the upper time cutoff. GalerkinTestFunctions
puts all nonnegative slices of one approximation into one fixed actual
Galerkin space. A continuous-field primitive and its genuine L² embedding
prove time differentiation. Global projection is only an auxiliary negative-time
extension; equality of fields and derivatives on the half-line includes t=0.

**Finite-mode equation candidate (E63).** GalerkinWeakEquation pairs the actual
trajectory α with the projected test path β. The derivative of `⟨α,β⟩` splits into the actual
time-derivative test pairing and the actual quadratic integral by the existing
Galerkin vector-field identity. Integrate on `[0,T]`, use the upper cutoff,
and identify the residual with projected initial datum `P_N u₀`. This integrated finite-mode identity is drafted, including the endpoint zero
and one cutoff before the datum and test. After it is checked, pass N to the
common velocity/moment limit, using strong convergence of `P_N u₀`. Then pass the finite test approximation to each original smooth
test. Compact time support permits the explicit `exp(t)` conversion from
weighted moment convergence to the unweighted source equation. Preserve the
same limiting velocity, moment family and initial datum throughout.

## Lemmas 3–5

ActivationTime and SubsolutionBlend address only the positive-time selection
and convex-mixture algebra. Lemma 3 still needs the actual restart supplied by
Lemma 1, splicing, variable-scale smoothing `h(t−a)`, the moment correction,
strict positivity and all seven conclusions for one choice of parameters.
The activation proof allows the gap to vanish on an initial interval.

The matrix/eigenpair and perpendicular-direction helpers for Lemma 4 are
checked. LocalizedPotential/LocalizedStress, WaveProfile and WaveBounds address
the actual differential identities, exact wave expansions and fixed-constant
frequency estimates. Scalar oscillatory averaging is checked. The candidates
SpaceTimePeriodization and PeriodizedWave supply actual joint gluing, linear
equations, support and trace cancellation. ChartVolume identifies the exact
Euclidean/product normalization. PeriodizedWaveEstimates and
PeriodizedWaveEnergy control the actual same wave and prove its one-cutoff
weighted energy limit and eventual quarter-mass gain, including zero cases.
PeriodizedStressEstimates now drafts the actual material-potential bound and
stress remainder `(2 * ‖w̄‖ * C_v + 2 * C_m) / N` in the elementwise matrix norm.
The same-wave identity retains the structured tensors for a later quadratic-form
bound. Remaining work includes verification of those candidates, cutoffs with
the required mass, finite cuboid assembly and absorption into the strict
Reynolds-matrix margin.
The source constants `1/(32d)` and `1/8` must come from the same perturbation.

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

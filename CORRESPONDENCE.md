# Correspondence between the paper and Lean

This document compares the reference paper by Josef Demmel and Emil Wiedemann,
*Global Existence of Admissible Weak Solutions for the Incompressible Euler
Equations*, with the checked Lean development. It records where each result
is proved, how its statement is represented, and where the formal proof uses
a different argument.

The reference is [paper/main.tex](paper/main.tex), with the matching
[PDF](paper/2612.15427v1.pdf); their exact hashes are in
[paper/BASELINE.json](paper/BASELINE.json). The current checked submission
package is recorded in Section 7 and [docs/VERIFICATION.md](docs/VERIFICATION.md).
Its release packaging adds an explicit nonuniqueness specification and two
proved representation bridges in Solution. The existing analytical definitions and proofs
and the reference manuscript are unchanged.

Theorem 1 and Lemmas 1–5 are proved, together with the construction's
almost-everywhere energy equality. The introduction's nonuniqueness remark is
formalized as an additional result, separate from Theorem 1. The whole-space
extension and the global-smooth-solution inactivity remark are not formalized.

## 1. How to read the comparison

Declaration names are relative to the `AdmissibleEuler` namespace unless a
different namespace is displayed. Links point to the actual Lean files.
The TeX labels are those of the unchanged reference source.

**Proved** means that the stated Lean result and its proof dependencies passed
the recorded build and axiom checks. Its relationship to the paper is subject
to the explicit representation conventions in Section 3. **Not formalized**
identifies a source claim for which this repository makes no proof-completion
claim.

We distinguish three kinds of difference:

- **Statement or representation:** a generalized parameter, a stronger
  conclusion, or a precise choice of spaces, tests and measurability.
- **Proof replacement:** an alternative argument establishing the required
  conclusion, sometimes with a different intermediate estimate.
- **Expanded detail:** an implicit analytical step in the paper proved
  explicitly in Lean.

No correction to a theorem or lemma statement is proposed by this report.
The proof replacements below are recorded for their mathematical effect;
compiler repairs and development chronology are kept in the
[historical record](docs/archive/TEX_LEAN_CORRESPONDENCE.md).

## 2. Statement map

| Paper location | Lean declaration | File | Status |
|---|---|---|---|
| Definition 1: weak solution and admissibility | `IsWeakEulerSolution`, `IsAdmissibleWeakEulerSolution` | [WeakEuler](AdmissibleEuler/WeakEuler.lean) | Implemented; see Section 3 |
| Definition 2, `def-sub`: subsolution | `IsSubsolution` | [Subsolution](AdmissibleEuler/Subsolution.lean) | Implemented; see Section 3.4 |
| Deficit and weighted norm after Definition 2 | `energyDeficit`, `weightedNormSq`, `WeightedVelocityL2` | [WeightedEnergy](AdmissibleEuler/WeightedEnergy.lean), [WeightedSpace](AdmissibleEuler/WeightedSpace.lean) | Implemented with integral identities |
| Lemma 1, `existence-sub` | `exists_subsolution`, `exists_subsolution_measurable_moment` | [GalerkinSubsolution](AdmissibleEuler/GalerkinSubsolution.lean) | Proved |
| Lemma 2, `properties-sub` | `IsSubsolution.kineticEnergy_le` | [Subsolution](AdmissibleEuler/Subsolution.lean) | Proved |
| Lemma 3, `deficite-smoothing` | `IsSubsolution.exists_smoothing` | [Smoothing](AdmissibleEuler/Smoothing.lean) | Proved; generalized energy ceiling |
| Lemma 4, `local-oscillations` | `exists_local_oscillation` | [LocalOscillation](AdmissibleEuler/LocalOscillation.lean) | Proved |
| Lemma 5, `convex-integration-step` | `IsSubsolution.exists_perturbation_step` | [ConvexIntegrationStep](AdmissibleEuler/ConvexIntegrationStep.lean) | Proved; generalized energy ceiling |
| Theorem 1, `main-thm` | `exists_admissible_weak_euler_solution`, `globalAdmissibleEulerExistence` | [AdmissibleExistence](AdmissibleEuler/AdmissibleExistence.lean) | Proved |
| Introduction, “Limitations”: a.e. energy equality | `exists_admissible_weak_euler_solution_energy_eq_ae` | [AdmissibleEnergyEquality](AdmissibleEuler/AdmissibleEnergyEquality.lean) | Proved for the same solution |
| Introduction remark, “Weak-strong uniqueness”: additional nonuniqueness criterion | `nonunique_iff_exists_positive_deficit_subsolution` | [Nonuniqueness](AdmissibleEuler/Nonuniqueness.lean) | Proved under Section 3.4's convention |
| Introduction: whole-space extension | — | — | Not formalized |
| Introduction: inactivity for global smooth solutions | — | — | Not formalized |

The standalone declaration `main_existence_specification` in
[Solution.lean](Solution.lean) combines Theorem 1 with the same-solution a.e.
energy conclusion. Its definitions and statement are compared against the
separate Mathlib-only [Challenge.lean](Challenge.lean).

The standalone declaration `nonuniqueness_specification` in
[Solution.lean](Solution.lean) exposes the introduction's nonuniqueness remark
as a separate additional formalized result.
The predicates `AdmissiblePathSpecification` and `SubsolutionSpecification`
display the weak equations, integrability, initial trace, weak continuity,
energy ceiling and signed matrix-measure conditions explicitly. Their bodies
are repeated in the Mathlib-only Challenge and included in Comparator's
definition list. The corresponding Solution bridges,
`admissiblePathSpecification_iff` and `subsolutionSpecification_iff`, identify
them with the existing solution and subsolution structures. These wrappers
use the already proved nonuniqueness theorem; no analytical premise is added.

For this standalone criterion, paths have solenoidal values also at negative
times, matching the library's real-time extensions of paths in $H$. Continuity,
the PDE, moment conditions and energy conclusions concern $t\ge0$, and two
solutions must differ at a nonnegative time. Negative-time values therefore
cannot supply the nonuniqueness witness.

### Notation used below

For a fixed initial datum $u_0\in H$, write

$$
E[v]=\frac12\int_{\mathbb T^d}|v|^2\,dx,\qquad
E_0=E[u_0],\qquad \overline E\ge E_0,
$$

$$
D_{\overline E}(v)=
\int_0^\infty e^{-t}\bigl(\overline E-E[v(t)]\bigr)\,dt,
\qquad
\|v\|_e^2=\int_0^\infty e^{-t}\|v(t)\|_{L^2}^2\,dt.
$$

The paper's deficit $D(v)$ is $D_{E_0}(v)$. The formal smoothing and successor
lemmas allow every permitted $\overline E$, and specialize directly to $E_0$.

## 3. Definitions and representation choices

### 3.1 The torus, Euclidean energy and the solenoidal space

The torus is the product `Fin d → AddCircle (1 : ℝ)`, with product circle
volume. Velocities take values in `EuclideanSpace ℝ (Fin d)`; the energy uses
the Euclidean norm. `kineticEnergy_eq_integral` in
[TorusEnergy](AdmissibleEuler/TorusEnergy.lean) identifies half the Hilbert
norm squared with the paper's integral. [TorusIntegration](AdmissibleEuler/TorusIntegration.lean)
also proves integration over a unit fundamental cube. These are proved
identifications, not additional assumptions on the datum.

The space $H$ is the closed intersection of the kernels of the continuous
functionals

$$
v\longmapsto-\int_{\mathbb T^d}\nabla\psi\cdot v\,dx
$$

for all smooth scalar tests in the convention of Section 3.2.
`mem_solenoidalSubspace_iff` in [Solenoidal](AdmissibleEuler/Solenoidal.lean)
identifies membership with the actual vanishing gradient integrals.
Closedness and completeness are proved. The equivalence of weak continuity
in $H$ and of the included path in ambient $L^2$ is proved in
[SolenoidalTopology](AdmissibleEuler/SolenoidalTopology.lean).

There is no zero-mean condition. The Galerkin spaces retain the zero Fourier
mode. Individual oscillatory increments have zero mean, which is a property
of the construction and does not restrict $u_0$.

### 3.2 Smooth tests, their derivatives and the initial endpoint

[IsSmoothSpaceTime](AdmissibleEuler/SmoothTests.lean) means that the joint
Euclidean lift $(t,x)\mapsto\varphi(t,\pi(x))$ is infinitely differentiable.
A test has a positive upper time cutoff; divergence freedom is required at
nonnegative times. The test may be nonzero at $t=0$.

The spatial derivative is obtained by differentiating the lift and descending
to the torus. [TorusDerivative](AdmissibleEuler/TorusDerivative.lean) proves
independence of the chosen representative and genuine differentiability
under the smoothness hypothesis. The discontinuous representative in a
fundamental cube is never differentiated.
[TestSupport](AdmissibleEuler/TestSupport.lean) proves that the upper-cutoff
condition is equivalent to compact support after restriction to the half-line
times the torus.

This uses the interpretation of $C^\infty_c([0,\infty)\times\mathbb T^d)$
as restrictions of smooth real-time periodic lifts. An equivalence with a
separately defined manifold test class, or an extension theorem for a
separately defined one-sided smooth test class, has **not** been formalized.
The same qualification applies to the scalar tests defining $H$.
It is a convention for tests, not a regularity assumption on the velocity.

### 3.3 Solution paths, integrability and the initial trace

Formal paths have type `ℝ → SolenoidalL2 d`. Every time requirement and
integral is restricted to $[0,\infty)$. The theorems
`weakEulerResidual_congr_nonnegative` and
`isWeakEulerSolution_congr_nonnegative` in
[WeakEuler](AdmissibleEuler/WeakEuler.lean) prove invariance under changes
at negative times. No negative-time equation or regularity is imposed.

Spatial and temporal integrability of the weak residual are derived from
weak continuity, the energy/compact-time bounds and test smoothness. Thus the
proof does not use a default value of Lean's integral on a nonintegrable
function. These obligations are exposed in
[WeakEuler](AdmissibleEuler/WeakEuler.lean),
[SpatialIntegrals](AdmissibleEuler/SpatialIntegrals.lean) and
[EulerTimeIntegrals](AdmissibleEuler/EulerTimeIntegrals.lean).

The initial datum appears in the original initial test term. The definition
of weak solution does not insert a separate initial-equality assumption.
`IsAdmissibleWeakEulerSolution.initial_eq` in
[AdmissibleSubsolution](AdmissibleEuler/AdmissibleSubsolution.lean) derives
$u(0)=u_0$ for every admissible solution. The existence theorem displays that
same equality explicitly.

### 3.4 Matrix-valued measures and weak measurability

A matrix-valued moment is a finite matrix of genuine finite signed measures.
The condition $V_t-v(t)\otimes v(t)\,dx\succeq0$ is imposed on the mass
matrix of every measurable spatial set. The a.e.-time quantifier lies outside
this complete measure-positivity predicate: one exceptional time set works
for all spatial sets. Singular spatial measures remain allowed.

The generic predicate `IsWeaklyMeasurableMoment` in
[MeasurePairing](AdmissibleEuler/MeasurePairing.lean) requires
`AEMeasurable` scalar pairings with every continuous test, entry by entry,
for Lebesgue measure on the half-line. The paper says “weakly measurable”
without specifying a Borel/completed-Lebesgue convention. The formalization
uses the latter a.e. convention. Measurability and integrability against
time-dependent tests are then proved in
[MomentTimeIntegrals](AdmissibleEuler/MomentTimeIntegrals.lean).

There is no general formal equivalence here with a separately specified
pointwise Borel-family predicate. Such an equivalence would require a
common-representative argument. Three distinctions matter:

- Lemma 1's `exists_subsolution_measurable_moment` actually returns Borel
  measurable continuous-test pairings on all real times, a stronger
  property than the generic predicate.
- The final Theorem 1 and a.e.-energy statements contain no auxiliary moment
  or moment-measurability premise.
- The general subsolution lemmas and nonuniqueness equivalence are proved
  for the explicit a.e.-measurable predicate. A mechanically proved
  equivalence for a different Borel-family definition is not claimed.

## 4. Differences in the proof

### 4.1 Lemma 1: construction of an initial subsolution

**Statement.** The formal existence result retains the same datum, permitted
ceiling $\overline E$, initial trace and matrix-measure conditions. The
auxiliary theorem works in every natural dimension; Theorem 1 still has
the paper's $d>1$ assumption.

**Fourier approximation.** [GalerkinSpaces](AdmissibleEuler/GalerkinSpaces.lean)
uses nested symmetric boxes of integer frequencies in place of spherical
cutoffs. They include zero and eventually contain every finite frequency set.
This changes the approximating sequence, without changing its limiting datum
or introducing a mean restriction.

**Velocity compactness.** Instead of establishing the paper's displayed
uniform estimate for every smooth test at once, the proof first establishes
uniform Lipschitz estimates on a dense family of finite-mode tests.
A sufficiently large Galerkin projection fixes any such test; the finitely
many earlier projections are bounded separately.
[GalerkinTrajectories](AdmissibleEuler/GalerkinTrajectories.lean),
[HilbertPathLimit](AdmissibleEuler/HilbertPathLimit.lean) and
[GalerkinVelocityLimit](AdmissibleEuler/GalerkinVelocityLimit.lean)
then construct a common weakly continuous limit, with convergence against
every $H$ test uniformly on compact time intervals.

**Moment compactness.** The proof extracts positive directional moments as
finite measures with time weight $e^{-t}dt$, then reconstructs the matrix
family by disintegration and polarization. It refines the same velocity
subsequence. The strictly positive weight preserves the half-line null sets;
the final equation is the original unweighted equation. The main files are
[WeightedMomentTightness](AdmissibleEuler/WeightedMomentTightness.lean),
[GalerkinCommonLimit](AdmissibleEuler/GalerkinCommonLimit.lean),
[MomentDisintegration](AdmissibleEuler/MomentDisintegration.lean) and
[MatrixMomentLimit](AdmissibleEuler/MatrixMomentLimit.lean).

The trace bound is passed after summing the diagonal measures, preserving
$\frac12\operatorname{tr}V_t(\mathbb T^d)\le E_0$ without a dimension loss.
[GalerkinDefectPositivity](AdmissibleEuler/GalerkinDefectPositivity.lean)
intersects the rational-direction inequalities on one common exceptional
time set and extends to all real directions. This supplies the simultaneous
measure positivity implicit in the short paper proof.

**The full test class.** A positive finite trigonometric approximate identity
approximates the test field and both derivatives on compact time cylinders,
preserving divergence freedom and the time cutoff.
[FourierTestApproximation](AdmissibleEuler/FourierTestApproximation.lean)
and [GalerkinLimitEquation](AdmissibleEuler/GalerkinLimitEquation.lean)
therefore recover the original weak equation, including the initial term.
Finite-mode tests are an intermediate device, not the final test class.

### 4.2 Lemma 2: the energy bound at every time

The trace of the positive measure defect gives the a.e. energy bound, with
density integrability and the trace/energy identity proved in
[MeasureEnergy](AdmissibleEuler/MeasureEnergy.lean).

The paper then selects good times approaching a given time and uses weak
lower semicontinuity. [AllTimeBound](AdmissibleEuler/AllTimeBound.lean)
uses a short replacement: a strict violation would persist on a right-hand
neighborhood by lower semicontinuity, and that neighborhood has positive
measure, contradicting the a.e. bound. This includes time zero.

The conclusion, constant and time quantifier are unchanged. The abstract
helper does not need the PDE or moment measurability; the actual subsolution
theorem supplies the required weak continuity and a.e. bound.

### 4.3 Lemma 3: smoothing after the onset of deficit

**Statement.** For $d>1$, an input subsolution with any permitted ceiling
$\overline E\ge E_0$ and $D_{\overline E}(v)>0$ admits witnesses with
$0<a<b<c$. Specializing to $\overline E=E_0$ gives the source statement.
One common collection of witnesses $a,b,c,w,W$ and their continuous tail
representatives satisfies all seven conclusions. It preserves both $v$ and
$V$ on $[0,a]$; the source's displayed prefix conclusion asks only for
velocity agreement. The continuous representatives are explicitly identified
with the actual $L^2$ path and the actual measure densities for $t>a$.

The quantitative conclusions are retained:

$$
\|w-v\|_e\le\sqrt{D_{\overline E}(v)},\qquad
|D_{\overline E}(w)-D_{\overline E}(v)|
\le\frac{D_{\overline E}(v)}{256d},
$$

$$
\int_{[b,c]}e^{-t}\bigl(\overline E-E[w(t)]\bigr)\,dt
\ge\frac12D_{\overline E}(v).
$$

**Smoothing construction.** The proof carries out the restart and convex
mixture that create trace slack. It chooses one product of normalized
time/spatial bump functions allowed by the paper and periodizes the spatial
kernel over the full lattice. This handles every positive smoothing radius,
including the growing radius $h(t-a)$. Singular moments are convolved as
measures, without assuming that the input $V$ has a density.

The corrected moment has the paper's coefficient $1+h\tau$ and negative
symmetric velocity correction.
[VariableScaleWeakEquation](AdmissibleEuler/VariableScaleWeakEquation.lean)
derives its weak equation using transformed tests and justified integral
interchanges. [VariableScaleCovariance](AdmissibleEuler/VariableScaleCovariance.lean)
proves exactly

$$
\widetilde W+h^2I-w\otimes w\succeq0.
$$

The scalar trace normalization then gives strict positivity and the exact
trace equality at every time after $a$. The formal proof makes “sufficiently
small $h$” explicit; its sufficient restriction is
$0<h<\min(1,\mathrm{slack}/(2\overline E+d))$.
There is no additional factor in the displayed covariance correction.

**Replacement convergence argument.** The paper proves strong spatial
$L^2$ convergence for a.e. time and then applies dominated convergence.
The formal proof establishes the required weighted convergence directly.
Writing $v_\theta$ for the fixed blended input to smoothing, it proves

$$
\|w_h\|_e^2\le\|v_\theta\|_e^2+2\overline E h e^{-a},
\qquad
\langle v_\theta,w_h\rangle_e\longrightarrow\|v_\theta\|_e^2.
$$

The Hilbert distance identity gives $\|w_h-v_\theta\|_e\to0$.
The estimate $\|v_\theta-v\|_e\le2\theta\sqrt{2\overline E}$, followed by
the triangle inequality, gives the required closeness to the original path.
See [VariableScaleWeightedBound](AdmissibleEuler/VariableScaleWeightedBound.lean),
[VariableScaleWeightedCross](AdmissibleEuler/VariableScaleWeightedCross.lean)
and [VariableScaleWeightedConvergence](AdmissibleEuler/VariableScaleWeightedConvergence.lean).
The separate pointwise-a.e. strong-convergence intermediate from the paper
is not exported by this argument. The weighted conclusion needed by the
lemma is proved with the same constants and witnesses.

### 4.4 Lemma 4: localized oscillations

**Statement.** The same two fields $z,Z$ satisfy the three linear identities,
compact support in the open time interval, strict Reynolds-stress positivity
and both quantitative estimates. The background is required to be continuous
only on the closed source cylinder. Lean additionally displays weighted
product integrability and states the differential identities for all real
times after extension by zero.

**Spectral choice and local margins.** The proof chooses a maximal eigenpair
internally. The public spectral helper exposes the unit eigenvector and the
numerical bound $\lambda\ge\operatorname{tr}R/d$ needed later; it does not
export a maximality certificate for that witness.
[FrozenStressMargin](AdmissibleEuler/FrozenStressMargin.lean) obtains the
uniform quadratic-form margin directly by compactness, replacing the paper's
particular sufficient matrix-norm estimate. The required positivity and trace
comparison are preserved.

**Partition and waves.** The tagged cells, cutoffs, half-mass estimate and
coverage up to boundary null sets are constructed explicitly. Directions
are selected at the tags; no continuous eigenvector field is required.
The Euclidean localized waves are periodized through integer translations.
Support, local finiteness, smoothness and integral transport are proved in
[SpaceTimePeriodization](AdmissibleEuler/SpaceTimePeriodization.lean) and
[PeriodizedWave](AdmissibleEuler/PeriodizedWave.lean). Neither rational
directions nor integer frequencies are imposed on the local waves.

The proof intersects the eventual positivity, energy-gain and cross-pairing
conditions and chooses one common sufficiently large frequency.
[FiniteWaveGain](AdmissibleEuler/FiniteWaveGain.lean) and
[PartitionTraceMass](AdmissibleEuler/PartitionTraceMass.lean) recover exactly

$$
\|z\|_e^2\ge\frac1{32d}
\int_{I\times\mathbb T^d}e^{-t}\operatorname{tr}R\,dx\,dt,
\qquad
\left|\int_{I\times\mathbb T^d}e^{-t}w\cdot z\,dx\,dt\right|
\le\frac18\|z\|_e^2.
$$

The finite-dimensional identities, localization and frequency limits are
expanded proofs of the paper's construction. No partition, margin or
oscillatory-limit conclusion is assumed by the final lemma.

### 4.5 Lemma 5: the quantitative successor

The successor is the paper's actual pair

$$
v_{q+1}=w+z,\qquad V_{q+1}=W+Z\,dx.
$$

[LocalPerturbationSuccessor](AdmissibleEuler/LocalPerturbationSuccessor.lean)
and [SmoothSubsolutionPerturbation](AdmissibleEuler/SmoothSubsolutionPerturbation.lean)
verify every subsolution field, including the original initial datum,
measure positivity, symmetry, measurability and the trace ceiling. The
continuous representatives are used only where their identification with
the actual velocity and moment has been proved.

The formal statement again permits every $\overline E\ge E_0$. With
$D=D_{\overline E}(v_q)$, it retains the exact source conclusions

$$
D_{\overline E}(v_{q+1})\le
\left(1-\frac1{128d}\right)D,\qquad
\|v_{q+1}-v_q\|_e\le3\sqrt D.
$$

The deficit identity and the $3/8$ improvement from the cross estimate are
proved in [PerturbationStep](AdmissibleEuler/PerturbationStep.lean).
For the increment bound, the formal arithmetic uses the coarser intermediate
bounds $D_{\overline E}(w)\le\frac32D$ and $\|z\|_e^2\le4D$.
These still give the same displayed constant $3$. If $D=0$, the original
pair is returned, as in the paper.

### 4.6 Theorem 1: the sequence, limit equation and representative

**One actual sequence.** [SubsolutionSequence](AdmissibleEuler/SubsolutionSequence.lean)
starts from Lemma 1 and recursively selects successors. A state contains its
velocity, moment and subsolution proof; the successor relation supplies both
estimates for those same states, so all bounds refer to the same sequence.
The final theorem supplies the proved Lemma 5;
no successor or convergence hypothesis remains.

[GeometricIteration](AdmissibleEuler/GeometricIteration.lean) constructs the
limit in the complete weighted space. Besides the paper's convergence,
the generic argument gives an explicit tail bound

$$
\operatorname{dist}(v_q,U)\le
\frac{3\sqrt{D(v_0)}\,(\sqrt r)^q}{1-\sqrt r},
\qquad r=1-\frac1{128d}.
$$

[WeightedLocal](AdmissibleEuler/WeightedLocal.lean) retains the source
finite-horizon comparison with the factor $e^T$.

**Closed constraints.** Where the paper uses uniqueness of weak limits,
[WeightedConstraints](AdmissibleEuler/WeightedConstraints.lean) extracts an
a.e. strongly convergent subsequence and uses the closed solenoidal energy
sublevel. This proves solenoidality and the a.e. energy bound for the already
chosen weighted limit. It does not replace full-sequence weighted convergence
by a new limiting solution.

**A weaker intermediate defect estimate.** This is the main quantitative
difference in the final passage. The paper uses

$$
|\mathrm{error}_q|
\le 2e^T\|\nabla\varphi\|_\infty D(v_q).
$$

`IsSubsolution.momentDefectTimeError_bound` in
[DefectEstimate](AdmissibleEuler/DefectEstimate.lean) proves instead

$$
|\mathrm{error}_q|\le 2d^2Ce^T D(v_q),
$$

where $C$ bounds the uniform norm of each scalar derivative entry of the test
field. Signed entry variations are bounded by the positive trace measure,
then the $d^2$ entries are summed. The finite $C,T$ are derived from the fixed
test and are independent of $q$. Hence the error still tends to zero as
$D(v_q)\to0$. The sharper operator-norm estimate from the paper is not claimed;
the weak Euler equation and all lemma constants above are unaffected.

**Nonlinear passage.** The paper states local $L^1$ convergence of
$v_q\otimes v_q$. The formal proof instead proves continuity of the tested
quadratic integral on local $L^2$, then continuity of the actual weak
residual on the weighted space.
[LocalWeakStability](AdmissibleEuler/LocalWeakStability.lean) and
[WeakLimitEquation](AdmissibleEuler/WeakLimitEquation.lean) combine this with
the vanishing defect. This proves the original distributional equation;
a separate tensor-valued $L^1$ convergence theorem is not exported by this
chain.

**Weakly continuous representative.** The paper's density argument is
expanded into smooth-solenoidal Fourier density, scalar time primitives,
extension of bounded linear functionals, Riesz representation and a
countable dense family. [EulerRepresentative](AdmissibleEuler/EulerRepresentative.lean)
and [WeakRepresentative](AdmissibleEuler/WeakRepresentative.lean) produce
one weakly continuous representative with the original initial pairing.
Lower semicontinuity gives its energy bound at every nonnegative time, and
the initial pairing gives $u(0)=u_0$. This is an expanded construction of the
source representative, not an assumed time-continuous modification.

## 5. The two additional introductory claims

### 5.1 Almost-everywhere energy equality

The paper already states that its constructed solution has energy $E_0$
almost everywhere. The formal theorem exposes this conclusion together with
admissibility and the initial trace, for the same solution.

The deficits tend to zero along the actual sequence. Continuity of the
weighted deficit transfers zero deficit to its limit, and the representative
identity transfers it to the same admissible path. The zero-deficit
characterization in [WeightedEnergy](AdmissibleEuler/WeightedEnergy.lean)
uses integrability, nonnegativity and $e^{-t}>0$ to obtain a.e. equality.

The result does not say that every admissible solution has this equality,
that equality holds at each positive time, or that isolated energy drops
actually occur. It proves no two-time or local energy inequality.

### 5.2 Additional result: nonuniqueness and positive deficit

This is an unnumbered remark in the introduction, formalized here as an
additional result separate from Theorem 1. The paper states the equivalence
without a proof; the Lean development supplies that argument.

For two admissible solutions with the same datum, the forward implication
constructs their midpoint velocity and average tensor moment. The identity

$$
E\!\left[\frac{u+v}{2}\right]
=\frac{E[u]+E[v]}2-\frac18\|u-v\|_{L^2}^2
$$

shows that zero midpoint deficit would force a.e. equality. Weak continuity
then gives equality at every nonnegative time, contradicting distinctness.
See [AdmissibleSubsolution](AdmissibleEuler/AdmissibleSubsolution.lean) and
[NonuniquenessDeficit](AdmissibleEuler/NonuniquenessDeficit.lean).

For the converse, [SubsolutionSeparation](AdmissibleEuler/SubsolutionSeparation.lean)
constructs two subsolutions separated by one smooth compactly supported test
pairing. The smoothing and wave arguments are strengthened to control changes
in this fixed scalar pairing while retaining the original deficit contraction
and increment bounds. [WeakPerturbationStep](AdmissibleEuler/WeakPerturbationStep.lean)
and [PairingIteration](AdmissibleEuler/PairingIteration.lean) then give two
admissible limits whose pairings remain separated.

The final equivalence in [Nonuniqueness](AdmissibleEuler/Nonuniqueness.lean)
keeps the same datum and ceiling **exactly $E_0$** on both sides. Distinctness
is witnessed at some $t\ge0$, so arbitrary negative-time extensions cannot
supply it. It asserts two distinct solutions when a positive-deficit
subsolution exists; it does not assert nonuniqueness for every datum or
separately establish infinitely many solutions. The convention for the
generic subsolution is the one stated in Section 3.4.

## 6. What is outside the formalized scope

The introductory whole-space extension is not proved here. Nor is the
interpretation that the construction remains inactive whenever a global
smooth solution exists, which the paper discusses using weak–strong
uniqueness. The zero-deficit branch of Lemma 5 is proved; that does not by
itself establish the latter interpretation for every globally smooth datum.

The questions about domains with physical boundaries, local admissibility,
and a strong two-time energy inequality are limitations discussed in the
paper, not additional theorems claimed by this repository.

## 7. Verification and review

At `b1340832cff179ed0e2c52313873816d6e89a0c8`, the full library/Solution
build, separate Challenge build and all **1,234 explicit transitive axiom
reports** passed in
[project verification run 49517712540](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49517712540).
The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The same project verification run compared **ten theorem targets and fifteen
transparent definitions**. Its coverage includes both standalone specifications,
the explicit admissible-path and subsolution predicates, and the supporting
results selected in [comparator.json](comparator.json). The nonuniqueness
wrapper and its two representation bridges are included in the axiom audit.
The ten intentional Challenge holes belong to its separate specification
environment.

Lean's default kernel, con-ron and NanoDa accepted the exported proof.
The same public commit also passed the
[official full preflight](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49517713329)
under `palomar-standard-v1`, including canonical Challenge provenance and
the isolated build and proof checks. Palomar submission and registration
remain separate actions.
Historical evidence retains its original scope: the earlier primary-existence
Comparator checked nine theorem targets and thirteen definitions, and the
earlier full proof audit checked 1,231 declarations.

Exact commits, Actions runs and original evidence are listed in
[docs/VERIFICATION.md](docs/VERIFICATION.md). Compilation and axiom checking
certify the formal statements; their comparison with the paper is a separate
mathematical review. This document was checked against the actual statements
and main proof chains by independent AI reviews. On 15 December 2026, Josef
Demmel inspected the repository and Lean sources and confirmed that he was
satisfied with them.

### Presentation references

The theorem map and explicit discussion of scope and proof changes follow
the presentation of Scott Armstrong's
[CoarseGraining correspondence](https://github.com/scottnarmstrong/CoarseGraining/blob/main/CORRESPONDENCE.md)
and [Armstrong–Vicol formalization](https://github.com/scottnarmstrong/AVAnomalousDiffusion#scope-and-differences-from-the-paper).

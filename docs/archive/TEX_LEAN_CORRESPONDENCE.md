> Historical document preserved from commit `2b83a98214e7aa7f8c993409a0e79d6f97877aa1`.
> Its dated statuses describe development at the time. Current mathematical coverage
> is in [CORRESPONDENCE.md](../../CORRESPONDENCE.md); current checks are in
> [docs/VERIFICATION.md](../VERIFICATION.md). Relative evidence links have been adjusted.

# TeX–Lean correspondence

This is the mathematical comparison record for the supplied admissible Euler
paper. Update the affected entries with each mathematical change. A successful
build and a faithful translation are separate requirements.

## Source baseline and scope

**Paper:** Josef Demmel and Emil Wiedemann, *Global Existence of Admissible Weak
Solutions for the Incompressible Euler Equations*, arXiv:2612.15427v1.

| Supplied source | Bytes | SHA-256 |
|---|---:|---|
| `main (10).tex` | 39,311 | `e985982a19d34315c83911d6f956600918ca54f61dba587e3e7dd965e3eb2832` |
| `2612.15427v1.pdf` | 478,901 | `784ee913124fb2151a6c7a6c15e2a21642bf3687f8b4e9f242a3275449f64e7a` |

Locations below refer to this TeX baseline. Its bibliography is embedded; no
external manuscript inputs were supplied or are required. The supplied PDF
agrees with the title, definitions and numbered statements checked during
intake. A complete final comparison remains required. The TeX's dynamic date
does not determine the mathematical baseline: the file hashes do.

The verified active scope is Theorem 1 with its complete Lemmas 1–5 proof
chain, same-solution a.e. energy equality U3, and both directions of the
nonuniqueness criterion U1. Theorem 2 is excluded at the user's explicit
request on 13 December 2026; its draft work is preserved only in history.
The additional whole-space and inactivity claims U2/U4 remain unformalized
and explicitly inventoried. Historical literature descriptions are
bibliographic context, not new results claimed by this project.

## Status and implication conventions

- **OPEN:** the source item has no completed, checked formalization.
- **DRAFT:** Lean source exists, but its compilation or correspondence is pending.
- **CHECKED:** the named declaration and its dependencies passed the recorded
  compiler and axiom checks. This alone does not close a source item.
- **CLOSED:** the required declaration is checked and its statement, definitions,
  dependencies and mathematical differences have been reviewed against the source.

**Lemma 2 is CLOSED** at code commit `4d43128631555f00461ff4882d67fe75143d5fd3`,
[run 48946400403](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48946400403).
All 287 requested declarations passed the full build and transitive axiom audit.
The actual source specialization and its dependencies were independently
compared with `properties-sub`: the same path, arbitrary source energy ceiling,
singular moments and every nonnegative time, including zero, are retained.
Lemma 1 is also CLOSED at `4be9ecb3b3822e7f391ea4286946027804856093`,
[run 49134301770](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49134301770).
The full 789-target build and audit passed. Its actual source witness exposes
genuinely Borel measurable moment pairings, retaining the shared smooth-lift
and real-time-extension conventions. Lemma 4 is also CLOSED at the recorded
991-target gate. The 1214-target gate at `f717bdf1cb9f4120224603fbbd564d4500a03600`
(run 49160854068) now closes L3, L5, T1 and U3. E117–E133 and all prior
1171 reports passed the full build and allowed-axiom audit. U1 is CLOSED at
`f27a1d58836307eb3a8d8c8f6628e4056b059528`, run `49169305950`, with all
1231 declarations passing the full build and allowed-axiom audit (E134–E145).
Verification records identify the tested commit and actual declarations;
a running workflow is not evidence. Later chronological entries retain their
historical scope labels; the inventory and final scope decision govern current status.

For a paper claim `P` and Lean claim `L`, record whether `L ⇒ P`, `P ⇒ L`, both,
or neither has been established. A bridge with an unproved hypothesis remains
open. Extra regularity, restricted dimensions, changed time quantifiers, or
weakened conclusions must not enter unnoticed. Target declaration names below
are assigned only when actual code exists.

## Shared conventions and definition obligations

These are source requirements. Entries explicitly marked pending are not
claims that a Lean representation or conversion theorem already exists.
The spatial foundation and measure-energy continuation are CHECKED at `aecf9b17` (65 audited declarations). Its interface and the
remaining proposed weak-solution definitions are described in
[SPECIFICATION_PLAN.md](SPECIFICATION_PLAN.md). The actual weak-solution and subsolution predicates and their analytic bridges
are checked in the 287-target snapshot. The remaining source conventions,
including the a.e. measurability convention in R9, remain explicit.

| ID | Source meaning | Formal representation and bridge obligation |
|---|---|---|
| C1 | `d` is an integer greater than one; the domain is `(ℝ/ℤ)^d`. | CHECKED `Torus d := Fin d → AddCircle (1 : ℝ)` with actual product `torusVolume`, normalization theorem and probability instance. These foundational definitions work for all `d`; the main theorem still requires every `d≥2`. TorusIntegration proves the actual measure-preserving map from product Lebesgue measure on [0,1)^d, integrability transport and integral/energy formulas. |
| C2 | Vector norms and dot products are Euclidean; `a ⊗ b` has entries `aᵢ bⱼ`. | CHECKED `SpatialVector d := EuclideanSpace ℝ (Fin d)` and `VelocityL2 d` use the actual Euclidean norm; the coordinate energy identity is checked. Existing coordinate matrix helpers use `dotProduct`. The ordinary function-space supremum norm is not used as Euclidean energy. |
| C3 | `H` consists of divergence-free vector-valued `L²` classes. No zero-mean hypothesis is imposed. | CHECKED `solenoidalSubspace` is the kernel intersection of all smooth scalar-test divergence functionals. `SolenoidalL2` has inherited inner product and proved closedness/completeness. The functional equals the actual negative gradient integral, whose integrability is derived. Smooth-lift/manifold interpretation remains explicit. |
| C4 | Time is `[0,∞)`; `u ∈ C_w([0,∞);H)` and `u(0)=u₀`. | CHECKED time-extension helpers use real paths restricted to `Ici 0`, with negative times unconstrained. CHECKED `solenoidal_weak_continuousOn_inclusion` supplies the actual H-to-ambient weak-continuity bridge. E39 constructs the weakly continuous representative and exact initial trace from a supplied converging subsolution sequence; CHECKED E129–E132 construct that actual sequence and the same T1/U3 witnesses; the primary existence chain is CLOSED at the 1214-target gate. |
| C5 | Smooth divergence-free test functions can be nonzero at time zero and have compact support in the time half-line. | CHECKED spatial derivatives and regularity descend from smooth Euclidean lifts. CHECKED `IsSmoothVectorTest` uses joint smoothness on real time and a positive upper cutoff; `IsDivergenceFreeTest` imposes divergence zero only for nonnegative times. Actual time derivatives, bounds, cutoff inheritance and an example nonzero at zero are checked. TestSupport proves the exact equivalence with compact support on the true half-line times the torus. Smoothness is interpreted by periodic lifts and real-time extensions, as explicitly recorded in R6. |
| C6 | `E[v] = (1/2)∫ |v|²`; admissibility is `E[u(t)] ≤ E[u₀]` for every `t ≥ 0`. | CHECKED `kineticEnergy` is half the actual L² norm squared and equals the source integral, with squared-norm integrability proved. `MeasureEnergy` derives the a.e. bound from PSD defect and trace mass; weak continuity and the actual H inclusion give `IsSubsolution.kineticEnergy_le` for every nonnegative time. This closes L2; no two-time monotonicity is asserted. |
| C7 | `V_t` is a weakly measurable family of finite symmetric matrix-valued measures; positivity and trace bounds are initially almost everywhere in time. | CHECKED `MatrixSignedMeasure` has genuine signed entries, and `IsPosSemidefMeasure` tests every measurable-set mass matrix. The tensor density is integrable and representative-independent. Fixed and varying test pairings and their time integrability are checked for the actual D2 fields. Singular parts are retained. The a.e.-measurability convention is recorded in R9. |
| C8 | `D(v)=∫₀∞ e⁻ᵗ(E[u₀]−E[v(t)])dt`; `‖v‖ₑ²=∫₀∞ e⁻ᵗ‖v(t)‖₂²dt`. | CHECKED WeightedEnergy defines the actual integral expressions and derives mass one, weighted integrability, deficit identity, nonnegativity and the zero-deficit characterization. WeightedSpace realizes the actual complete L² space for this weighted measure; representative and norm identities are checked. WeightedStability extends the deficit formula and continuity to arbitrary weighted classes. |
| C9 | Matrix positivity is quadratic-form positivity; `(A)_sym=(A+Aᵀ)/2`. | The helper module defines `symmPart`, `reynoldsStress`, `velocityIncrement` and `momentIncrement` by the displayed source formulas. It uses `Matrix.PosSemidef` and `Matrix.PosDef`; over `ℝ`, their Hermitian/quadratic-form conditions have the source's symmetric/positive meaning. The half-bound is stated pointwise on quadratic forms. Source comparison and helper compilation/axiom checks passed in the recorded snapshot below; the later matrix-norm inequalities remain pending. |

## Principal source inventory

No entry in this table is closed by the initial finite-dimensional helper.
For each OPEN entry, the full statement relationship and dependency audit are
pending; no equivalence with an unspecified future Lean statement is asserted.

| ID | Source location | Required content | Lean coverage | Status |
|---|---|---|---|---|
| D1 | Definition 1, line 124 | Weak continuity; solenoidality; the distributional equation with its initial term for every admissible test; energy admissibility at every time. | Actual `IsWeakEulerSolution` and `IsAdmissibleWeakEulerSolution` compile with checked spatial/time integrability, compact-support, coordinate-contraction and cube-integration bridges. No separate initial-equality or integrability field is inserted. | Definitions and analytic bridges CHECKED; remaining smooth-test convention and full final source review tracked explicitly |
| T1 | `main-thm`, line 135 | For every `u₀ ∈ H`, one global admissible weak solution with that initial datum. | `exists_admissible_weak_euler_solution` and `globalAdmissibleEulerExistence` construct the actual solution for every d>1, with exact initial equality and no remaining analytic premise. `main_existence_specification` exposes the ambient statement and the same-witness U3 conclusion. | CLOSED at `f717bdf1`, run 49160854068; E129–E133; independent AI source review |
| T2 | Theorem 2, line 155 | A `C¹` Euler solution `U` and an admissible weak solution with the same initial datum agree on `[0,T]`. | Stated and cited, without proof, in the manuscript. Explicitly excluded from requested formalization by the user on 13 December 2026. Paused draft work is preserved in history only. | EXCLUDED BY USER |
| D2 | `def-sub`, line 180 | Actual weak formulation, initial trace, measure-valued symmetric moment, positive semidefinite defect almost everywhere, and generalized-energy bound almost everywhere. | Actual `IsSubsolution` retains all these fields. Moment testing, weak measurability, positivity/variation, time-dependent integrability and density pairing are CHECKED. Its energy implication is the completed L2 specialization. | Definitions and analytic well-posedness CHECKED; R9 convention remains explicit |
| L1 | `existence-sub`, line 201 | For every `u₀ ∈ H` and `Ē ≥ E[u₀]`, a subsolution with initial datum `u₀` and generalized energy `Ē`. | `exists_subsolution_measurable_moment`, `exists_subsolution_initial_energy` and `exists_subsolution` construct the same v,V with every Definition 2 field and actual Borel moment pairings, for arbitrary data and every permitted energy. All analytical premises are discharged. Generalizes to every natural dimension; the shared smooth-test convention is retained. | CLOSED at `4be9ecb3`, run 49134301770 |
| L2 | `properties-sub`, line 230 | Every subsolution of generalized energy `Ē` satisfies `E[v(t)] ≤ Ē` at every time. | `AdmissibleEuler.IsSubsolution.kineticEnergy_le` derives the bound for the same actual source path via the H-to-ambient weak inclusion, PSD defect and trace bound. No a.e. energy bound is assumed. The actual integral-energy bridge is checked. | CLOSED at `4d43128631555f00461ff4882d67fe75143d5fd3`, run 48946400403; independent source comparison completed |
| L3 | `deficite-smoothing`, line 248 | From D(v)>0, obtain one a>0, one compact I inside (a,∞) and one subsolution satisfying all seven source conclusions. | `IsSubsolution.exists_smoothing` supplies the common witnesses and actual continuous representatives, original prefix, full weak equation, strict positivity, exact trace and all quantitative bounds. General permitted E specializes to initial energy. | CLOSED at `f717bdf1`, run 49160854068; E124–E127; independent AI source review |
| L4 | `local-oscillations`, line 343 | From continuous w,W and positive definite R=W−w⊗w on the closed positive-time cylinder, obtain smooth compactly supported perturbations satisfying both linear equations, zero integrated trace, strict remaining positivity and both exact quantitative bounds. | `AdmissibleEuler.exists_local_oscillation` constructs the same actual z,Z for every conclusion, including 1/(32d) gain and 1/8 cross ratio. All partition, cutoff, mass and frequency inputs are discharged. Relative background continuity only; all-time equations and genuine weighted integrability strengthen the conclusion. Recorded norm, torus and smooth-test conventions apply. | CLOSED at `4e0c183b793017768902937b922a372af6381f0a`, run 49147387885; independent AI source comparison completed |
| L5 | `convex-integration-step`, line 448 | One successor with deficit rate 1−1/(128d) and weighted increment at most 3 sqrt(D), with the same datum and ceiling. | `IsSubsolution.exists_perturbation_step` invokes the actual smoothing and local-oscillation witnesses, including the zero-deficit branch. | CLOSED at `f717bdf1`, run 49160854068; E128/E130; independent AI source review |

### Quantitative conclusions retained verbatim in meaning

**L3:** `(a)` `w=v` on `[0,a]`; `(b)` `w,W` continuous on `(a,∞)×Tᵈ`;
`(c)` `W−w⊗w` positive definite there; `(d)` `(1/2)∫ tr W=E[u₀]` for all
`t>a`; `(e)` `‖w−v‖ₑ ≤ √D(v)`; `(f)` `|D(w)−D(v)| ≤ D(v)/(256d)`;
`(g)` `∫_I e⁻ᵗ(E[u₀]−E[w(t)])dt ≥ D(v)/2`.

**L4:** `∂ₜz+div Z=0`, `div z=0`, `∫ tr Z=0`; strict positivity of
`W+Z−(w+z)⊗(w+z)` throughout the closed cylinder;
`‖z‖ₑ² ≥ (1/(32d))∫ e⁻ᵗ tr R`; and
`|∫ e⁻ᵗ w·z| ≤ ‖z‖ₑ²/8`. All conclusions concern the same `(z,Z)`.

## Proof steps and additional claims

These entries prevent a small algebraic check, an abstract conditional theorem,
or a literature citation from being mistaken for completion of an analytical step.

| ID | Source passage | Formal obligation | Status |
|---|---|---|---|
| P1 | L1 proof | Actual Fourier/Leray Galerkin ODE, global energy, common weakly continuous velocity and measurable singular-moment limit, PSD defect and full original-test equation. Symmetric cofinal frequency boxes replace spherical truncation and retain zero mode. | CLOSED with L1 |
| P3a | L3, continuation and convex combination | Activation, actual restart, original-prefix splice, convex defect and uniform tail slack are checked. SmoothingPreparation chooses the common blend and scale. | CLOSED within L3 at the 1214-target gate |
| P3b | L3, variable-scale convolution | Full-lattice kernels regularize actual L2 velocity and singular moments. The actual correction and isotropic shift are defined. Genuine pairing/Fubini and transformed tests yield the original distributional equation and exact activation trace. | CLOSED within L3 at the 1214-target gate |
| P3c | L3, estimates | Weighted strong convergence follows from the integrated Jensen bound, weak cross pairing and polarization. This replaces the source pointwise time-differentiation route; separate pointwise-a.e. strong convergence is not exported. Common scale/interval give exact L3 bounds. | CLOSED within L3 at the 1214-target gate |
| P4a | L4 Step A | Actual eigenpair construction, rank-one cancellation, half-bound and trace estimate are proved. Maximality is used internally, not exposed as a witness conclusion; see G4. | CHECKED for its role in the CLOSED L4 |
| P4b | L4 Step B | One finite tagged partition gives the exact quarter-amplitude margin and half-trace estimate on each whole closed cell before frequency. Compactness replaces the source explicit matrix-norm modulus. | CHECKED/CLOSED within L4 |
| P4c | L4 Step C and start of D | Unit perpendicular directions, actual smooth localized potentials and stresses, same-cell half-mass cutoffs, torus gluing, finite assembly, both PDE identities and zero integrated trace. | CHECKED/CLOSED within L4 |
| P4d | L4 Step D | Actual-wave uniform remainders, oscillatory energy/cross limits, finite mass sum and one common frequency yield strict positivity and exact assembled constants. | CHECKED/CLOSED within L4 |
| P5 | L5 proof | Actual smoothing and actual localized perturbation give the same successor with original datum and ceiling. Signed-density positivity and the original equation precede exact contraction/increment arithmetic. Zero deficit is explicit. | CLOSED within L5 at the 1214-target gate |
| P6 | Final proof of T1 | SubsolutionSequence constructs the actual recursion from the Galerkin state and true L5 successor. AdmissibleExistence discharges the step internally; the same weighted limit gives the actual representative, initial trace and all-time energy. U3 passes zero deficit to the same representative. | CLOSED within T1/U3 at the 1214-target gate |
| U1 | Introduction, weak–strong uniqueness discussion | Nonuniqueness of admissible solutions for given data is equivalent to existence of a positive-deficit subsolution. The manuscript states this without a proof. | CLOSED under recorded conventions: both directions checked at f27a1d58, run 49169305950, 1231-target gate (E134–E145). |
| U2 | Introduction, limitations | Extension to `ℝᵈ` with modifications. No whole-space theorem or proof is supplied. | OPEN; torus development does not establish this claim |
| U3 | Introduction, limitations | The constructed solution has equality to initial energy almost everywhere. | CLOSED `exists_admissible_weak_euler_solution_energy_eq_ae` at `f717bdf1`, run 49160854068; no all-time equality or two-time monotonicity |
| U4 | Introduction, weak–strong uniqueness discussion | A global smooth solution leaves the construction inactive; there is no conflict with uniqueness. | OPEN; requires the relevant uniqueness/zero-deficit argument |

### Actual helper declarations

The remaining module-local records are chronological. Their descriptions of
obligations still open at the time are historical; the principal inventory
above and the latest verification checkpoint give current coverage. Later
closures do not change what an individual intermediate theorem assumes.


Module: `AdmissibleEuler/MatrixPerturbation.lean`. Every name in this table has
namespace prefix `AdmissibleEuler.MatrixPerturbation.`. All seventeen declarations
are **CHECKED** at code commit
[`c69a214514caa1ef1a8b9d3e77249b2029e0c374`](https://github.com/demmeljosef9/admissible-euler-lean/commit/c69a214514caa1ef1a8b9d3e77249b2029e0c374),
verified by [Mac Actions run 48804166950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48804166950).
The run compiled the library and Solution and explicitly audited all twenty
named declarations: these seventeen helpers and the three wrappers below.
Each transitive axiom array contains only `propext`, `Classical.choice` and
`Quot.sound`. Challenge compiled separately with its three expected statement
holes; those holes are excluded from proof-completion claims. Source comparison
is recorded here, and runtime evidence is in [VERIFICATION.md](VERIFICATION.md).

This verifies the complete seventeen-helper snapshot, including the two
existential declarations. It does not assert that the separate Linux
Comparator/independent-kernel preflight passed. The proof chooses a finite
maximal eigenvalue internally; the
exported package records a unit eigenpair and the numerical trace bound, not a
maximality certificate. No localized PDE perturbation is constructed.

| Declaration | Exact coverage / source relationship |
|---|---|
| `outer_self_symmetric` | Symmetry of `n⊗n`; auxiliary identity underlying the stress construction. |
| `symmPart_symmetric` | Symmetry of `(A+Aᵀ)/2`; direct expansion of the source convention. |
| `momentIncrement_symmetric` | Symmetry of the actual `2r(n⊗w)_sym` from `eq:barzdef`. |
| `reynoldsStress_perturbation` | The equality `reynoldscorr`, with the generalization recorded in G1. |
| `reynoldsStress_frozen_perturbation` | The equality portion of `eq:reynoldsboundbelow`, after cancelling the added/subtracted frozen stress. The lower bound is not covered; see G2. |
| `trace_outer` | `tr(a⊗b)=a·b`, using ordinary matrix trace and finite sums. |
| `trace_outer_self` | `tr(n⊗n)=∑ᵢ nᵢ²`; an explicit coordinate consequence of the preceding identity. |
| `trace_reynoldsStress_perturbation` | Added helper consequence of `reynoldscorr`: trace changes by `−r²(n·n)`. |
| `trace_reynoldsStress_perturbation_unit` | The same trace identity when `n·n=1`, giving exact change `−r²`. This hypothesis does not assert existence of a unit eigenvector. |
| `outer_self_mulVec` | `(n⊗n)x=(n·x)n`, for a finite index type; identifies the actual rank-one action. |
| `quadratic_outer_self` | `x·((n⊗n)x)=(n·x)²`; identifies its quadratic form without using a function-space norm. |
| `eigenvector_quadratic_le` | From `R.PosSemidef`, `n·n=1` and `Rn=λn`, derive `λ(n·x)² ≤ x·Rx` for every `x`. The domination estimate is a conclusion, not an assumed hypothesis. |
| `rankOne_sub_half_quadratic` | Under the same assumptions and `r² ≤ λ/2`, derive `(1/2)x·Rx ≤ x·((R−r²n⊗n)x)` for every `x`. This is the source's quadratic-form half-bound, generalized to semidefinite `R` and any supplied unit eigenvector. |
| `rankOne_sub_posDef` | With `R.PosDef`, the supplied unit eigenvector and `r² ≤ λ/2`, prove `(R−r²n⊗n).PosDef`. |
| `reynoldsStress_perturbation_posDef` | Apply that result to the actual `R=W−w⊗w` and the actual increments from `eq:barzdef`, using `reynoldsStress_perturbation`. |
| `exists_unit_eigenvector_trace_le` | For finite nonempty `ι` and `R.PosDef`, obtain one `n,λ` satisfying `n·n=1`, `Rn=λn`, `0<λ` and `tr R / card ι ≤ λ`. No eigendirection or trace bound is assumed. The proof chooses a maximum of the finite eigenvalue list. |
| `exists_reynoldsStress_perturbation_posDef` | For finite nonempty `ι` and actual `R=W−w⊗w` positive definite, obtain the same unit eigenpair and trace bound, followed by `∀ r, r²≤λ/2 →` positive definiteness of the actual perturbed stress. The witnesses precede the amplitude quantifier. |

The corresponding `Solution.lean` exports are
`AdmissibleEuler.stress_cancellation`,
`AdmissibleEuler.rank_one_perturbation_posDef`, and
`AdmissibleEuler.exists_positive_stress_perturbation`. They expose the expanded
cancellation formula, the conditional rank-one update, and the constructed
unit eigenpair with its trace bound and all allowed-amplitude positivity.
Their assumptions match the actual helpers above. All three wrappers are
**CHECKED** in the same commit and run, including their transitive axiom arrays.
They add no further mathematical coverage; none is the main Euler theorem.

### Earlier checked foundation continuation

The following continuation additions and their five wrappers are **CHECKED** at `aecf9b172c1ec5abd7a02b9c51bda975f17c4da2`, run 48886599137. The earlier checked
commit above does not contain or certify them. They add thirty-nine helper
theorems, one probability instance and five Solution exports: forty-five new
audit entries, for sixty-five in total. The complete candidate has fifty-six
helper theorems, eight exports and one instance. No numbered result is closed.

`AdmissibleEuler/TorusEnergy.lean` defines `AdmissibleEuler.SpatialVector`,
`Torus`, `torusVolume`, `VelocityL2` and `kineticEnergy`. Its six theorem names
below and the instance have namespace prefix `AdmissibleEuler.`. They hold for
all `d : ℕ`, with no solenoidality, zero-mean or extra integrability hypothesis.

| Declaration | Exact CHECKED coverage |
|---|---|
| `torusVolume_univ` | The actual product of unit-period circle volumes has mass one. |
| `torusVolume_isProbabilityMeasure` (instance) | Registers that proved normalization as the probability-measure structure. |
| `velocity_integrable_norm_sq` | For actual `VelocityL2 d`, the squared Euclidean norm of its representative is integrable. |
| `kineticEnergy_eq_integral` | Half the Hilbert norm squared equals the paper's spatial energy integral. |
| `kineticEnergy_eq_integral_sum_sq` | The same integral equals half the integral of `∑ᵢ uᵢ²`. |
| `kineticEnergy_nonneg` | Nonnegativity of actual torus kinetic energy. |
| `kineticEnergy_eq_zero_iff` | Energy vanishes exactly for the zero `L²` equivalence class; no claim about every representative pointwise. |

`AdmissibleEuler/TorusDerivative.lean` defines the additive quotient map
`torusProjection`, the coordinate `[0,1)` lift `torusRepresentative`, and
`spatialDerivative`. The latter differentiates the lifted function first, then
evaluates that derivative at a representative; the representative is never
differentiated. Its seven theorem names have prefix `AdmissibleEuler.`.

| Declaration | Exact CHECKED coverage |
|---|---|
| `torusProjection_apply` | The projection is the standard coordinatewise map from actual Euclidean space to `AddCircle 1`. |
| `torusProjection_representative` | Projecting the chosen representative returns the original torus point. |
| `torusProjection_surjective` | Every point of the actual product torus has a Euclidean lift, for every `d : ℕ`. |
| `fderiv_eq_of_translate_eq` | For real normed vector spaces, invariance of any function under translation by `c` implies invariance of its total `fderiv`; no differentiability hypothesis or conclusion. |
| `liftedFDeriv_eq_of_projection_eq` | The total `fderiv` of any actual torus lift has the same value at two points with the same projection. |
| `spatialDerivative_projection` | Pulling the descended derivative back along the quotient map gives the total derivative of the lift at any chosen point. |
| `spatialDerivative_hasFDerivAt` | If the actual Euclidean lift is `ContDiff ℝ ∞`, the descended value is its genuine Fréchet derivative at every lift. The target may be any real normed vector space. |

The last theorem supplies differentiability, unlike the total-`fderiv`
identities. Descended continuity and bounds are proved in `TorusRegularity`
below; measurability and the full test class/equivalence remain OPEN.

`AdmissibleEuler/TorusRegularity.lean` has seven theorems with namespace prefix
`AdmissibleEuler.`. Smoothness refers to the actual Euclidean lift; continuity
and bounds are conclusions. The target may be any real normed vector space,
and the dimension may be any `d : ℕ`.

| Declaration | Exact CHECKED coverage |
|---|---|
| `torusProjection_isOpenQuotientMap` | The actual Euclidean-to-torus projection is an open quotient map. |
| `spaceTimeProjection_isOpenQuotientMap` | The projection with an unchanged real time coordinate is also an open quotient map. |
| `continuous_of_contDiff_torusLift` | A `ContDiff ℝ ∞` lift gives a continuous actual torus function. |
| `spatialDerivative_continuous` | The descended derivative is continuous into the continuous-linear-map space with its operator norm. |
| `spatialDerivative_norm_bounded` | A single finite real constant bounds the spatial derivative norm over the whole torus. |
| `spatialDerivative_joint_continuous` | Joint smoothness of the actual space-time lift gives joint continuity of the spatial derivative; no separate slice-regularity assumption. |
| `spatialDerivative_norm_bounded_on_Icc` | For every real `T`, one constant bounds the operator norm for all `(t,y) ∈ [0,T]×Tᵈ`, including endpoints. If `T<0` the interval is empty. |

No measurability theorem, time derivative, complete test class or weak-form
integrability theorem is asserted by this module.

`AdmissibleEuler/PerpendicularDirection.lean` exposes `antisymmOuter n k :=
(1/2) • (n⊗k−k⊗n)`. Its six theorems have namespace prefix
`AdmissibleEuler.PerpendicularDirection.`.

| Declaration | Exact CHECKED coverage |
|---|---|
| `exists_unit_perpendicular` | For `1<d` and `n·n=1`, obtain one `k` with `k·k=1` and `n·k=0`. |
| `antisymmOuter_transpose` | `Aᵀ=−A` for the actual matrix above, without a finite-index assumption. |
| `outer_mulVec` | For finite indices, `(a⊗b)x=(b·x)a`. |
| `antisymmOuter_mulVec` | `Ax=(1/2)((k·x)n−(n·x)k)` for finite indices. |
| `antisymmOuter_mulVec_right` | From `k·k=1` and `n·k=0`, derive `Ak=n/2`. |
| `antisymmOuter_mulVec_left` | From `n·n=1` and `n·k=0`, derive `An=−k/2`. |

`AdmissibleEuler/AllTimeBound.lean` has four theorems in
`AdmissibleEuler.AllTimeBound.`. Its energy results hold in any real inner
product space, without a completeness hypothesis.

| Declaration | Exact CHECKED coverage |
|---|---|
| `le_of_ae_le_of_lowerSemicontinuousOn_Ici` | For a real function lower semicontinuous on `Ici a`, a bound a.e. for actual `volume.restrict (Ici a)` holds at every point of that half-line, including `a`. |
| `energy_lowerSemicontinuousOn_of_pairings` | Continuity of all pairings on an arbitrary set implies lower semicontinuity there of half the squared norm. |
| `pairings_continuousOn_of_weak_continuousOn` | Continuity into actual `WeakSpace` implies continuous Hilbert pairings. No converse or identification of the future solenoidal space is claimed. |
| `energy_le_of_ae_le_of_weak_continuousOn_Ici` | Weak continuity on `Ici 0` plus an a.e. half-squared-norm bound implies that bound at every `t≥0`, including zero. Lower semicontinuity is derived, not assumed in this final theorem. |

`AdmissibleEuler/EnergyBound.lean` specializes these results to the actual
`VelocityL2 d`. Both theorems have prefix `AdmissibleEuler.` and assume a path
`u : ℝ → VelocityL2 d`, continuity into `WeakSpace` on `Ici 0`, and
`kineticEnergy (u t) ≤ C` a.e. for restricted Lebesgue measure:

| Declaration | Exact CHECKED coverage |
|---|---|
| `kineticEnergy_le_of_ae_le_of_weak_continuousOn` | Concludes the actual `kineticEnergy` bound for every nonnegative time. |
| `kineticEnergy_integral_le_of_ae_le_of_weak_continuousOn` | Expresses the same conclusion as `(1/2)∫Tᵈ |u(t,x)|² dx ≤ C`, using the actual spatial-energy identity. The a.e. bound remains an explicit hypothesis. |

`AdmissibleEuler/MeasureEnergy.lean` defines `MatrixSignedMeasure d` as the
actual matrix of `SignedMeasure (Torus d)` entries, `IsPosSemidefMeasure` by
PSD mass on every measurable set, and `velocityMoment` entrywise by
`(torusVolume d).withDensityᵥ (fun x => u x i * u x j)`.
Its seven theorem names have prefix `AdmissibleEuler.`.

| Declaration | Exact CHECKED coverage |
|---|---|
| `velocity_component_memLp` | Each coordinate of an actual Euclidean-valued `L²` velocity is square-integrable. |
| `velocity_component_mul_integrable` | Every coordinate product `uᵢuⱼ`, including off-diagonal ones, is genuinely integrable. |
| `velocityMoment_apply` | On every measurable set, each signed-measure entry equals the set integral of its actual tensor density. |
| `velocityMoment_eq_withDensity_of_aeEq` | Any a.e.-equal spatial representative defines the same tensor signed measure. |
| `velocityMoment_trace_apply` | On every measurable set, the sum of diagonal masses equals the integral of the squared Euclidean norm. |
| `kineticEnergy_le_of_posSemidef_defect` | For actual `u,V`, setwise PSD of `V−velocityMoment u` and `(1/2)∑ᵢ Vᵢᵢ(Tᵈ)≤E` imply `kineticEnergy u≤E`. The energy bound is derived, not assumed. |
| `kineticEnergy_le_all_times_of_measure_defect` | For one path `u` and one family `V`, ambient weak continuity on `Ici 0`, a.e. PSD defect and a.e. trace bound imply the actual energy bound for every nonnegative time, including zero. The two a.e. hypotheses use the same restricted Lebesgue measure. |

The time theorem retains singular moments and uses the exact finite-sum trace
formula in D2(iii). It needs no PDE or weak-measurability hypothesis on `V`
for this energy implication. The actual D2 and solenoidal-space specialization
is now supplied by `IsSubsolution.kineticEnergy_le`, checked in the 287-target
snapshot; L2 is CLOSED under the recorded source conventions.

The five new `Solution.lean` exports, all **CHECKED**, are
`AdmissibleEuler.euclidean_torus_energy_formula`,
`AdmissibleEuler.unit_perpendicular_exists`,
`AdmissibleEuler.weak_energy_bound_all_times`,
`AdmissibleEuler.torus_lift_derivative_independent`, and
`AdmissibleEuler.measure_defect_energy_bound_all_times`. The first three expose the
actual Euclidean-valued torus `L²` energy identity, the perpendicular choice,
and the generic real-inner-product-space time-extension theorem. The time-bound
wrapper does not itself define a PDE subsolution or supply its a.e. bound.
The fourth exposes fiber independence of the total derivative using the explicit
standard quotient map, without project-specific definitions in its statement;
it does not assert differentiability without a regularity hypothesis.
The fifth expands the signed measures, actual tensor density, setwise PSD,
trace bound and actual `L²` space into standard objects, with conclusion
`(1/2)‖u(t)‖²≤E` for every `t≥0`. It does not import an undefined subsolution
predicate into the Challenge.

### Test and solenoidal-space continuation (CHECKED)

The 28 added targets passed the complete 93-target build and audit at
`f746560d89fe9e8b33effe05ac411ebe9d5c1401`, run 48887589071. Every statement uses the actual torus, Euclidean
L² classes, derivatives and integrals. These are definition and well-posedness
dependencies of D1; they do not prove an Euler solution exists.

| Module / declarations | Exact coverage |
|---|---|
| `SmoothTests`: `IsSmoothSpaceTime.contDiff_space`, `.contDiff_time`, `.continuous`, `.norm_bounded_on_Icc` | Joint smoothness supplies slice smoothness, descended continuity and compact-cylinder bounds. |
| `timeDerivative_hasDerivAt`, `timeDerivative_joint_continuous`, `timeDerivative_norm_bounded_on_Icc` | Genuine time derivative including zero, joint continuity and derived compact bounds. |
| `spatialDerivative_const`, `HasUpperTimeCutoff.spatialDerivative`, `.timeDerivative`, `spatialDivergence_const` | Constant spatial fields have zero derivative/divergence. Spatial cutoff is unchanged; time derivative cutoff is increased by one. |
| `bumpVectorTest_isDivergenceFreeTest`, `bumpVectorTest_initial` | Genuine smooth divergence-free compact-time test taking arbitrary prescribed constant vector at zero. |
| `SpatialIntegrals`: `continuousField_memLp`, `continuousFieldL2_coeFn_ae` | Actual continuous-field embedding in L² with the original field as an a.e. representative. |
| `velocity_inner_continuous_integrable`, `inner_continuousFieldL2_eq_integral`, `velocity_inner_operator_integrable` | Genuine linear and quadratic spatial integrability; exact Hilbert/integral identity. Compactness derives the quadratic operator bound. |
| `velocity_inner_continuous_of_aeEq`, `velocity_inner_operator_of_aeEq` | Integrability and integral values are unchanged under any a.e.-equal velocity representative. |
| `Solenoidal`: `scalarTestGradient_inner`, `scalarTestGradient_continuous`, `divergenceTest_integrable`, `divergenceTestFunctional_apply` | Euclidean Riesz gradient, its continuity, and actual continuous linear distributional-divergence functional with proved integral formula. |
| `mem_solenoidalSubspace_iff`, `solenoidalSubspace_isClosed`, instance `solenoidalL2_completeSpace`, `solenoidal_weak_continuousOn_inclusion` | Kernel membership iff vanishing test integrals; closed Hilbert subspace and genuine continuous weak inclusion. |


## Difference and proof-expansion record

Record mathematical and representational differences, not routine tactic edits.
At this initial stage, no source correction or accepted weakening has been made.
Entries below describe implemented translations and the remaining proof-expansion
obligations. CHECKED refers to the exact commit and run recorded above; it does
not close analytical obligations or enlarge the stated source coverage.

| ID | Source / Lean location | Difference and mathematical effect | Justification and verification |
|---|---|---|---|
| R1 | P4a / `AdmissibleEuler/MatrixPerturbation.lean` | Coordinate vectors use `ι → ℝ`, outer products use `Matrix.vecMulVec`, symmetry uses transpose, and finite dot products use `dotProduct`. These are the source's coordinate formulas, with no analytic norm claim. | Actual definition bodies and the specialization `ι := Fin d` compared statically. Trace, matrix-vector action and quadratic-form helpers require a finite index type; entrywise identities do not. Corresponding declarations CHECKED in the recorded snapshot. |
| G1 | Equation `reynoldscorr` / `AdmissibleEuler.MatrixPerturbation.reynoldsStress_perturbation` | The identity is stated for arbitrary index type and arbitrary `W`, without source positivity/symmetry hypotheses or `d>1`. This is a stronger helper; specialization recovers the source identity (`L ⇒ P`). | Entrywise polynomial expansion agrees with the equality. Source comparison passed; declaration and axioms CHECKED. Neither the whole Step A nor L4 is thereby proved. |
| G2 | Equality in `eq:reynoldsboundbelow` / `reynoldsStress_frozen_perturbation` in the same namespace | Cancel the source's separately added/subtracted frozen stress and use `R−r²n⊗n+2r((wBar−w)⊗n)_sym`. Adding/subtracting that same frozen stress recovers the source equality. The source's inequality remains entirely open. | Both directions for the algebraic reformulation follow by matrix addition/cancellation; actual entrywise formula compared statically. This equality assumes or proves no positivity/closeness estimate. Declaration and axioms CHECKED. |
| G3 | P4a half-bound and strict positivity / `rankOne_sub_half_quadratic`, `rankOne_sub_posDef`, `reynoldsStress_perturbation_posDef` | Make the paper's already chosen unit eigenvector and eigenvalue explicit hypotheses. The half-bound also holds for semidefinite `R` and any eigendirection, not just a maximal one. Specializing to the source's positive definite matrix and maximal pair recovers these source conclusions (`L ⇒ P` for this conditional step). This is not an existence theorem for that pair or the whole Step A. | The assumptions `n·n=1`, `Rn=λn`, `r²≤λ/2` were inspected. The quadratic domination estimate is derived by `eigenvector_quadratic_le`, not assumed. Real Hermitian matrices give the source symmetry; the pointwise quadratic inequality states the source matrix order. Source comparison passed; declarations and axioms CHECKED. |
| G4 | P4a's eigenvector choice and L4 Step D's `λmax ≥ tr R/d` / the two `exists_…` helpers above | The implementation chooses a maximal eigenvalue, but the public interface exposes only the resulting unit eigenpair, its positive eigenvalue and `tr R/card ι ≤ λ`. The source's maximal-eigenpair package implies this exposed numerical package; the reverse implication for maximality of the witness is not claimed. This is a reduced helper interface, not a weakening of the target local-oscillation lemma. Finite nonempty `ι` also permits dimension one; specialize to `Fin d` for the paper. | Exact hypotheses are `[Fintype ι]`, `[Nonempty ι]` and `R.PosDef` (or positivity of the actual Reynolds stress). The assembled theorem keeps one pair before `∀ r`; unit length, eigenvector equation, positivity, trace bound and all admissible-amplitude conclusions refer to it. Source comparison passed; declarations and axioms CHECKED. |
| E1 | P4a / the symmetry and trace helpers listed above | Expand implicit symmetry/trace calculations into named lemmas; add the explicit general and unit-direction trace reductions as helper consequences of the same identity. | Same algebraic argument. Finite-index assumptions and the unit hypothesis were inspected. No additional substantive paper theorem is claimed. Declarations and axioms CHECKED. |
| E2 | P1, P3b, P3c, P6 / no Lean declarations yet | Expand compactness, measure convolution, time differentiation and representative-selection steps compressed in the paper. These are formalization obligations, not findings that the paper is wrong. | Exact theorem choices and any replacement arguments must be recorded when implemented. No unproved analytical premise may close T1. |
| E3 | P4a's one-sentence positivity argument / `outer_self_mulVec`, `quadratic_outer_self`, `eigenvector_quadratic_le` | Expand the argument by testing positivity on `x−(n·x)n`, using the actual symmetry and eigenvector identity, and then subtracting the rank-one quadratic form. This supplies a direct proof of the half-bound without first constructing a whole eigenbasis. | Mathematical derivation reviewed against the source. All finite-index, symmetry, unit and eigenvector assumptions are visible. No positivity premise equivalent to the desired conclusion is introduced. Declarations and axioms CHECKED. |
| E4 | P4a's spectral selection and Step D's trace estimate / `exists_unit_eigenvector_trace_le` | Use mathlib's Hermitian orthonormal eigenbasis, `Finite.exists_max` on its eigenvalues, `trace_eq_sum_eigenvalues`, and positivity of the eigenvalues. The finite sum is bounded by `card ι` times the selected value; divide by the positive cardinality. Convert the chosen Euclidean basis vector to coordinates and prove its unit dot product. | This expands the paper's finite-dimensional spectral argument. No maximal-eigenvalue or trace-bound hypothesis is added. The same chosen pair is passed to the positivity theorem. Source comparison passed; declarations and axioms CHECKED. |
| R2 | Domain and energy preceding D1 / `TorusEnergy.lean` | Represent the source torus by the actual product `Fin d → AddCircle 1`, with normalized product volume; velocity classes are `Lp (EuclideanSpace ℝ (Fin d)) 2 μ`. Define energy by half its Hilbert norm squared and supply equality with the integral, including genuine integrability and the coordinate formula. These are representation bridges, not added data assumptions. | Six theorem statements and the probability instance inspected; all CHECKED at `aecf9b17`. The `L²` class interpretation and absence of a solenoidality assumption are explicit. Fundamental-cube identification and the source space `H` remain OPEN. |
| R3 | Time domain in L2 / `AllTimeBound.lean`, `EnergyBound.lean` | Helpers use functions on `ℝ` restricted by hypotheses and conclusions to `Ici 0` (or `Ici a`), with actual restricted Lebesgue measure. Negative-time values are unconstrained. Restriction/extension gives the intended half-line interpretation; a future `Time` subtype adapter remains OPEN. | Exact time measures and endpoint quantifiers inspected. Every-time conclusions include zero. Actual torus-energy adapters use the same path and a.e. bound; all CHECKED. |
| G5 | L2 time-extension / `AllTimeBound`, `EnergyBound` | Generalize to any real inner product space, without completeness. The actual H and integral-energy bridges are now supplied by `IsSubsolution.kineticEnergy_le`, so specialization recovers L2 (`L ⇒ P`). The a.e. bound is derived from the genuine measure defect and trace ceiling. | Uses lower semicontinuity through scalar pairings and a relative-neighborhood contradiction instead of the source sequence/liminf argument. The same every-time conclusion, including zero, is CHECKED; no temporal hypothesis is strengthened. |
| G6 | P4c's antisymmetric matrix / `PerpendicularDirection.lean` | The matrix identities are exposed for arbitrary indices, requiring finiteness for matrix-vector action. The choice theorem retains the source hypotheses `1<d` and `n·n=1`. Specializing the identities to the chosen `n,k` recovers the source normalization (`L ⇒ P` for these identities). | `A=(n⊗k−k⊗n)/2` agrees with the source antisymmetric part, with `Ak=n/2` and `An=−k/2` under the exact listed unit/orthogonality assumptions. No differential or localization assertion is included. All CHECKED. |
| E5 | P4c's choice of perpendicular direction / `exists_unit_perpendicular` | Expand the source's choice by extending the given unit vector to an orthonormal basis of actual Euclidean space and choosing another basis vector. Convert its inner-product identities to coordinate dot products. | Uses the same dimension range and returns one actual unit perpendicular direction. This is a proof expansion; no additional geometric assumption is introduced. CHECKED at `aecf9b17`. |
| E6 | L2's sequence/liminf argument / `AllTimeBound.lean` | Replace the sequence proof with a lower-semicontinuity neighborhood contradiction: any violation forces a violation on a positive-measure interval immediately to its right, including at the initial endpoint. Derive energy lower semicontinuity from continuous pairings by the supporting affine functional and `‖u(t)−u(r)‖²≥0`. | Same all-time conclusion with the source weak-continuity mechanism. The proof does not discard the endpoint or require norm continuity. All four abstract statements and both actual-energy adapters inspected; CHECKED at `aecf9b17`. |
| R4 | Spatial test derivatives in D1 / `TorusDerivative.lean` | Define the actual quotient map and a coordinate `[0,1)` representative; differentiate the Euclidean lift and evaluate the result at that representative. Fiber independence makes the descended value independent of this choice. Under `ContDiff ℝ ∞`, `HasFDerivAt` supplies the source's genuine spatial derivative (`L ⇒ P` for this definition step under the proposed smooth-lift convention). | Three definition bodies and seven statements inspected; all CHECKED. The representative is never differentiated, and no continuity at its seams is assumed. The total-`fderiv` identities alone assert no differentiability. `TorusRegularity` proves descended continuity/bounds; measurability and full test-class equivalence remain OPEN. |
| E7 | Well-definedness of the spatial derivative implicit in D1 / `fderiv_eq_of_translate_eq`, `liftedFDeriv_eq_of_projection_eq` | For equal projections of `x,y`, translate the lift by the kernel element `y−x`. Additivity proves invariance of the lifted function; the translation rule for total `fderiv` proves equality of derivative values. Surjectivity then gives the pullback identity. Apply actual smoothness separately to obtain `HasFDerivAt`. | This expands the quotient-definition argument without requiring a separately proved integer-lattice characterization or differentiating a discontinuous representative. The general identities also hold for nonsmooth functions, while only the smooth theorem establishes a genuine derivative. CHECKED at `aecf9b17`; the separate regularity descent is recorded in E9, and no PDE assertion is included. |
| R5 | D2(ii)-(iii), equation `energy-ae` / `MeasureEnergy.lean` | Use a finite matrix of genuine signed measures, with PSD defined by all measurable-set mass matrices. Only `u⊗u dx` is represented by densities; `V` may have singular parts. The trace bound is exactly the source's explicit `(1/2)∑ᵢ Vᵢᵢ(Tᵈ)≤E`. | Product integrability, density evaluation on all measurable sets, representative independence and the trace-integral bridge are supplied as CHECKED proofs. Thus neither the total density constructor nor a vacuous integral replaces the required analysis. Full D2 time measurability/test pairings remain OPEN. |
| G7 | L2 energy implication / `kineticEnergy_le_all_times_of_measure_defect` | Proved for ambient L² paths and signed moments with weak continuity, a.e. PSD defect and a.e. trace bound. Unused PDE, initial-data and weak-measurability premises are omitted in the helper, and all natural dimensions are allowed. The actual D2/H specialization is supplied and CHECKED, so the generalized result implies the paper lemma for d>1. | The two a.e. sets are intersected before the spatial estimate, and all-time validity includes zero. Source definitions and proof comparison reviewed independently; L2 is CLOSED at the 287-target checkpoint. |
| E8 | L2's spatial trace estimate / `velocity_component_memLp`, `velocity_component_mul_integrable`, `velocityMoment_trace_apply`, `kineticEnergy_le_of_posSemidef_defect` | Expand the one-line measure argument: pair with Euclidean basis vectors to obtain coordinate `L²`; apply the `L²×L²` integrability bound; evaluate density measures; exchange a finite sum and an integrable set integral; use nonnegative trace of the defect mass on the whole torus. | Same spatial inequality with actual measures and the Euclidean energy. This supplies rather than assumes the missing a.e. energy step in the earlier adapters. All seven module statements inspected and independently reviewed; CHECKED at `aecf9b17`. |
| E9 | Continuity and compact bounds implicit for smooth tests in D1 / `TorusRegularity.lean` | Prove the spatial and space-time projections are open quotient maps, then descend continuity of the lifted function and its spatial derivative. Compactness of the torus and `[0,T]×Tᵈ` supplies uniform operator-norm bounds. The Euclidean-to-coordinate homeomorphism is used only for topology, without changing the energy norm. | Smoothness of the actual lift is the premise; continuity and bounds are derived, without continuity of the chosen representative or separate slice regularity. These are source-compatible definition/proof expansions under the pending test-class convention. Seven statements inspected; all CHECKED. Time differentiation and spatial integrability now have CHECKED implementations below; time integrability remains OPEN. |


| R6 | Smooth tests in D1 / `SmoothTests.lean` | Use actual functions on real time and the quotient torus whose joint Euclidean lift is `ContDiff ℝ ∞`, with an upper time cutoff. Divergence zero is required only for nonnegative times. This is the smooth-extension interpretation of the source half-line tests; equivalence with another one-sided/manifold convention remains OPEN. | No vanishing near zero is imposed; a genuine bump test has arbitrary constant initial value. Thirteen theorem helpers are CHECKED. The same test and actual derivatives are used throughout. |
| E10 | Test differentiation and support in D1 / `SmoothTests.lean` | Derive time-slice smoothness, actual `HasDerivAt`, descended joint continuity and compact bounds. The spatial derivative uses the same upper cutoff; the time derivative uses `T+1`, a proof convenience on an open zero region. | Bounds are conclusions, not added test assumptions. Increasing the derivative cutoff does not restrict the test class. The support identity for total `deriv` is general; the separate smoothness theorem proves actual differentiability. CHECKED at `f746560d`. |
| E11 | Spatial integrability implicit in D1 / `SpatialIntegrals.lean` | Embed each continuous field by actual `ContinuousMap.toLp`. Identify the linear spatial integral with its Hilbert pairing. Derive a compact operator bound and dominate the quadratic term by a constant times `‖u‖²`; prove integrability and representative independence. | These proofs expand the paper's well-definedness argument for every L² velocity. They assume no separate integrability, solenoidality, zero mean or dimension bound. No time-integrability or Euler assertion follows yet. Seven helpers are CHECKED. |
| R7 | Source space H preceding D1 / `Solenoidal.lean` | Define the Euclidean Riesz gradient of each smooth scalar test and its negative continuous L² pairing. Define H as the intersection of all functional kernels; prove equivalence with vanishing actual gradient integrals, closedness and completeness. | The minus sign is the distributional-divergence convention and does not change the kernel. No zero-mean or extra velocity regularity is added. Under the smooth-lift scalar-test convention, kernel membership is equivalent to the paper's distributional condition; manifold-test equivalence remains OPEN. Seven theorems and completeness instance are CHECKED. |
| E12 | Weak topology of H in D1/L2 / `solenoidalWeakInclusion` | Apply `WeakSpace.map` to the actual continuous linear subtype inclusion. This gives weak continuity in ambient L² from weak continuity in H on the same set. | This proves the direction needed to apply the checked measure-energy implication. The converse is not asserted here. No norm-continuity assumption is introduced. CHECKED at `f746560d`. |

| E13 | Local bounds and measurability implicit in D1 / `WeakPath.lean` | Derive norm bounds on compact time sets by Banach–Steinhaus applied to Hilbert pairings. Derive strong measurability in a second-countable norm topology from lower-semicontinuous squared distances and a basis of open balls, then pass from the time subtype to restricted measures. | No norm continuity of the path is assumed. The abstract space assumptions are discharged for the actual velocity spaces in E14. Six helpers are CHECKED. |
| E14 | Weak topology and separability of H / `SolenoidalTopology.lean` | Use actual orthogonal projection to prove equivalence of weak continuity in H and ambient L². Derive norm-topology second countability of L² from the actual finite countably generated torus measure and finite-dimensional target; H inherits it. | The same path and time set occur on both sides. No separability assumption is imposed on the paper's data. Two theorems and two instances are CHECKED. |
| E15 | Quadratic time integral in D1 / `QuadraticForm.lean` | Build continuous operator-field multiplication using actual L∞×L²→L² Hölder multiplication. Identify the spatial integral with its genuine Hilbert pairing; prove joint norm continuity and the bound `|Q(A,u)|≤‖A‖∞‖u‖²`. Use these to obtain time integrability from a measurable, locally norm-bounded path, with cutoff extension to the half-line. | The raw-field currying bridge derives uniform-norm path continuity from joint test-field continuity. Weak continuity of the quadratic functional is not asserted. Inputs are supplied by E13–E14 and smooth tests in the eventual specialization. Ten helpers are CHECKED. |
| R8 | Finite matrix-measure testing in D2 / `MeasurePairing.lean` | Use genuine vector-measure integration of continuous scalar tests against signed entries. Prove variation finiteness and integrability, bundle bounded linear scalar pairings, and sum over a finite matrix. Operator fields give the actual standard-basis coordinates of the gradient. | Singular measures remain allowed. No density representation is imposed. Nine helpers and one variation-finiteness instance are CHECKED. Time-dependent tests and their integrability remain separate obligations. |
| R9 | Weak measurability in D2 / `IsWeaklyMeasurableMoment` | Require a.e. measurability for every scalar continuous-test pairing of every matrix entry, with Lebesgue measure restricted to `Ici 0`. Fixed continuous matrix-test pairings are then a.e. measurable by finite sums. | This chooses the Lebesgue a.e.-measurable convention, permitting changes on time-null sets; equivalence with a pointwise Borel-family convention needs a representative argument and is not claimed. Source timewise PSD/trace requirements are already a.e. No time-varying-pairing measurability is assumed; it is derived in E22. The implementation and stated convention are CHECKED, without claiming the unproved alternative-convention equivalence. |

| E16 | Space/time integrability implicit in D1 / `EulerTimeIntegrals.lean` | Derive the linear term using the actual continuous-field L² embedding; combine the quadratic module with local bounds and strong measurability derived from actual weak continuity. Smooth derivatives provide continuity and cutoffs. The single spatial integral of the sum is justified by both spatial integrability proofs. | Six helpers, including the initial pairing, are CHECKED. Final smooth-test conclusions assume only source weak continuity and smooth compact-time tests, not norm continuity, bounds, separability or integrability as added premises. |
| E17 | Compact support of source tests / `TestSupport.lean` | Prove upper time cutoff iff actual compact support of the restriction to `Ici 0 × Torus d`, and reformulate the smooth-vector predicate accordingly. | The equivalence needs only a zero-valued target and compactness of the torus; it imposes no continuity or initial vanishing restriction. Two CHECKED theorems. Smooth extension across zero remains the explicit interpretation of source smoothness. |
| E18 | Tensor contraction in D1 / `TensorContraction.lean` | Expand an actual Euclidean vector in the standard basis and prove `inner v (A v)=∑ᵢ∑ⱼ vᵢvⱼ(A eⱼ)ᵢ`. | Exact source coordinate contraction, with no symmetry or extra dimension assumption. One CHECKED theorem; it fixes the gradient's row/column convention. |
| E19 | Torus integration convention / `TorusIntegration.lean` | The coordinatewise quotient carries product Lebesgue measure restricted to [0,1)^d to actual torusVolume. Use the circle measure-preserving map and product theorem, with null-boundary conversion from (0,1]. Derive integrability transport, integral equality and the kinetic-energy cube formula. | Six CHECKED theorems. Coordinate tuples are mapped to Euclidean space by WithLp.toLp for agreement of projections; no isometry between different norms or unproved Euclidean-volume identity is assumed. |
| E20 | Positive moments and trace control in D2/L2/P6 / `MeasurePositivity.lean` | Identify the velocity tensor's quadratic mass with an integral square, prove its measure positivity and hence positivity of V from the defect. Bound each matrix entry using eᵢ±eⱼ, then derive coordinate variation-measure domination by the positive trace measure, exact trace variation mass, and zero moment from zero total trace. | Ten CHECKED theorems. Singular moments and all measurable sets are retained; finite-product integrability is supplied before integral manipulation. These expand rather than assume the positivity and variation steps. |
| R10 | Definition 1 / `WeakEuler.lean` | Implement actual weak Euler residual, weak continuity in H and testing against every actual divergence-free smooth compact-time test. The initial datum is in the source initial test term. Admissibility is energy≤initial energy at every t≥0. | No separate initial-equality, time-integrability, zero-mean or strong-continuity field is added. Real paths are restricted to nonnegative time; explicit residual and predicate congruence proves negative-time choices irrelevant. Four CHECKED supporting theorems. Derivation of the initial trace remains a separate density argument. |
| R11 | Definition 2 / `Subsolution.lean` | Retain generalized energy≥initial energy, H weak continuity, explicit initial trace, symmetry at every source time, weak measurability, genuine moment-tested equation, and a.e. positive defect/trace bound. Specialize the checked energy argument to this structure. | `IsSubsolution.kineticEnergy_le` and its transitive dependencies are CHECKED and close L2. Moment time-integrability has also been derived in E22 rather than inserted as an extra field. The R9 family convention remains separately recorded and is unused by L2. |
| G8 | Deficit following D2 / `WeightedEnergy.lean` | Define actual weighted kinetic energy, squared weighted-norm expression and deficit for any explicit energy ceiling E. Prove exponential mass one, integrability from weak continuity and energy control, D=E−weighted energy, nonnegativity, D=0 iff energy=E a.e., and squared weighted norm=twice weighted energy. | Eight CHECKED theorems. Setting E to the initial energy recovers the source deficit; the broader ceiling is an explicit generalization (`L ⇒ P` under that specialization). Actual weighted-L² completeness is supplied by E23. |


| E21 | D1/D2 nonlinear-term identification / `MeasureDensityPairing.lean` | Prove continuous-test integrability against an actual density, positive-measure and signed-density integral identities, then identify the finite matrix contraction of velocityMoment with the actual Euler quadratic spatial integral. | Four CHECKED theorems. Uses positive/negative density decomposition and finite-sum integrability; the general moment V is not assumed absolutely continuous. Exact pairing identity under the recorded coordinate convention. |
| E22 | Definition 2 well-posedness / `MomentTimeIntegrals.lean` | Extend weak measurability on fixed continuous tests to strongly measurable varying tests by simple-function induction and pointwise limits. Bound actual coordinate variations by the trace, derive compact-time integrability, and use the smooth test cutoff for the half-line. | Eleven CHECKED theorems. No extra integrability, dual separability or dual strong-measurability hypothesis is added to IsSubsolution. The generic moment-only implication omits unused PDE, initial data and velocity-continuity premises; the final combined weak-form theorem uses the actual source fields. |


| E23 | Weighted norm following D2 / `WeightedSpace.lean` | Construct actual `Lp (VelocityL2 d) 2` for exp(-t) times restricted Lebesgue measure. Prove total mass one, equivalence of a.e. statements, exact membership criterion, bound-derived membership, representative identities and norm/difference formulas. | Eleven CHECKED theorems and two CHECKED instances. Completeness is supplied by the actual nested mathlib L² spaces; no abstract weighted norm or completeness premise is inserted. The space is ambient-velocity-valued; E26 supplies a.e. H preservation for a converging source sequence. |
| E24 | Zero-deficit branch in L5 and moment argument in T1 / `ZeroDeficit.lean` | Energy equality a.e., positivity and the trace bound force the complete moment defect to vanish as signed measures. The density-pairing identity then identifies the actual residuals and yields weak Euler for the same path; initial-energy ceiling gives admissibility at every time. | Five CHECKED theorems. This implication does not construct an initial subsolution or any limiting path. Energy equality is only a.e.; no norm continuity or every-time energy equality is claimed. |
| G9 | First convergence paragraph of T1 / `GeometricIteration.lean` | Retain rate 1−1/(128d) and increment constant 3. Prove geometric deficit and square-root bounds, convergence in a complete metric space with an explicit tail bound, then specialize to actual weighted classes of a supplied source subsolution sequence. | Six CHECKED theorems. The general metric helper is a generalization of the supporting implication. The source specialization explicitly assumes the two one-step estimates; it does not discharge L1/L5, create a weakly continuous limit, or prove T1. |
| G10 | Lemma 4 Step C, antisymmetric differential potential / `LocalizedPotential.lean` | Define actual Euclidean constant-direction derivatives and divergence, prove Hessian commutation from smoothness, identify `[n⊗k]_asym ∇ψ` with its exact directional formula, and derive div Q=div((k·∇)Q)=0 with factor −2ρ/N². | Fourteen CHECKED theorems. For these identities only, smooth arbitrary scalar ψ replaces the cutoff-wave specialization, and unit/perpendicular/dimension assumptions are unnecessary (`L ⇒ P` on specialization). Actual cutoff, torus gluing, stress cancellation and frequency estimates remain separate open dependencies. |


| E25 | T1, weighted-to-local convergence / `WeightedLocal.lean` | Prove local Lebesgue measure is dominated by exp(T) times the actual weighted measure, then construct the canonical continuous linear restriction to local L². Derive representative identities, squared-norm formulas, the exact exp(T) comparison and convergence. | Eleven CHECKED theorems. Holds for arbitrary weighted classes without an energy ceiling, and for arbitrary filters. No product-space representative or time continuity is silently assumed. |
| E26 | T1, energy and solenoidality of the limit / `WeightedConstraints.lean` | Use a pointwise-a.e. convergent subsequence supplied by actual L² convergence and closedness of H and the energy sublevel. Transport both constraints to ordinary nonnegative-time Lebesgue measure for the same ambient limit. | Six CHECKED theorems. Expands the source's brief limit assertion; no initial trace, weakly continuous representative or every-time limit bound is claimed at this stage. |
| G11 | T1, time-integrated moment defect estimate / `DefectEstimate.lean` | Bound the genuine signed-measure defect using coordinate variations, then the trace and the weighted energy gap. Derive the test cutoff T and a uniform bound C on scalar derivative-entry norms from the smooth test itself. | Seven CHECKED theorems. The bound is `2*d²*C*exp(T)*D`, where the manuscript uses the sharper operator-norm constant `2*‖∇φ‖∞*exp(T)*D`. This is a weaker estimate with an explicit finite dimension factor, sufficient for the same error-to-zero implication. No claim to the sharper estimate is made. |
| E27 | L3(f) and T1 weighted deficit continuity / `WeightedStability.lean` | For arbitrary actual weighted L² classes prove weighted-energy integrability and `D=E−½‖u‖²`, continuity, the reverse-triangle estimate, representative invariance and zero deficit of a converging limit. | Nine CHECKED theorems. Extends the formula to weighted limits before weak continuity is reconstructed; no temporal regularity is added. The exact source norm-stability bound is retained. |
| E28 | T1, convergence of nonlinear and linear test integrals / `LpOperator.lean` and `LocalWeakStability.lean` | Build actual bounded-operator multiplication on L² using Hölder, identify the genuine integrals with Hilbert pairings, and derive continuity on local and weighted L² from the source test conditions. The source cutoff reduces the half-line residual to a finite interval. | Eight general and thirteen source-specific CHECKED theorems. This replacement argument proves convergence directly for every tested integral; it does not assert a separately formalized full tensor L¹ convergence theorem. It is sufficient for the weak equation and preserves the exact initial term. |
| E29 | T1, passage to the weak equation / `WeakLimitEquation.lean` | Decompose the actual subsolution residual into the ambient Euler residual plus the genuine moment defect using proved spatial and temporal integrability. Combine residual continuity with error decay and the representative bridge. | Four CHECKED theorems. The same supplied weighted limit satisfies the actual distributional equation. Sequence construction, smoothing/oscillations and reconstruction of a weakly continuous source solution remain open; the theorem does not advertise complete T1. |
| G12 | Lemma 4 Step C, stress cancellation / `LocalizedStress.lean` | Use actual joint Euclidean derivatives, prove time/spatial slice identities and the material derivative formula, compute the divergence of the exact symmetric stress `2 sym(w⊗z−k⊗D_w Q)`, and conclude `div Z=−∂t z`. | Fifteen CHECKED theorems. Smooth arbitrary scalar source and arbitrary constant vectors suffice for these identities; wave normalization assumptions are used later. Matrix-valued smoothness uses mathlib's elementwise nested-Pi norm for coordinate calculus; no operator or Frobenius norm is identified with it. No divergence or derivative-commutation premise is inserted into the final cancellation theorem. Support, torus gluing, trace-integral cancellation and quantitative oscillation estimates remain open. |

## Construction and final-limit continuation

FourierTorus, TorusIntegrationByParts, DenseWeakContinuity and WeakRepresentative
(E30, E31, E32, E36) are **CHECKED** at
`35a054a25d4131f2ed3050285c3b24d20b600444`, run 48947780271, with all 323
requested transitive reports allowed. This completes those supporting claims,
without closing another numbered paper lemma.

The wave/activation/blending/averaging batch is CHECKED at
`af8de7b351d0870d8068b8f3b03aeb8acda5e095`, run 48949168075, with all 377 reports allowed.
The scalar/density/representative/arithmetic/gluing and ODE/compactness
batch is CHECKED at `28f9170dff729651c6ede440aa34d15ee5bb59ff`, run 48950277638,
with all 448 reports allowed. The actual Galerkin/common-limit/torus-wave
integration is now CHECKED at `13ad5c3f01636fe96d2e2d7193c740ef91edf95d`, run 49125820106,
with all 744 reports allowed. This checks 296 further construction/supporting
targets, including E42–E63 and G20–G25. No new numbered source result is closed:
Lemma 1 still needs the positive defect and full limiting equation. Counts
exclude follow-on work not yet frozen, compiled and audited.

| ID | Source / Lean module | Actual formal claim | Exact relationship and remaining obligation |
|---|---|---|---|
| E30 | Lemma 1, Fourier approximation / `FourierTorus.lean` | Eighteen CHECKED theorems identify unit Haar and project volume, define the actual coefficients and finite polynomials, prove smooth Euclidean lifts, and obtain `velocityFourierApproximation_tendsto` in the real Euclidean-valued L² space. | Ambient approximation only. The limit is the net over finite frequency sets; the manuscript chooses increasing finite Galerkin spaces. Taking real parts permits arbitrary finite frequency sets without a symmetry premise and retains frequency zero. Solenoidal preservation is checked in E37. The concrete truncation, Galerkin evolution and common extraction are supplied in E44–E53; full subsolution completion remains open. |
| G13 | Lemma 4, Step C, cutoff wave / `WaveProfile.lean` | Eighteen CHECKED theorems derive the actual phase and first/second derivative formulas, material cancellation, and exact potential and velocity expansions. | The velocity has leading term `ρ χ cos(θ) n` and explicit first- and second-cutoff-derivative corrections of orders `1/N` and `1/N²`. Algebra permits any nonzero real N; specializing to the source frequencies gives its expression. Unit k and orthogonality are retained where used. No remainder estimate, compact support, gluing or averaging conclusion is assumed or claimed. |
| G14 | Lemma 3, activation choice and conclusion (g) / `ActivationTime.lean` | Three CHECKED theorems select an actual positive-gap time with at most one quarter of total weighted deficit before it, and derive compact-interval mass capture from a strict tail-mass inequality. | The activation specialization derives all premises from the actual subsolution and positive deficit. A cumulative-integral intermediate value at D/8 expands the source selection argument and allows zero gap on an initial interval. The mass-capture helper allows signed integrands; smoothing must still supply its strict tail bound. No smoothing construction is claimed. |
| G15 | Lemma 3, convex combination / `SubsolutionBlend.lean` | Fourteen CHECKED theorems prove the exact signed-measure covariance correction, defect positivity, trace ceiling, moment measurability and actual residual linearity, then `IsSubsolution.convexBlend`. | Singular moments remain permitted. The final theorem treats a common initial datum and ceiling `(1−θ)E+θF` for θ in [0,1]. Algebra and residual linearity allow arbitrary real θ. The source restart at positive time, temporal translation and splicing with the original path remain separate obligations. |
| E31 | Theorem 1, density step for weak continuity / `DenseWeakContinuity.lean` | Four CHECKED theorems extend continuous inner pairings from a norm-dense set using a uniform bound on the same path, then use Riesz representation to obtain continuity into the actual weak topology. The set-restricted version includes endpoints. | Generalizes the supporting argument to arbitrary topological time domains and complete real Hilbert spaces. It assumes an already chosen pointwise bounded path; it does not construct an a.e. representative or assert density of smooth solenoidal tests. Those hypotheses are intermediate obligations, not additions to the main theorem. |
| E32 | Theorem 1, construction of the weakly continuous representative / `WeakRepresentative.lean` | Four CHECKED theorems reconstruct a single bounded weakly continuous Hilbert-valued path from continuous representatives of pairings on a dense linear subspace. The path equals the original path almost everywhere; prescribed initial pairings give its actual initial value. | Expands the paper's density argument: extend bounded linear functionals and use Riesz representation at each time. A countable dense subset provides one common exceptional set, although each input pairing may have its own null set. The generic helper assumes completeness and second countability, already available for the actual H, and a nonnegative uniform norm bound. Density and the actual Euler specialization are checked in E38–E39. It does not assume the desired representative as an input. |
| E33 | Theorem 1, scalar primitive from separated tests / `TemporalPrimitive.lean` | Ten CHECKED theorems derive `f(t)=f₀+∫₀ᵗ h` almost everywhere on the closed half-line from the actual distributional identity with initial term. They also prove continuity and the exact Lipschitz bound from an a.e. bound on h. | General scalar supporting result with local integrability of f and h derived separately in the Euler application. Absolute continuity and integration by parts establish the primitive's weak identity; a smooth antiderivative test and the distributional fundamental lemma identify f. Cutoff products are proved integrable before splitting or subtracting integrals. The endpoint zero and nonzero initial test values are retained. No weak-derivative or primitive formula is assumed. |
| E34 | Theorem 1, test φ(t,x)=ψ(t)g(x) / `TimeSeparatedTests.lean` | Eight CHECKED theorems prove actual spatial/time derivatives, divergence and cutoff properties of the product test, and factor the implemented Euler residual with the exact initial term ψ(0)⟨u₀,g⟩. | Exact supporting identity under the recorded Euclidean gradient convention. The purely algebraic residual formula is more general than the source use: it needs no cutoff because it splits only already integrable spatial integrals and keeps the single time integral intact. The Euler-equation adapter supplies the full source test conditions, including divergence freedom and compact support on the nonnegative half-line. No initial vanishing condition is added. |
| E35 | Theorem 1, actual continuous scalar pairings and Lipschitz estimate / `FixedTestPairings.lean` | Seven CHECKED theorems derive local integrability of the actual weighted limit's fixed linear/quadratic test pairings, prove `|∫(u⊗u):∇g|≤2 C E` from the a.e. kinetic-energy ceiling, and apply E33–E34 to `eulerPairingPrimitive`. The pairing agrees almost everywhere with this continuous primitive and has its prescribed initial term. | Uses any uniform bound C for the fixed spatial derivative's operator norm; compact smooth tests supply such a bound. This retains the paper's factor 2 and all nonnegative times. The weighted limit and its distributional Euler equation are explicit intermediate hypotheses, supplied conditionally by E29 rather than claimed constructed. All time-product integrability is proved from the actual weighted class. The final H-valued representative is now supplied by checked E38–E39. |
| E36 | Periodic integration by parts implicit in Lemma 1 and Theorem 1 / `TorusIntegrationByParts.lean` | Ten CHECKED theorems derive translation invariance of the actual product torus measure, differentiate the translated integral to obtain zero integral of each constant-direction derivative, prove scalar integration by parts and the gradient–divergence identity, and conclude `smooth_divergenceFree_mem_solenoidal`. | Expands the standard periodic calculus underlying the paper. Derivative interchange is justified by the previously derived compact spatial derivative bound. The result proves membership in the existing gradient-kernel definition of H; it does not replace that definition or assume equivalence of the two divergence notions. Holds in every dimension with no mean-zero condition. Smooth-solenoidal density and Fourier preservation are checked in E37–E38. |
| G16 | Lemma 4, Step C, frequency estimates / `WaveBounds.lean` | Seven CHECKED public theorems and five private supporting proofs bound the actual potential correction by a fixed constant times `1/N²`, and the potential, velocity correction and material derivative of the potential by fixed constants times `1/N`. | Replaces the source's qualitative remainder notation with explicit suprema of the fixed cutoff and its actual first/second directional derivatives. Compact support and continuity prove the suprema finite and bounding. The constants contain no N or evaluation point. The `1/N` estimates hold for real N≥1; the stronger potential-correction estimate needs only N>0. Unit directions and orthogonality are retained. The cutoff need not be nonnegative or ≤1 for these bounds; those source hypotheses remain needed for later positivity and gain. Gluing, stress bounds and oscillatory averaging are not yet claimed. |
| G17 | Lemma 4, oscillatory averaging / `OscillatoryAveraging.lean` | Eleven CHECKED theorems and one audited local Haar instance prove genuine integrability, covector norm escape, weighted cosine convergence to zero, and weighted squared-cosine convergence to half the weight integral for the exact phase `N⟨k,x−tw⟩`. | Fixed real integrable weights and nonzero k, arbitrary fixed w, real N→+∞. This generalizes the source frequency choice. Uses the actual product normed spacetime and continuous linear frequencies; no product inner-product instance is inserted. Source-specific cutoff weights, chart restrictions and gluing remain separate. CHECKED in the 377-target batch. |
| E37 | Lemma 1 and Theorem 1, smooth solenoidal Fourier approximation / `FourierSolenoidal.lean` | Thirteen CHECKED theorems derive the actual complex mode derivative and gradient-test transversality `Σ kᵢ ûᵢ(k)=0`, then prove every finite real Fourier approximation is pointwise divergence-free and belongs to the existing H. The general polynomial theorem accepts explicitly transverse coefficient arrays. | Uses the real and imaginary parts of the negative mode as actual smooth H tests, with integrability proved before integral manipulation. Cancels only the nonzero factor `2πi`, never k; frequency zero is retained. The arbitrary finite-frequency-net convention from E30 is unchanged. No Galerkin evolution or compactness is asserted. CHECKED in the 448-target batch. |
| E38 | Theorem 1, density of smooth solenoidal tests / `SmoothSolenoidal.lean` | Seven CHECKED theorems and three definitions package actual smooth pointwise-divergence-free representatives as a real submodule of H, prove closure under addition/scalars, and prove norm density using E30/E37 approximations. | No density assumption is introduced. Actual L² classes, smooth Euclidean lifts and the existing pointwise divergence are related explicitly. Ambient convergence is transported to H with its inherited topology, including the zero mode. Holds for every natural dimension. CHECKED in the 448-target batch. |
| E39 | Theorem 1, final representative and admissibility / `EulerRepresentative.lean` | Three CHECKED theorems construct the admissible H-valued representative from the same weighted limit with a.e. H/energy constraints and the full source equation; prove its exact initial value and equality of weighted L² classes; specialize to a supplied converging subsolution sequence with vanishing deficits. | Uses actual orthogonal projection to H, E38 density, the proved scalar primitives and bounded-functional reconstruction. Neither weak continuity, density, an initial trace nor a representative is assumed. The sequence specialization discharges the limit constraints/equation with E26/E29. Construction of the sequence remains an explicit unsupplied prerequisite; T1 is OPEN. CHECKED in the 448-target batch. |
| G18 | Lemma 5, contraction and increment arithmetic / `PerturbationStep.lean` | Three CHECKED theorems expand the genuine weighted deficit under `w+z`, obtain the three-eighths gain from the source cross bound, and derive simultaneously the exact rate `1−1/(128d)` and increment `3√D` from the source smoothing/gain estimates. | Actual weighted velocities are used; the numerical hypotheses are explicitly supplied intermediate estimates, including nonnegative successor deficit. This does not construct smoothing, an oscillation or a successor subsolution. All source constants are retained, and the same successor appears in both conclusions. CHECKED in the 448-target batch. |
| G19 | Lemma 4, spatial Euclidean-to-torus gluing / `TorusPeriodization.lean` | Fifteen CHECKED theorems and three definitions construct the integer-coordinate lattice sum of a compactly supported Euclidean field. Explicit Euclidean norm bounds prove local finiteness; finite-sum calculus proves smoothness. Fiber characterization supplies exact torus pullback, derivative and divergence commutation. | Arbitrary compact Euclidean support is allowed, including overlapping translates, generalizing the source spatial-chart support condition. The canonical torus representative is never differentiated. The field target may be any real normed vector space; derivative commutation needs differentiability and compact support. Single-chart identification, integral transfer and joint time-dependent gluing remain separate obligations. CHECKED in the 448-target batch. |

| E40 | Lemma 1, global ODE continuation / `GlobalODE.lean` | Three CHECKED theorems construct solutions on arbitrary finite symmetric intervals, prove their agreement on overlaps by actual ODE uniqueness, and glue one trajectory with its prescribed initial value and derivative at every real time. | The supporting field is explicitly bounded and globally Lipschitz on any complete real normed space. E42–E45 supply the cutoff construction and actual Galerkin energy cancellation needed to apply this ingredient to source L1. No trajectory existence is assumed. The proof replaces an implicit continuation invocation with a detailed gluing construction. CHECKED in the 448-target batch. |
| E41 | Lemma 1, positive measure subsequence extraction / `FiniteMeasureCompactness.lean` | Two CHECKED theorems prove tightness of normalized measures under a positive mass lower bound and extract a convergent subsequence from actual tight finite positive measures with a common mass bound, retaining the mass bound at the limit. | General separable metric Borel space; no completeness or nonempty assumption. First extract convergent masses; the zero-mass case converges directly to zero, while a positive tail is normalized and the probability-measure Prokhorov theorem applied. The source application uses E52–E59 for exact trace bounds, weighted time tightness, common extraction and disintegration; defect positivity and the full test limit remain open. No source-specific compactness input is silently assumed proved. CHECKED in the 448-target batch. |

| E42 | Lemma 1, energy-based global ODE continuation / `EnergyConservingODE.lean` | Four checked theorems derive boundedness of compactly supported continuous maps, global Lipschitz regularity of C¹ compactly supported maps, conservation of squared norm, and actual global evolution for every finite-dimensional C¹ field satisfying pointwise inner-product cancellation. | A smooth cutoff equal to one on a ball strictly larger than the initial energy sphere is constructed. Its global trajectory from E40 conserves norm and remains in the unchanged region, hence solves the original field at every real time. The Galerkin field/cancellation are supplied in E45. Real two-sided time is a supporting generalization; the source uses nonnegative time. CHECKED in the 744-target batch. |
| E43 | Lemma 1, testing Galerkin evolution with its velocity / `SpatialAdvection.lean` | Seven checked theorems define genuine spatial advection, prove its continuity and periodic norm/inner-product chain rules, derive skew-adjointness by actual integration by parts, and transfer exact energy cancellation to the actual L² classes. | Uses the same Euclidean derivative, inner product and normalized torus volume as D1/D2. Spatial integrability is derived before splitting the product derivative. Smoothness and pointwise divergence freedom are inputs for the Galerkin representative, not extra assumptions on initial data. No projection or evolution is assumed. CHECKED in the 744-target batch. |
| E44 | Lemma 1, Fourier/Leray Galerkin spaces / `GalerkinSpaces.lean` | Twenty-one checked theorems and three finite-dimensionality instances construct transverse finite coefficient submodules, real-linear synthesis into H, actual smooth representatives, nested subspaces, orthogonal projections, best approximation, norm/energy contraction and strong convergence to the identity. | Replaces the source spherical cutoff by symmetric integer frequency boxes. Their cofinality among finite frequency sets is proved, and frequency zero is retained. Complex coefficients synthesize real fields by real parts; the true transverse equations supply divergence freedom. Finite dimensionality and density are derived, not supplied as abstract hypotheses. CHECKED in the 744-target batch. |
| E45 | Lemma 1, genuine global Galerkin trajectory / `GalerkinEvolution.lean` | Twenty checked theorems and one audited inherited continuity-of-addition proof construct the unique smooth representative map of each finite H space, actual projected bilinear advection and its smooth quadratic vector field, finite-test/scalar derivative identities, energy cancellation, and a single global trajectory with projected initial value and exact energy equality and ceiling. | The continuous representative choice is proved linear by injectivity of the actual continuous-field L² embedding; finite dimensionality supplies its continuity. The equation uses actual ambient-to-H and H-to-finite-space orthogonal projections. E42 supplies globality from the derived cancellation. Strong continuity of the trajectory does not impose strong continuity on the eventual rough limit. Uniform test bounds, common subsequences and the full subsolution limit remain separate. CHECKED in the 744-target batch. |
| E46 | Lemma 1, simultaneous scalar Arzelà–Ascoli extraction / `ScalarCompactness.lean` | Three checked theorems derive compact closure of actual continuous scalar families from equicontinuity/pointwise bounds, and one strictly increasing subsequence for countably many such families, uniformly on every compact set; family-specific Lipschitz bounds provide a corollary. | Uses the actual compact-open topology on a locally compact second-countable domain and a countable product of compact closures, replacing a written diagonal construction. Each limit is one continuous function on the whole domain. The common subsequence is shared across tests and compact intervals. Actual Galerkin bounds and Hilbert-valued reconstruction are supplied by E49–E50. CHECKED in the 744-target batch. |
| E47 | Lemma 1, positive directional moments and signed recovery / `MatrixMeasurePolarization.lean` | Eight checked theorems construct positive finite quadratic directional measures of a genuinely PSD matrix of signed measures, identify their evaluations and exact conversion back, recover every signed entry by polarization, and derive trace/mass bounds and a fixed-direction compact-space subsequence. | Arbitrary measurable spaces for the algebra and positivity; the existing torus PSD meaning is recovered on specialization. Singular measure parts are preserved. The pair-direction ceiling is 4 times the trace, including coincident indices; this harmless auxiliary constant replaces no source energy ceiling. Simultaneous extraction is E48; defect positivity remains open, while E58 supplies disintegration. CHECKED in the 744-target batch. |
| E48 | Lemma 1, common moment subsequence / `MatrixMeasureExtraction.lean` | Three checked theorems extract one strictly increasing subsequence for a finite family of actual tight finite positive measures while retaining all mass bounds; specialize to every basis and pair-direction measure of the same trace-bounded PSD matrix sequence on compact metric space. | Finite induction composes strictly increasing subsequences and carries earlier convergences along each refinement. It supplies the common witness missing from separate direction extractions. Compact spatial tightness is derived; weighted space-time tightness, signed-limit positivity and disintegration remain separate. CHECKED in the 744-target batch. |
| G20 | Lemma 4, joint extension and torus descent / `SpaceTimePeriodization.lean` | Twenty-two checked theorems construct joint spatial lattice sums and quotient fields, derive local finiteness/smoothness from compact support, preserve support and time localization, commute actual full/partial derivatives and divergence, and prove no-overlap/norm/integral identities in one coordinate chart. | The generic input is one actual smooth compactly supported Euclidean space-time field. Only spatial translations are summed. The chart hypothesis is explicit and absence of nonzero overlaps is proved. The integral specialization uses the checked coordinate fundamental-cube normalization; identification with the averaging SpaceTime volume, actual wave equations, multiple-cuboid assembly and positive-margin estimates remain separate. CHECKED in the 744-target batch. |

| E49 | Lemma 1, common Galerkin paths and dense test bounds / `GalerkinTrajectories.lean` | Twenty-two checked theorems choose the actual global finite-dimensional paths, derive their initial/equation/energy facts, a joint continuous spatial representative, the dense finite-mode test union, a countable dense sequence, and a uniform-in-N Lipschitz bound for each such test. | Uniformity follows because the projected finite-mode test is eventually exactly the same smooth field; the finite prefix is bounded separately. This avoids assuming a full smooth-test Fourier-gradient estimate for extraction. Both the actual field and L² path are tied to the same chosen trajectory. The full source test passage remains separate. CHECKED in the 744-target batch. |
| E50 | Lemma 1, vector recovery from scalar limits / `HilbertPathLimit.lean` | Six checked theorems recover bounded actual Hilbert vectors from scalar limits, extend uniform convergence from a dense test set, establish weak convergence and continuity of the same path, extract the common path subsequence, and transfer strongly convergent initial values. | Uses sequential Banach–Alaoglu in the actual weak dual and Riesz representation. Auxiliary pointwise subsequences identify vectors only; a uniform dense-test estimate proves convergence of the original common sequence against every Hilbert vector on all compact time sets. Generic complete second-countable real Hilbert spaces; actual H has those properties. No path or convergence conclusion is assumed. CHECKED in the 744-target batch. |
| E51 | Lemma 1, actual velocity limit / `GalerkinVelocityLimit.lean` | One checked theorem supplies the actual weakly continuous H-valued limit, initial datum, every-time energy ceiling, and one Galerkin subsequence converging weakly and uniformly on compact time sets against every H test. | All compactness inputs are derived from E44–E50. The supporting theorem works for every natural dimension and on all real times; the source specialization restricts to d>1 and nonnegative time. Moment disintegration, defect positivity and the source equation remain separate, so L1 is not closed. CHECKED in the 744-target batch. |
| E52 | Lemma 1, weighted moment tightness / `WeightedMomentTightness.lean` | Eleven checked theorems construct actual positive directional product-density measures, derive their mass and cylinder bounds, exact exponential tail domination, tightness and one common polarization subsequence; the final adapter applies to actual Galerkin fields along any previously selected index map. | Replaces finite-interval moment extraction by the strictly positive exponential time weight. The actual joint continuous Galerkin representative supplies measurability and slice L² equality; no general jointly measurable representative of a nested L² class is assumed. Directional compactness ceilings do not substitute for the exact summed trace bound. Singular limiting spatial parts remain allowed; disintegration is supplied in E58. CHECKED in the 744-target batch. |
| E53 | Lemma 1, common velocity and moment witnesses / `GalerkinCommonLimit.lean` | One checked theorem constructs the same velocity, all positive polarization limits and a single final strictly increasing Galerkin subsequence, retaining initial datum, energy and all scalar/weak convergence conclusions. | Moment extraction refines the already selected velocity indices; composing strictly increasing maps preserves the prior convergences. This closes the common-witness extraction step only, not the remaining subsolution fields. E57–E59 supply exact summed trace passage, signed recovery and time disintegration; defect positivity and full test passage remain open. CHECKED in the 744-target batch. |
| G21 | Lemma 4, actual localized torus wave / `PeriodizedWave.lean` | Twenty-seven checked theorems and one audited projection of the existing elementwise matrix normed structure construct the actual cutoff source, potential, velocity and symmetric stress, prove joint smoothness and support inside the projected cutoff support, both pointwise linear equations, zero velocity mean and zero integrated stress trace. | Differential/mean identities allow arbitrary fixed directions, drift and real amplitude/frequency; unit/perpendicular/nonzero-frequency conditions are needed only for later quantitative estimates. Periodization commutes with the genuine derivatives. Spatial integrability and zero derivative means justify integral splitting; no PDE, trace condition or time/integral interchange is assumed. Finite-cuboid assembly, positive margins, stress remainder and exact energy/cross-term constants remain open. CHECKED in the 744-target batch. |

| E54 | Lemma 1, lower semicontinuity of localized quadratic energy / `WeakQuadratic.lean` | Ten checked theorems prove squared-norm lower semicontinuity for actual weak Hilbert topologies and continuous linear images, construct the actual scalar L² action of a bounded field of linear functionals, and identify its squared norm with the directional energy integral. The final specialization proves weak lower semicontinuity of `∫ b(x)(a·u(x))²` for continuous nonnegative b. | Expands the source positivity passage through the bounded operator `u ↦ √b(a·u)`. Genuine a.e. representative identities and integrability precede the integral identity. Zeros of b are allowed; no differentiability of its square root is needed. The generic result omits completeness where unused. This supplies a supporting inequality only; time integration and positivity of the actual limiting defect remain OPEN. CHECKED in the 744-target batch. |
| E55 | Lemma 1, weighted weak convergence / `WeakLpLimit.lean` | Five checked theorems derive weak Bochner L² convergence from pointwise weak convergence and a uniform bound on a finite parameter measure; specialize to the same actual Galerkin paths and limit in the existing weighted velocity space. The weighted class is identified with the same ambient path almost everywhere. | Dominated convergence against every actual L² test replaces repeated scalar integral limits. The dominating function is the fixed bound times the test norm, whose L¹ membership follows from finite measure. Actual Galerkin L² membership is derived; no strong convergence is asserted. This is a supporting route toward the source defect inequality, which is not yet concluded. CHECKED in the 744-target batch. |
| E56 | Lemma 1, approximation of the full smooth solenoidal test class / `FourierTestApproximation.lean` | Thirty-one checked theorems construct normalized powers of an explicit nonnegative trigonometric peak with unique maximum, prove finite Fourier support and mass one, and obtain uniform convergence on compact time cylinders of the actual field, time derivative and spatial derivative. Joint smoothness, divergence freedom on nonnegative times, and the same upper time cutoff are preserved. | Replaces sharp Fourier truncation for test approximation by a positive finite trigonometric approximate identity. Compact-parameter Banach-valued peak convergence and justified differentiation of the convolution supply the three uniform limits; no C¹ density or Fourier-decay hypothesis is inserted. The zero frequency and natural dimension zero are retained in the supporting construction. Membership in the actual Galerkin spaces is E60; the integrated equation and full limit passage remain OPEN. CHECKED in the 744-target batch. |
| E57 | Lemma 1, exact trace budget of the common moment limit / `WeightedMomentMarginal.lean` | Nine checked theorems preserve positive finite-measure order under simultaneous weak limits, identify the actual sum of diagonal moments with the squared Euclidean norm density, pass its time-marginal ceiling `2E`, dominate every polarization measure by four times that same trace, and derive absolute continuity of the time marginals. | The diagonal sum is taken before the energy estimate, so there is no dimension factor in the source trace ceiling. The generic order proof uses bounded continuous tests and measure regularity. Only time marginals are absolutely continuous; singular spatial parts remain allowed. All specializations use the same common subsequence and moment limits from E53. Disintegration is E58; defect positivity remains OPEN. CHECKED in the 744-target batch. |
| E58 | Lemma 1, disintegration into finite spatial moments / `MomentDisintegration.lean` | Eight checked theorems and two finite-kernel instances use the actual standard-Borel conditional kernel of the trace measure and rebase it from its own time marginal to the source weighted Lebesgue measure. They prove exact product reconstruction, a pointwise trace-mass bound, direction domination, and an a.e. diagonal-sum identity as full spatial measures on one common exceptional set. | The Radon–Nikodym derivatives are capped at already derived bounds; a.e. equality is proved before using exact reconstruction. Each directional measure uses the same trace conditional kernel. The approach replaces informal time disintegration with explicit finite kernels and preserves spatial singularity. For actual Galerkin limits, all domination inputs follow from E57. Signed matrix recovery is E59; positive semidefiniteness of its defect remains OPEN. CHECKED in the 744-target batch. |
| E59 | Lemma 1, symmetric measurable matrix family and source trace ceiling / `MatrixMomentLimit.lean` | Eight checked theorems reconstruct genuine signed entries by `¼(Kᵢⱼ+Kⱼᵢ−2Kᵢ−2Kⱼ)`, prove symmetry at every time and measurability of every continuous-test pairing, preserve the diagonal pair identity through the same weak limits and kernel uniqueness, and derive the exact a.e. half-trace ceiling on the nonnegative Lebesgue half-line. | Explicit symmetrization fixes symmetry even at exceptional times. The common-limit identity `Kᵢᵢ=4Kᵢ` yields the actual diagonal measures; their sum is bounded before passage to real mass. Null sets are transferred by the proved equivalence with the strictly positive weighted time measure. No spatial absolute continuity or matrix/defect positivity is assumed or claimed. This supplies selected fields of the actual subsolution definition, not an L1 witness. CHECKED in the 744-target batch. |
| E60 | Lemma 1, finite-mode time-dependent test paths / `GalerkinTestFunctions.lean` | Eleven checked theorems prove actual continuous-field and L² time differentiation, compute the canonical Fourier coefficients of a smooth slice, put every nonnegative-time slice of one regularized test in a single Galerkin space, and identify a globally differentiable projected path and its derivative with the actual field and time derivative on the whole nonnegative half-line. | The continuous-field primitive is proved by pointwise fundamental calculus and evaluation/integral commutation, then mapped through the genuine continuous-map-to-L² operator. Canonical coefficient transversality follows from the existing H tests; the index depends only on the finite kernel support, not time. Divergence freedom is required only for t≥0 as in the actual test definition. A global projected path is auxiliary at negative times; right-half-line derivative uniqueness includes t=0. The integrated finite-mode weak formulation with its projected initial datum is DRAFT in E63; the subsequent limit passage remains OPEN. CHECKED in the 744-target batch. |
| E61 | Lemma 1, velocity-density side of the positive-defect comparison / `VelocityMomentKernel.lean` | Six checked theorems and three actual definitions construct the directional measure `(a·v(t))² dx`, its indicator-direction L² operator and its measurable kernel. `velocityDirectionalMeasure_apply_eq_norm_sq` identifies every measurable-set mass; `velocityDirectionalKernel_mass_le` and `velocityDirectionalKernel_isFinite` derive the exact uniform bound `2E‖a‖²`. | Kernel measurability is derived from weak lower semicontinuity of the actual bounded L² operator, rather than assuming a jointly measurable pointwise representative. The helper uses global weak continuity and a global energy ceiling for the same real-time path, both already supplied by the actual common Galerkin-limit candidate; the source only uses nonnegative times. There is no new initial-data or separability hypothesis. Comparing this kernel with the limiting moments and proving positive defect remain OPEN. CHECKED in the 744-target batch. |
| E62 | Lemma 1, promotion of continuous-test inequalities to full spatial measure inequalities / `KernelOrder.lean` | Two checked theorems: `finiteMeasure_le_of_forall_lintegral_le` extends nonnegative bounded-continuous test inequalities to finite Borel measure order; `finiteKernel_ae_le_of_compProd_le` turns order of finite composition-product measures into a.e. order of the full finite kernels. | The first proof uses closed-set approximation and regularity. The second caps the actual product-measure RN derivative at one, reweights the dominating kernel, proves exact reconstruction and uses finite-kernel uniqueness. One common time-null set controls every spatial measurable set. The generic countability premise is satisfied by the actual torus Borel space. No spatial absolute continuity is imposed. These conditional order bridges do not supply the yet-open localized limit inequality. CHECKED in the 744-target batch. |
| E63 | Lemma 1, actual time-dependent Galerkin weak identity / `GalerkinWeakEquation.lean` | Three checked theorems: `galerkin_testPairing_hasDerivAt`, `galerkin_weakEulerResidual_eq_zero_of_mem` and `exists_galerkin_cutoff_regularized_weakEquation`. They derive the weak residual identity for the actual chosen trajectory and, for every regularization index, one cutoff working for all larger finite spaces, initial data and source tests. | The derivative of the actual Hilbert pairing splits into the linear and quadratic source terms. Orthogonality removes the derivative projection; finite membership is needed only for the nonlinear test representative. Genuine spatial/time integrability precedes integration by parts. The exact initial term remains `P_N u₀`, including time zero. The cutoff is chosen before the datum, test and time variables; no extra derivative, integrability or finite-membership premise remains in the final specialization. Limit passage to the same velocity/moments, removal of the initial projection and recovery of all source tests remain OPEN. CHECKED in the 744-target batch. |
| G22 | Lemma 4, normalization and one-chart averaging / `ChartVolume.lean` | Twelve checked theorems prove that coordinate product volume agrees with the actual Euclidean and space-time volumes, transport integrability and integrals, and apply the checked oscillatory averaging to the actual periodized scalar cutoff wave, including the eventual quarter-mass bound. | Uses the genuine measure-preserving coordinate equivalence, with no unspecified normalization factor. Weighted integrability follows from actual smooth compact support. Single-chart localization is explicit; the frequency is real and tends to positive infinity. The zero-mass case is included. This is the scalar leading-wave calculation; the actual velocity and its remainder are G23–G24. CHECKED in the 744-target batch. |
| G23 | Lemma 4, remainder of the actual torus velocity / `PeriodizedWaveEstimates.lean` | Seven checked theorems identify the actual velocity on the chart, construct its leading periodized field, and prove velocity remainder and squared-energy error bounds by fixed explicit constants divided by N for N≥1. | The source cutoff support is imposed on `tsupport χ`, so the no-overlap identification is valid up to the boundary. Unit length and orthogonality are retained; drift is arbitrary. Constants depend on the fixed cutoff and wave parameters, not N or the evaluation point. These are pointwise estimates for the same actual construction, not a separately postulated remainder. Integration and the eventual lower bound are G24; stress positivity remains OPEN. CHECKED in the 744-target batch. |
| G24 | Lemma 4, Step D, one-cutoff velocity energy / `PeriodizedWaveEnergy.lean` | Seventeen checked theorems prove genuine weighted integrability of the actual and leading velocities and their energy error, bound the integrated error by a fixed compact-support constant divided by N, and derive convergence of the actual energy to `ρ²/2 ∫ e⁻ᵗ|χ|²`. They obtain the eventual `ρ²/4` lower bound and identify it with the source iterated integral over any time set containing the actual cutoff support. | Uses the same cutoff, drift, amplitude, direction pair and frequency as G21/G23. The compact quotient image of the cutoff support determines the integration constant before N is chosen. Zero cutoff mass and zero amplitude are included. A finite cuboid family, cutoffs with the required mass inequality, strict positivity and the final `1/(32d)` and `1/8` constants remain OPEN. CHECKED in the 744-target batch. |
| G25 | Lemma 4, Step D after `(zasympt)`, actual stress remainder / `PeriodizedWave.lean`, `PeriodizedStressEstimates.lean` | Four checked theorems prove the actual identity `Z−S(w̄,L)=S(w̄,z−L)−S(k,m)` for the material derivative of the same potential, the bound `‖m‖≤C_m/N`, the elementary symmetric-tensor estimate and the stress bound `(2‖w̄‖C_v+2C_m)/N`. | The algebraic wrapper requires only compact support of the same cutoff; the estimates retain the existing smoothness, one-chart support, unit/perpendicular directions and `N≥1`. `C_v` and `C_m` are the existing explicit cutoff-derivative constants fixed before N. The matrix norm is explicitly elementwise, while vector norms are Euclidean; no operator-norm equality is asserted. Zero amplitude is allowed. Strict Reynolds positivity, cutoff mass, finite cuboid assembly and the final source gain/cross-term constants remain OPEN. CHECKED in the 744-target batch. |

| E64 | Lemma 1, displayed lower-semicontinuity inequality in `existence-sub` / `GalerkinMomentLowerBound.lean` | Two checked theorems identify nonnegative continuous tests against the actual directional velocity measure and prove the weighted space-time kernel integral is bounded by the liminf of actual Galerkin directional moments. | Expands the source lower-semicontinuity step into spatial weak L² lower semicontinuity followed by Fatou for the exponential time measure. The same u₀, v, index map, weak continuity, energy ceiling and pointwise weak convergence are used; E53 supplies those inputs. Only the approximants use their proved joint continuous fields. No joint representative of v, new subsequence or convergence premise for arbitrary directional measures is introduced. Nonnegative bounded continuous tests are ℝ≥0-valued. The unweighted compact-test comparison with the limiting matrix measure and defect positivity remain OPEN. CHECKED at the 757-target checkpoint. |
| E65 | Lemma 1, passage to a.e. positive measure defect / `RationalMeasurePositivity.lean` | Two checked theorems derive setwise matrix positivity from symmetry and nonnegativity of the full signed quadratic measures in rational coordinate directions, then obtain one common time-null set for those conclusions. | Makes explicit the countable exceptional-set argument implicit in the source. Rational coordinate vectors are dense; each finite quadratic form is continuous in the ordinary coordinate topology. The time theorem intersects only countably many rational directions, each already an inequality of entire signed measures. There is no intersection over spatial measurable sets or all real directions, and no function-norm/Euclidean-norm identification. Generic time measure and all natural dimensions are allowed. The actual rational quadratic inequalities for the constructed defect are still to be supplied. CHECKED at the 757-target checkpoint. |
| E66 | Lemma 1, arbitrary-direction moments from the common finite family / `PolarizationCombination.lean` | Seven checked theorems and three definitions give the coefficients c(inl i)=−aᵢΣⱼaⱼ and c(inr(i,j))=aᵢaⱼ/2, their positive/negative finite measure combinations, exact scalar/density/Galerkin balances, and convergence of both combinations under the same hlim. | Ordered pair indices and the coefficient one-half match the existing symmetric one-quarter matrix reconstruction. Moving negative coefficient terms to the left preserves genuine positive measures. The generic density identity requires measurability of its field; the actual Galerkin field supplies it. No arbitrary-direction weak limit or additional extraction is assumed. The common ν and index map are unchanged. Combining these identities with E64 and the kernel-order bridge remains OPEN. CHECKED at the 757-target checkpoint. |
| E67 | Lemma 1, approximation in the weak Galerkin formulation / `GalerkinFullTestEquation.lean` | Two checked theorems prove a residual error bound uniform in every Galerkin cutoff and show that the full residual tends to zero for each original divergence-free source test. | Uses the existing finite Fourier regularization before taking the velocity/moment limit. One derivative-tail cutoff B works for every regularization; E63 supplies its original common finite-space cutoff. The auxiliary bound is K₂‖u₀‖(ε₀+Bεₜ)+2B E[u₀]εₓ, with K₂ the norm of the actual continuous-field-to-L² map. Its error assumptions are derived in the final theorem. Every finite residual retains P_Nu₀, tests may be nonzero at zero, and divergence is needed only for nonnegative time. No subsequence or limiting moment input is introduced. Identifying the residual limit with the same signed-family subsolution equation remains OPEN. CHECKED at the 757-target checkpoint. |

**E64–E67 first compiler pass.** Run `49128071338` compiled E65; the other
three modules need elaboration repairs, and the complete 757-target gate has
not passed. The scalar identities are specialized before applying them to
concrete L² terms, finite-sum scope and bundled-measure coercions are explicit,
and E67 spells out NNReal notation, operator-norm nonnegativity and one scalar
commutativity step. No public statement, defining formula, coefficient,
constant, hypothesis, witness or source endpoint is changed. All 13 additions
remain outside the verified 744-target count pending the complete audit.

**E64–E67 second compiler pass.** Run `49128994504` also compiled E64.
E66's remaining scalar/constructor conversions and E67's three local tolerance
coercions are proof elaboration repairs only. The earlier full-test timeout is
resolved. All 13 public statements and the three coefficient-combination
formulas remain unchanged; the complete 757-target audit is still pending.

**E64–E67 verified.** Run `49129507014` at
`0eb5fd2fd00c5c6578a19e67f47e140dc3ff0225` passed the full library/Solution,
separate Challenge and all 757 transitive axiom reports. The exact evidence
was saved and independently parsed before the next expansion. All 13 E64–E67
targets are now CHECKED; the remaining construction obligations in their rows
are unchanged. No new numbered source result is declared complete.

| E68 | Lemma 1, identification of the velocity part of the quadratic defect / `VelocityQuadraticMeasure.lean` | Three checked theorems prove symmetry of the genuine velocity tensor, linearity of the signed quadratic measure under subtraction, and equality of the directional positive measure's real set mass with the quadratic signed velocity mass. | Uses the existing setwise L² square and signed-density formulas, with Euclidean inner-product orientation checked explicitly. No representative, norm or absolute-continuity condition on general moments changes. The subtraction helper permits an arbitrary measurable space; the velocity identities use the actual torus and every natural dimension. These are identity bridges; the limiting comparison is a separate input. CHECKED at the 789-target checkpoint. |
| E69 | Lemma 1, continuous tests for the weighted moment extraction / `WeightedTimeTest.lean` | Three checked theorems construct a bounded continuous test agreeing with exp(t) times an original continuous upper-cutoff test for all t≥0, and prove the exact time-measure integral and integrability conversions. | A compact interval clamp replaces a potentially unbounded negative-time extension. It preserves the original value at zero and imposes no negative-time support or growth condition. The exponential weight is exactly the existing source weight, and its cancellation is justified separately from integrability. This expands the equivalence between weighted finite-measure testing and the unweighted source weak formulation. CHECKED at the 789-target checkpoint. |
| E70 | Lemma 1, displayed directional lower-bound inequality / `GalerkinMomentOrder.lean` | One checked theorem combines E64 and E66 into the actual product-measure domination: velocity product plus the negative finite combination is bounded by the positive finite combination. | Uses the same u₀, v, index map, ν and existing convergence/energy inputs. It first proves the limiting negative combination is bounded by the positive combination, then uses finite continuous-test integrals to justify ENNReal subtraction and cancellation. No arbitrary-direction weak limit, new subsequence or joint limiting representative is assumed. The kernel/signed defect identification is supplied separately. CHECKED at the 789-target checkpoint. |
| E71 | Lemma 1, linear terms in the limiting weak formulation / `GalerkinLinearLimit.lean` | Two checked theorems pass the actual projected initial-data pairing and the unweighted time-derivative pairing to the same limit. | Strong convergence removes P_(η n)u₀ only at the limit. The time term uses pointwise weak-H convergence, the actual continuous L² derivative-test path, finite test cutoff and dominated convergence with the Galerkin norm bound. It needs no additional limit-energy or continuity premise. Original smooth tests may be nonzero at zero; divergence is not needed for these linear pieces. No new extraction or joint representative is introduced. CHECKED at the 789-target checkpoint. |
| E72 | Lemma 1, returning disintegrated weighted tests to the source equation / `WeightedKernelTest.lean` | Two checked theorems identify the weighted composition-product integral with the unweighted iterated source integral and derive integrability of its time integrand. | Applies to actual finite conditional kernels, including spatially singular slices. The bounded continuous test must equal exp(t) times the source test on t≥0, as constructed by E69. Fubini is applied only after finite-measure integrability; norm-integral domination proves the separate integrability claim before exponential cancellation. No assumption on negative-time test values is added. CHECKED at the 789-target checkpoint. |
| E73 | Lemma 1, polarization of the same disintegrated finite family / `PolarizationKernelCombination.lean` | Four checked theorems and two finite-kernel property instances give positive/negative kernel combinations, exact slice and product formulas, and equality of their signed difference with the quadratic measure of the actual limitMatrixMoment. | Constant nonnegative withDensity weights implement the unchanged E66 coefficients. Exact product reconstruction uses the existing hlim and E[u₀]. The signed identity holds at every time for arbitrary ν/E and expands the symmetric one-quarter formula by reindexing one finite sum; it never equates the two ordered-pair kernels. The instances prove finiteness and introduce no alternative mathematical structure. Singular spatial measures remain allowed. CHECKED at the 789-target checkpoint. |
| E74 | Lemma 1, Definition 2(ii) for the constructed witnesses / `GalerkinDefectPositivity.lean` | One checked theorem proves the actual limitMatrixMoment minus velocityMoment of the same limiting path is a positive semidefinite measure a.e. on the nonnegative Lebesgue time half-line. | Combines E70 product order with E73 reconstruction and the checked common-null-set kernel order bridge. E68 identifies finite real spatial set masses with the actual signed quadratic defect. Only countably many rational directions are intersected before E65 gives all real directions and measurable sets on one common time set. The proved equivalence of weighted/Lebesgue null sets transfers the conclusion. Same u₀, v, index map, ν, weak convergence and energy ceiling; no new witnesses or source restrictions. This is the actual positive-defect field used in the completed E77 construction. CHECKED at the 789-target checkpoint. |

**E68–E74 first compiler pass.** Run `49130729341` at
`fcc929930a42960a985ff7be1764211062576bda` compiled E69, E71, E72 and E73.
E68 needs the entrywise matrix subtraction exposed before distributing the
signed quadratic sum. E70 removes an inapplicable argument to `zero_le` and
explicitly changes finite-measure addition to its underlying measure sum.
These are proof elaboration repairs; all statements, witnesses, definitions,
coefficients, constants and endpoint conditions are unchanged. E74 was skipped
because its dependencies failed. The complete checked count remains 757;
all 18 additions await the full 775-report gate.


**Recovery and second E68–E74 compiler pass.** Run `49131824037` at
`0f6607b082d321ac9e2df078128ed1adaf9bd9a3` compiled E68 but failed on the
measure-order nonnegativity elaboration in E70. Its repair evaluates the
measure inequality on measurable sets and uses nonnegativity in ENNReal.
This changes no statement, witness, coefficient, constant or endpoint. E74
still awaits its first successful build. The checked count remains 757.
The following four unpublished drafts were recovered from the previous
workspace and are now included in the requested 789-target candidate gate.

| E75 | Lemma 1, final passage of the nonlinear term / `GalerkinNonlinearLimit.lean` | Two checked theorems derive temporal integrability of the actual signed limiting moment contraction and convergence of the original Galerkin nonlinear pairing. | Expands the source final weak-limit sentence using finite positive directional moment convergence, bounded exp(t)-weighted source derivatives, conditional-kernel Fubini/cancellation and the unchanged symmetric one-quarter polarization. Same index map and ν; no additional subsequence, positive-defect premise, spatial absolute continuity or limiting joint representative. Original smooth upper-cutoff tests, including nonzero values at zero, are retained. The hypotheses are supplied by the common Galerkin extraction; the theorem alone is an intermediate implication. CHECKED at the 789-target checkpoint. |
| E76 | Lemma 1, limiting weak equation / `GalerkinLimitEquation.lean` | Two checked theorems identify the full residual limit and obtain the exact source subsolution equation from its vanishing Galerkin residual. | Splits integrals only after integrability, combines E71 and E75 with E67, and uses uniqueness of a real limit. The same u₀, v, η and ν occur in all three terms. The strong projection limit removes P_Nu₀ at the final passage; all original tests and the initial endpoint remain. No positive-defect or energy premise enters this equation helper. CHECKED at the 789-target checkpoint. |
| E77 | Lemma 1, `existence-sub` / `GalerkinSubsolution.lean` | Three checked theorems construct every field of IsSubsolution at the initial kinetic energy and every Ebar≥E[u₀], explicitly retaining genuinely Borel measurable scalar moment pairings in the source-witness theorem. | All analytical premises of E74/E76 and the exact trace bound are discharged from one common extraction. The only input is arbitrary solenoidal L² data and the source energy inequality. Moments can be spatially singular, mean is unrestricted, the initial trace is exact, and the same v,V satisfy all fields. The construction generalizes to every natural dimension, hence implies the source statement for d>1. The source proof is expanded through weighted extraction, disintegration and explicit polarization; the larger energy ceiling changes only two inequalities. The new exists_subsolution_measurable_moment conclusion exposes pointwise Borel pairings on all real time, so R9 requires no a.e.-to-Borel representative conversion for these existence witnesses. Previous public existence statements are unchanged wrappers. Complete source Lemma 1 under the recorded smooth-lift/extension convention; CLOSED at the 789-target checkpoint. |
| G26 | Lemma 4, Step D, absorption of actual-wave remainders / `PeriodizedWavePositivity.lean` | Seven checked theorems identify the actual leading wave with a bounded scalar amplitude, derive compact-sphere coercivity, an exact Reynolds remainder identity, pointwise and inverse-frequency quadratic bounds, and a common frequency threshold yielding actual stress at least Rbar/8 and positive definite on a compact set. | Uses the same actual velocity/stress and fixed cutoff constants. The final source-interface theorem takes the Step B scalar-amplitude quarter-margin and the original cutoff bound, then derives the required actual leading-wave margin for every frequency. Step B still must construct that scalar-amplitude margin on each cuboid. Background boundedness and reference coercivity are derived by compactness, with N₀=max(1,8C/η). Euclidean vector norms and the existing elementwise matrix norm stay distinct. No assembled Lemma 4, cutoff-mass or gain/cross-term claim is inferred. CHECKED at the 789-target checkpoint. |


**Recovered candidates, first compiler pass.** Run `49133077086` at
`f49f0bac5a4e7965f4e04240f17899aae00e7c15` compiled E70 and E74, including
the actual positive-defect theorem. E75 had four local integral/coercion
elaboration errors; G26 had five normalization, sum-order and matrix-index
elaboration errors. Their repairs preserve the statements and defining
formulas. E76/E77 were skipped behind E75. The next 789-target gate also
exposes the already-constructed Borel moment property in E77; no additional
premise is added. The complete checked count remains 757 pending that gate.


**Recovered candidates, second compiler pass.** Run `49133785024` at
`d99c711c57be4f05cdb8a43e4741e8167774c20f` compiled E75 and all seven G26
theorems. E76 had one final residual-expression rewrite mismatch caused by
its local nonnegative energy abbreviation; the repaired proof explicitly
exposes that same abbreviation before rewriting the residual split. No
statement, term, witness or source hypothesis changes. E77 remains queued
behind E76; the full 789-target audit has not yet passed.


**Complete recovered checkpoint.** Run `49134301770` at
`4be9ecb3b3822e7f391ea4286946027804856093` passed the full library/Solution,
separate Challenge and all 789 explicit transitive axiom reports at
16:33:07 UTC / 17:33:07 Berlin. The downloaded artifact SHA-256 was verified,
and every saved report was independently parsed against the unchanged
789-name list before expansion. Only propext, Classical.choice and Quot.sound
occur. Evidence is in `verification/2026-12-13-subsolution-existence`.
E68–E77/G26 are CHECKED. Independent source review confirms all Definition 2
fields for the same E77 witnesses and the source quantifier order, unrestricted
mean, endpoint, Euclidean energy and singular moments. This closes Lemma 1,
with the explicit dimension generalization and construction differences above.
The generic R9 equivalence is unnecessary for these Borel measurable witnesses.
The alternative one-sided/manifold test convention in R6 is not claimed proved.

The following 47 targets were candidates for the 836-target gate, which is
now complete as recorded below.
Continuation pass 3, run `49139225524` at `004a4494081a6a7db277ca2acd116e925c0c6e25`,
compiled the frozen-margin and affine-time modules. Restart had one remaining
API error: continuity of subtraction is now expressed by
`continuous_id.sub continuous_const`. This repair changes no statement;
Slack and the complete 836-target gate remain unchecked.
The original 33-target continuation was queued in run 49135410704 at
3d50129aeb30957f9249f542fa615b15f490ec34; it had produced no compiler
result when the following fourteen source dependencies were added:

| E78 | Lemma 3, restart at time a / `TimeTranslationTests.lean` | Eleven translation lemmas preserve smooth source tests and their time derivatives and transport restricted Lebesgue measures, integrability and integrals between [0,∞) and [a,∞). | Actual pushforwards, inverse maps and derivative chain rule; a≥0 is needed only for divergence freedom of the translated original test. Initial values may be nonzero. Generic complete normed codomain for integral adapters. These are adapters, not a splice assumption. CHECKED at the complete 836-target gate. |
| E79 | Lemma 3, restart and gluing / `SubsolutionRestart.lean` | Five theorems derive continuous time-dependent velocity pairings, their weak derivative identity, the finite-prefix equation at every a≥0, the full explicit subsolution splice and an actual continuation from Lemma 1. | The boundary pairing is derived from the weak equation and continuity, then cancels the continuation initial term. Same datum/ceiling, original prefix through a, source tests and signed moments. Tail velocity energy holds at every t≥a; the improved moment ceiling is a.e. after a because the original moment is retained at the joining instant. No extra trace premise or smoothing is assumed. CHECKED at the complete 836-target gate. |
| E80 | Lemma 3, fixed mollifier / `SmoothingKernel.lean` | Nine theorems construct and verify one nonnegative smooth product kernel, spatial reflection symmetry, compact support inside (0,1)×B₁, integrability and exact product/iterated normalization. | Uses actual normalized bumps at time 1/2 with radii 1/8,1/4 and at spatial zero with radii 1/4,1/2. These explicit choices strengthen the source support margin and introduce no restriction. The source existence input is discharged; variable-scale convolution identities are still OPEN. CHECKED at the complete 836-target gate. |
| E81 | Lemma 3, activation/restart/blend before smoothing / `SubsolutionSlack.lean` | Four theorems identify the genuine weighted L² blend and its norm bound, then construct the activation time and actual blended subsolutions with exact tail trace slack and distance at most 2θ√(2E). | Uses the same datum and source ceiling; one activation and continuation are chosen before every θ∈(0,1). Actual positive deficit supplies a>0, positive gap and the D/4 prefix bound. The final statement assumes no restart, gap or weighted integrability beyond the source subsolution. Generalizes from initial energy to every admissible generalized ceiling and all natural dimensions. Variable-scale smoothing remains OPEN. CHECKED at the complete 836-target gate. |
| G27 | Lemma 4, Step B, equation `eq:reynoldsboundbelow` and `eq:traceest` / `FrozenStressMargin.lean` | Two theorems derive one neighborhood with the quarter-margin for every source amplitude and every direction, together with the exact half-trace comparison. | Compactness of [-ρ,ρ] and the Euclidean unit sphere replaces an explicit matrix-norm continuity modulus. Uses the same frozen basepoint fields and supplied spectral pair; generic topology allows the closed cylinder as a relative subspace. Trace comparison needs only d≥1. No frequency enters the neighborhood selection; finite cuboids remain OPEN. CHECKED at the complete 836-target gate. |
| G28 | Lemma 4, Step C, equation `eq:chiest` / `CutoffMass.lean` | Two theorems construct one smooth cutoff with compact topological support inside the supplied cell, values in [0,1], genuine weighted integrability and at least half the cell weighted square mass. | A smooth positive-level transition sequence and dominated convergence prove existence; zero cell mass is included. The generic result permits any integrable a.e. nonnegative weight on an open set with compact closure in a finite-dimensional real normed space. The source exp(-t) specialization derives integrability from continuity. This constructs the source cutoff after the cell is fixed and before frequency; it does not select the finite cell family. CHECKED at the complete 836-target gate. |

| E82 | Lemma 3, variable-scale time substitution / `AffineTimeChange.lean` | Nine theorems prove the derivative, inverse, half-line preservation, actual measure pushforwards, a.e. equivalence, integrability transport and Bochner integral formula for t↦a+c(t−a), c>0. | The source specialization is c=1+hτ. The exact reciprocal Jacobian c⁻¹ appears in both full-line and restricted-tail measures; endpoints are retained. The generic positive scale and complete normed codomain are stronger auxiliary scope. No smoothing or subsolution identity is assumed or concluded. CHECKED at the complete 836-target gate. |
| E83 | Lemma 3, spatial convolution on the torus / `PeriodizationIntegral.lean` | Two theorems prove actual torus integrability and equality of the periodized smooth compact field integral with its full Euclidean integral, for arbitrary compact support. | Removes the single-chart restriction from this integral identity, as required by the unbounded smoothing radius h(t−a). A concrete coordinate integer action, floor-based fundamental cube and compact-cube finite set of active translates justify every rearrangement; the checked coordinate/Euclidean measure bridge fixes normalization. Generic complete real normed codomain and all natural dimensions. This supplies normalization after the scaled kernel is constructed; it does not construct that convolution or its equation. CHECKED at the complete 836-target gate. |
| G29 | Lemma 4, Step B, finite cuboid selection / `AdaptiveCuboids.lean` | Three theorems construct one native finite tagged coordinate partition subordinate to prescribed relative neighborhoods, with open disjoint interiors, compact closures equal to the closed cells and a.e. coverage of the original closed box. | Uses the pinned Henstock gauge partition theorem instead of proving a new uniform grid lemma. A tag lies in its closed cell and may lie on its boundary; closed cells may share faces, while cutoff domains are disjoint open interiors. Each whole closed cell lies in its own tag neighborhood. The coordinate norm chooses neighborhoods only. Transport to actual Euclidean space-time and the torus, and the same finite wave assembly, remain OPEN. CHECKED at the complete 836-target gate. |

**Continuation compiler pass 1.** The Mac resumed during preparation of
the consolidated snapshot. The superseded 822-target run started and found
three translation elaboration errors and two reserved-binder parse errors
before the workflow's existing cancellation rule replaced it. Run
`49137236393` at `a4bd0ec0993b4a131681e8630a4482e1cb0290b8`
then completed the independent-module diagnostics: G29 (AdaptiveCuboids)
compiled unchanged; E78, G27, G28, E80, E82 and E83 had local elaboration
errors. Restart/Slack were explicitly skipped behind the failed translation
module. No full build or audit passed.

The repairs normalize identity/composition expressions, expose the existing
IntegrableOn definition, rename a reserved eigenvalue binder, specify the
smooth order as `(⊤ : ℕ∞)`, import the canonical Euclidean Haar-volume
instances, align the actual affine derivative and measure-map expressions,
and expose coordinate addition in the integer action laws. No mathematical
statement, kernel, measure normalization, source hypothesis, endpoint,
constant or witness choice is changed. All 47 remain outside the checked 789
count until the full gate passes. The native finite-partition theorem's
successful compilation is partial evidence only.

**Continuation compiler pass 2.** Run `49138039108` at
`e70763fe91b03b540394c3bbb73e80dce318611e`, job `151156248874`,
compiled TimeTranslationTests, CutoffMass, SmoothingKernel and
PeriodizationIntegral; AdaptiveCuboids remained compiled. The new restart
proof was reached and had twelve local elaboration diagnostics, including
cascading ones. Slack remained skipped behind it. FrozenStressMargin had
one continuity-composition inference error, and AffineTimeChange had one
real additive-group instance mismatch at derivative specialization.

The next repair makes the continuity intermediate types explicit, proves
the affine derivative from its exactly zero linear remainder in the existing
TVS derivative definition, and aligns the original restart expressions with
their actual integral/derivative interfaces. No source-level premise,
quantifier, defining field, constant or endpoint changes. The compiled
modules are partial evidence; all 47 additions remain outside the verified 789
count until the full gate passes.

All construction rows E42–E63/G20–G25 now have complete compiler and
transitive axiom evidence at the 744-target checkpoint. Their conditional
hypotheses and remaining source obligations remain exactly as stated in each
row. No missing construction is supplied merely by the successful build.
Historical compiler failures and their complete resolution are recorded in
[VERIFICATION.md](VERIFICATION.md).

**Verified interface and elaboration repairs.** Nine existing supporting proof
witnesses are public because public definitions use them. The audited matrix
norm structure is the existing elementwise structure;
`galerkinSpaceContinuousAdd` projects the inherited topological additive-group
property. The attempted alternative Galerkin norm structures were removed.
No replacement norm or mathematical operation, additional source hypothesis,
heartbeat override or transparency override is part of the checked repair.

E52 explicitly includes `hf hrep hE`, with argument order
`{d} u f E hf hrep hE a` in `weightedDirectionalMeasure_cylinder_le`,
`weightedDirectional_square_integrable` and `weightedDirectionalMeasure_finite`.
These are measurability of the actual joint field, equality with the supplied
L² slices, and the actual energy ceiling. They were intended mathematical
inputs, inadvertently omitted from earlier uncompiled formal interfaces.
The actual Galerkin fields supply them. The exact coefficient is `2 * E * ‖a‖₊^2`.

E57 and E59 explicitly include the common convergence `hlim`, with order
`{d} u₀ η ν hlim`. The E57 names are `polarizationLimit_trace_marginal_le`,
`polarizationLimit_le_four_trace` and
`polarizationLimit_time_marginal_absolutelyContinuous`. The E59 names are
`polarizationLimit_pair_diagonal`, `limitPolarizationKernel_pair_diagonal_ae`,
`limitMatrixMoment_diagonal_ae` and `limitMatrixMoment_trace_bound`.
E53 constructs that same common convergence. These signature completions
repair earlier DRAFT interfaces; they are not extra paper initial-data
hypotheses. The family ν, conditional kernels, diagonal factor four and exact
half-trace ceiling are unchanged.

E60 differentiates the actual continuous-field L² test path and composes the
same ambient projection and subtype inclusions. Generic derivative helpers
keep inherited instance paths consistent. Half-line derivative uniqueness
includes zero, with the original eleven statements and four defining formulas.
E61's local indicator-bound proof is abstract in its normed codomain and then
specialized to the actual universe-zero spaces. E58/E59/E62 spell out the
same curried densities and scalar conversions. E59 separates real-mass
monotonicity from scalar equality. These are proof elaboration repairs;
common witnesses, defining formulas, source constants and endpoints are fixed.

When a representation is adopted, replace its pending convention with the actual
definition names and any conversion lemmas. For every new difference include
the source location, Lean location, exact change, implication direction and
proof/review status. A proposed correction keeps the original source claim
visible until a separately recorded baseline revision is adopted.

## Updating and final comparison

1. Link actual Lean names to the affected entries; preserve open dependencies.
2. Record changed definitions, assumptions, quantifiers, endpoints, constants,
   witness dependencies and proof arguments in the same mathematical change.
3. Keep the main theorem OPEN until its actual full statement is proved with all
   analytical prerequisites discharged. Conditional assembly lemmas are helpers.
4. Record compiler/axiom evidence and source review separately. Root integration
   owns the tested-commit record; this document does not invent verification.
5. Summarize actual coverage and differences in `formalization.yaml`; this file
   remains the detailed source of truth.
6. Before release, review the complete manuscript inventory and the meanings of
   Challenge definitions independently of the Solution proof. Report every
   remaining OPEN item and the exact advertised scope.

## Restart/localization verification and next construction bridges

The first 863-target pass, run `49140358476` at `a7413a2a`, reached both
new modules and reported local elaboration errors. The repairs give explicit
arguments to the translated derivative and solenoidal membership interfaces,
keep a projection token together, express closure transport by its actual
homeomorphism equality, and split the concrete cylinder's coordinate bounds.
No public statement, measure, norm, source premise or endpoint changes.
The checked count remains 836 until the complete new gate passes.

The second 863-target pass, run `49140674398` at `0d3c5ac8`, reduced the
remaining diagnostics to the bundled-map coercion in translation continuity
and two dependent-codomain inferences for `Fin.cons`. The repair explicitly
reduces the continuous-map coercion and types each coordinate tuple as
`Fin (d+1) → ℝ`. All other new proof statements remain unchanged.

Run `49141076036` at `f963bba5` compiled TorusL2Translation. The only
remaining coordinate diagnostic was the unsplit universal quantifier over
`Fin (d+1)` in the closed-cylinder identity; explicitly splitting zero and
successor coordinates resolves that proof shape without changing the statement.

Run `49139788747`, job `151161795714`, at
`3471cf75db895b3ce11aa695e022190d1941b3fa` passed the full library/Solution,
separate Challenge and all 836 explicit transitive axiom reports at
17:23:10 UTC / 18:23:10 Berlin on 13 December 2026. Artifact SHA-256,
tested commit and every report were independently verified before expansion.
E78–E83/G27–G29 are CHECKED; later compiler success does not strengthen their
stated source scope. The eight deliberate Challenge holes remain excluded.

| ID | Source passage / module | Actual statements | Source relationship and remaining work |
|---|---|---|---|
| E84 | Lemma 3, spatial shifts in variable-scale smoothing / `TorusL2Translation.lean` | Eighteen theorems give Haar measure preservation, actual real-linear L² isometries, a.e. representative formulas, norm/energy preservation, exact shift group and adjoint identities, joint strong continuity, translated scalar-test derivatives and preservation of the actual solenoidal subspace. | Uses the same Euclidean-valued torus L² classes and every smooth gradient test. Arbitrary means and all natural dimensions are retained. The projected Euclidean-shift action is jointly continuous without choosing pointwise representatives of time paths. The derivative translation is total and needs no smoothness; smoothness is used only for the translated smooth-test statement. The actual Bochner average and variable-scale equation remain OPEN. CHECKED at the complete 863-target gate. |
| G30 | Lemma 4, Steps B–C, actual space-time cuboids / `SpaceTimeCoordinates.lean` | Nine theorems define and verify the explicit continuous linear coordinate equivalence, exact Lebesgue measure preservation both ways, actual open-cell geometry, a.e. partition coverage and one subordinate tagged partition, with the concrete source cylinder identified. | The coordinate map sends coordinate zero to time and successor coordinates to the actual Euclidean spatial vector; it is not asserted isometric. Product-volume splitting plus the checked Euclidean normalization proves exact measure preservation. The SAME native partition gives all cell conclusions. Tags may lie on closed-cell faces, while cutoff domains are disjoint open interiors. The source outer chart needs only b<c; the source b>0 remains for later PDE use. Torus quotient and finite wave assembly remain OPEN. CHECKED at the complete 863-target gate. |

## Actual velocity average and finite-wave assembly candidates

Run `49142507837` at `94e42b49` compiled the kernel moments, actual
cross-term estimates, finite-wave assembly and common-frequency gain.
The remaining diagnostics were the folded sample definition in the
measurability conclusion and the finite-equation module's local matrix
instance name and inferred derivative-contraction structures. The next
repair explicitly unfolds the same sample and proves the finite derivative
contraction for an abstract normed codomain before specializing to matrices.
All 42 public statements and defined fields remain unchanged; the complete
verified count remains 863 until the full 905-target gate passes.

The first 905-target pass, run `49141932830` at `45de2542`, reached the four
independent modules. Diagnostics concerned beta-normalization, the actual
negation-invariant Euclidean volume, subtype/scalar continuity interfaces,
cosine continuity and pointwise clamp rewriting, and finite function/matrix
sums. The dependent equation/gain modules were skipped explicitly.
Repairs expose the same functions, derive volume reflection from the actual
negation isometry, and use additive transpose/trace maps with typed continuity
steps. The matrix seminormed structure is selected through its existing normed
structure, as in the checked single-wave module. No source statement, defined
average, norm, measure, kernel, constant, heartbeat or transparency setting changes.
All 42 remain outside the checked 863 count until the complete gate passes.

The complete 863-target gate passed at
`51267a23ee89d4358fb55e7b04f29c5925dac0de`, run `49141396359`,
job `151166928713`, at 17:37:31 UTC / 18:37:31 Berlin. Artifact SHA-256,
tested commit and all 863 reports were independently verified before the
following 42-target expansion. E84/G30 are CHECKED. Exact evidence is in
`verification/2026-12-13-translations-and-cells`.

| ID | Source passage / module | Actual statements | Source relationship and remaining work |
|---|---|---|---|
| E85 | Lemma 3, odd spatial moment and covariance error / `SmoothingKernelMoments.lean` | Eight theorems prove genuine slice/first/quadratic moment integrability, the exact slice mass, the zero vector first moment for every time parameter, and slice/full directional quadratic bounds. | Uses the same normalized product kernel, actual Euclidean reflection, spatial evenness and its actual support. The slice mass is the time-bump value rather than one. The total directional bound is the source squared Euclidean norm and supplies the h²I error estimate. No dimension or velocity hypothesis is imposed. CHECKED at the full 905-target gate. |
| E86 | Lemma 3, displayed variable-scale velocity average / `VariableScaleVelocity.lean` | Nine theorems construct the actual Bochner integral in the closed solenoidal Hilbert space, derive strong measurability and integrability from weak continuity and the every-time energy bound, prove norm/energy/pairing bounds, exact source-formula equality and the activation value. | The global integrand uses v(max(0,s)). This explicit extension is proved inactive wherever the kernel is nonzero for a≥0, h≥0, t≥a; off the support both weighted integrands vanish. Hence the final iterated formula has exactly the source time and spatial shift. No strong path continuity or joint pointwise representative is assumed. The averaged velocity is defined before piecewise assembly; weak continuity, moment smoothing, covariance, transformed equation and all seven conclusions remain OPEN. CHECKED at the full 905-target gate. |
| G31 | Lemma 4, Step D, small background cross term / `PeriodizedWaveCrossTerm.lean` | Eight theorems prove actual cross-integrand integrability, the exact leading-wave Euclidean chart formula, leading/actual zero limits, the explicit C/N pairing error, and the source closed-cylinder and restricted-integral versions. | The final source statement assumes only ContinuousOn on the closed cylinder. A private continuous time-clamp extension agrees on the wave support, and the actual velocity is zero elsewhere. Compactness supplies the background bound before frequency. The scalar Riemann–Lebesgue weight is genuinely integrable. No smooth/global background or nonzero-amplitude hypothesis is added to the final limit. CHECKED at the full 905-target gate. |
| G32 | Lemma 4, finite assembly and part (a) / `FiniteWaveAssembly.lean`, `FiniteWaveEquations.lean` | Twelve theorems define the same finite velocity/stress sums at one common frequency and prove smoothness, compact support, symmetry, zero integrated stress trace, both actual linear PDEs, pointwise velocity nonoverlap and exact squared-norm/weighted-energy additivity. | The family and its cutoff parameters are supplied. Only energy additivity/nonoverlap use pairwise disjoint actual cutoff supports inside the fixed unit chart. Regularity and PDEs need only smooth compact cutoffs. The Euclidean norm and all times are retained; genuine integrability precedes finite integral interchanges. Cutoff selection, time-support containment and positivity of the pair remain subsequent steps. CHECKED at the full 905-target gate. |
| G33 | Lemma 4, Step D, one frequency for gain and cross bound / `FiniteWaveGain.lean` | Five theorems derive exact finite cross additivity, finite cross/energy limits, eventual quarter-mass energy gain and simultaneous source one-eighth relative cross bound at the same common frequency. | The mass is the explicit finite sum of amplitude squared times weighted cutoff square integrals. The energy lower bound includes zero mass; the final relative cross bound requires positive total mass. Source spectral/cutoff selection must still prove mass≥(1/(8d)) times the background trace deficit, which then yields the source 1/(32d) gain. This missing selection/trace bound is not silently assumed completed. Background continuity is only on the source closed cylinder. CHECKED at the full 905-target gate. |

## Averaging/finite-wave verification and source-family continuation

Run `49144422027` at `c81b1130` compiled the repaired velocity-continuity
module and the other five previously compiled modules. The spectral
partition reached a reserved-token parser error in one local eigenvalue
proof name; renaming that local binder and its uses changes no statement
or mathematical step. The checked count remains 905 pending the complete
953-target gate.

Run `49143871307` at `4d2f650b` compiled ScaledSpatialKernel,
FiniteWavePositivity, TorusCylinderIntegral, PartitionCutoffs and
WaveNormBridge. The continuity module had two folded-expression/rewrite
diagnostics; these are repaired by exposing ContinuousAt as its Tendsto
statement and orienting the inner-product symmetry rewrite explicitly.
AdaptedSpectralPartition was blocked before elaboration by an unavailable
tactic import, removed together with its unnecessary tactic use in the
elementary dimension inequality. All 48 statements remain unchanged; the
full checked count remains 905 pending the complete 953-target gate.

Run `49143203711`, job `151172681139`, at
`fa04c42d4bd2faf7ff40c6a43a7b7bf5c03d335f` passed the complete
library/Solution build, separate Challenge and all 905 explicit transitive
axiom reports at 17:55:35 UTC / 18:55:35 Berlin on 13 December 2026.
The artifact SHA-256, exact tested commit and every report were independently
verified against the unchanged 905-name audit list before expansion.
Exact evidence is in `verification/2026-12-13-averaging-and-finite-waves`.
E85/E86/G31–G33 are CHECKED. This verifies the actual definitions and their
stated inputs; it does not supply the still-missing source family or complete
Lemmas 3–5. The next 48 targets are DRAFT until the full 953-target gate passes.

| ID | Source passage / module | Actual statements | Source relationship and remaining work |
|---|---|---|---|
| E87 | Lemma 3, weak continuity at activation and weak convergence as scale vanishes / `VariableScaleVelocityContinuity.lean` | Seven candidates give fixed-test scalar and weak continuity of the actual average under continuous parameter families, the time specialization, exact weak activation trace, zero-scale identity, weak zero-scale limit and weak continuity of the original-prefix splice. | Only original weak continuity on nonnegative time and the every-time energy ceiling are assumed. Translation is moved onto the fixed Hilbert test; its strong continuity and the source norm bound yield the scalar continuity needed for dominated convergence. Parameter domains are first countable; the source specialization uses real parameters. No strong source path continuity, pointwise representative or weighted strong convergence is assumed or claimed. The clamped extension equals the source formula on the already proved source region. CHECKED at the full 953-target gate. |
| E88 | Lemma 3, actual scaled spatial mollifier for singular-moment testing / `ScaledSpatialKernel.lean` | Eighteen candidates construct the exact rescaling of the same normalized spatial bump, its full-lattice periodization and translated two-point kernel, with smoothness/compact support, nonnegativity, reflection symmetry, integrability and exact Euclidean/torus masses, plus translated continuity, symmetry and translation invariance. | The Euclidean factor is exactly inverse radius to the power d, identified with the actual Haar Jacobian. Every positive radius is allowed, including radii larger than the torus period; no small-chart condition is imposed. All natural dimensions are retained. The translated kernel is continuous for each fixed positive radius and tests actual singular measures; no signed-measure Bochner integral or pointwise velocity representative is introduced. Joint radius continuity, convolution identification and actual moment smoothing remain OPEN. CHECKED at the full 953-target gate. |
| G34 | Lemma 4, actual finite support and strict positivity / `FiniteWavePositivity.lean` | Nine candidates give actual Euclidean stress support, exact chart descent, simultaneous velocity/stress vanishing and single-index formulas, finite support/time containment, positivity from the active single wave, and one finite common frequency threshold from actual amplitude margins. | The unique active CUTOFF identifies both components, including points where its velocity vanishes while its stress does not. Outside all cutoffs both actual sums vanish and original pointwise positivity applies. Compact quotient cutoff images give the same support for all frequencies; arbitrary time-set containment includes the source open interval. The actual inverse-frequency remainder supplies positivity from fixed margins; selection of those source margins/families remains a separate construction. CHECKED at the full 953-target gate. |
| G35 | Lemma 4, closed-cylinder trace integral and volume normalization / `TorusCylinderIntegral.lean` | Eight candidates prove the closed coordinate/Euclidean cube quotient measure identities, the restricted time-product identity, genuine integrability transport, exact integral and Fubini identities, and the original relative-continuity/closed-cell specialization. | Null boundary faces allow the closed cube to replace the half-open fundamental cube; injectivity on its boundary is not asserted. The actual Euclidean volume is transported by the pinned volume-preserving ofLp map. No norm equality or unspecified normalization is assumed. The final statement needs only source closed-cylinder continuity and gives integrability plus the exact source iterated integral of the same field. Pure measure identities allow arbitrary time endpoints; the actual native cylinder needs b<c. CHECKED at the full 953-target gate. |
| G36 | Lemma 4, equation chiest and actual cutoff family / `PartitionCutoffs.lean` | One candidate constructs a single family indexed by the exact subtype of boxes of the supplied tagged source-cylinder partition: smooth compact cutoffs in their own open cells, range [0,1], disjoint topological supports, source unit chart and open time support, genuine whole-space weighted-square integrability and half-cell mass. | It uses the checked actual cutoff theorem independently on finitely many fixed cells, then retains that same family for every conclusion. The closed-cell boundaries cause no support overlap; the source relative closed cylinder is used only through the actual native box containment. The pure geometric result needs b<c, with b>0 reserved for the source half-line norm. No spectral data or mass-deficit conclusion is assumed or claimed. CHECKED at the full 953-target gate. |
| G37 | Lemma 4, Steps A–B, actual adapted spectral partition / `AdaptedSpectralPartition.lean` | One candidate constructs one tagged partition and same-index frozen velocities, Reynolds matrices, unit/perpendicular Euclidean vectors, positive eigenvalues, trace-average bounds and square-root amplitudes. Both quarter-amplitude margin and half-trace comparison hold on every whole closed cell. | A constructed time-clamp extends the source ContinuousOn fields before lifting; no global source regularity is added. Pointwise spectral data are chosen before the gauge neighborhoods and sampled at finitely many tags, so no regular eigenvector selection is assumed. The public eigenvalue has its eigen equation, positivity and sufficient trace bound; literal maximality is not additionally asserted. Native tags may lie on closed faces; actual cutoff interiors are disjoint and cover a.e. Pure geometry uses d>1 and b<c, without the later b>0 requirement. Cutoffs, mass summation and frequency remain subsequent choices. CHECKED at the full 953-target gate. |
| G38 | Lemma 4, identification with the source weighted norm / `WaveNormBridge.lean` | Four candidates identify the actual smooth-field L² squared norm, whole-time and support-restricted wave energy, the source nonnegative-time weighted norm square, and the support-restricted background cross pairing. | The existing smoothTestL2 embedding supplies the actual L² classes and a.e. representatives at every time. Genuine product integrability is a stated helper input, supplied by the actual finite-wave construction, before Fubini. The whole-real-time wave energy equals the paper's weighted norm only when the actual support is contained in nonnegative time. No energy bound or global background continuity is added to the source result. CHECKED at the full 953-target gate. |

## Actual source Lemma 4 assembly and smoothing continuation

Run `49145067659`, job `151178714340`, at
`45846c62f60fe0296374ebd7c4b88971948bb84d` passed the complete
library/Solution build, separate Challenge and all 953 transitive axiom
reports at 18:12:56 UTC / 19:12:56 Berlin on 13 December 2026.
The artifact SHA-256, exact tested commit and every report were independently
verified against the unchanged 953-name audit list before this expansion.
Evidence is in `verification/2026-12-13-spectral-family`.
The 38 targets below are DRAFT until the full 991-target gate passes.

| ID | Source passage / module | Actual statements | Source relationship and remaining work |
|---|---|---|---|
| G39 | Lemma 4, final trace-mass summation / `PartitionTraceMass.lean` | Three candidates prove strict positivity of the actual weighted trace integral, the finite cutoff mass lower bound by 1/(8d) times that exact integral, and positivity of the same cutoff mass. | Uses the same native tagged partition, its actual disjoint open cells and a.e. cover, exact Euclidean-to-torus cylinder integral, eigenvalue trace bound, amplitude square and selected cutoff half-mass. Integrability precedes all finite sum/integral comparisons. The nonstrict estimate needs no pointwise positive F; strict positivity is imposed only for the positive-mass conclusion. Pure geometry allows any b<c and d>0. Reserved local lambda identifiers were renamed before compilation without changing types. CHECKED at the full 991-target gate. |
| G40 | Full Lemma 4, local-oscillations / `LocalOscillation.lean` | `exists_local_oscillation` chooses actual smooth z and Z from the source continuous background, with compact support inside the open positive-time interval, symmetry, both linear equations, zero integrated trace, strict perturbed Reynolds positivity and exact 1/(32d) gain and 1/8 cross bound for those same witnesses. | One adapted spectral partition is chosen before one actual cutoff family; its proved trace-mass bound and amplitude margins precede the common frequency. No cell family, margin, mass bound, limit estimate or analytic frequency conclusion is assumed. The actual smoothTestL2 path gives the source weighted norm. Only relative continuity on the closed source cylinder is required. All-time linear identities and genuine weighted integrability strengthen the source conclusions. d>1 and 0<b<c are retained. The final theorem and all its dependencies are CHECKED at the full 991-target gate, closing Lemma 4 under the recorded conventions. |
| E89 | Lemma 3, joint regularity of actual spatial smoothing tests / `ScaledSpatialKernelContinuity.lean` | Six candidates establish actual joint positive-radius Euclidean and periodized kernel continuity, joint radius/center/y continuity, the unchanged continuous-test embedding, continuity in its uniform norm, and continuity of the actual integral against every fixed finite signed measure. | A uniform compact ball near each radius supplies local finiteness of the lattice translates; the product open quotient map descends finite-sum continuity. All natural dimensions and all positive radii are retained. No continuous canonical torus representative, absolute continuity of the signed measure or assumed parameter regularity is used. Varying-time moment integration and pointwise velocity identification remain separate. CHECKED at the full 991-target gate. |
| G41 | Lemmas 4–5, actual linear weak-equation bridge / `SmoothLinearWeakEquation.lean` | Ten candidates construct signed matrix densities and the actual smooth-field solenoidal path; prove set evaluation, pairings, weak measurability, genuine matrix-divergence integration by parts, path continuity/support, the actual L² pairing derivative, separate integrability of both weak terms and the original residual with zero initial datum. One local projection selects the existing matrix norm structure. | The final theorem uses the actual smooth z,Z, div z=0 and time derivative plus matrix divergence zero, with time supports in Ioo a c and 0<a<c. It accepts all original smooth vector tests, including nonzero initial values; the perturbation's vanishing trace is explicitly proved. No weak-equation premise or positivity of the perturbation moment is inserted. Pointwise equations imply the existing signed-measure residual through genuine integration by parts and the fundamental theorem. All natural dimensions are retained. Independent AI source review found no mathematical gap. CHECKED at the full 991-target gate. |
| E90 | Lemma 3, actual Jensen estimate / `VariableScaleVelocityJensen.lean` | Six candidates and one probability-measure instance realize the same normalized kernel as a genuine probability measure, identify its actual integrals, establish sample/squared-sample integrability, and prove Jensen for the actual Bochner average, including the exact unclamped source-time integrand. | The Hilbert variance identity proves the estimate after genuine integrability, using only source weak continuity and the every-time energy ceiling. Torus translation is an actual isometry. No pointwise spatial representative or strong source path continuity is assumed. This is the pointwise-in-time Jensen bound, not yet weighted strong convergence. All natural dimensions and original nonnegative source parameter range are retained. CHECKED at the full 991-target gate. |
| E91 | Lemmas 3 and 5, actual signed density/Reynolds positivity bridge / `MatrixDensityPositivity.lean` | Ten candidates identify actual quadratic and trace masses, prove density symmetry/subtraction and PSD measure positivity, identify the existing velocityMoment from an explicit a.e. continuous representative, and transfer pointwise Reynolds positivity to the actual signed-measure defect. | Every measurable spatial set is retained and integrability is proved before finite contraction identities. The generic L² class explicitly carries its a.e. representative relation; the continuousFieldL2 specialization proves that relation from the actual embedding. The defect trace is matrix trace minus the genuine Euclidean squared norm. No zero mean, dimension restriction, PSD-measure conclusion or unproved representative substitution is assumed. These are construction bridges and do not alone complete Lemma 3 or the successor theorem. CHECKED at the full 991-target gate. |

### 991-target elaboration pass

Run `49145745816` at `ab611843` isolated four proof-elaboration issues.
The trace-mass theorem is split into typed private cell and partition
integral lemmas to stay within the unchanged heartbeat limit. Kernel
continuity now fixes the smoothness order before taking continuity. The
smooth weak-equation proof gives its real inner-product continuity an
explicit type. The Jensen variance proof now exposes the CLM pairing and
pointwise/integral algebra through typed intermediate equalities. These
repairs preserve all 38 public statements, source constants and witnesses.
The dependent final Lemma 4 and density-positivity modules were skipped
until their prerequisites compile. The complete checked count remains 953.

Run `49146309132` at `bd041a1b` compiled PartitionTraceMass, the full
LocalOscillation witness theorem, ScaledSpatialKernelContinuity and
SmoothLinearWeakEquation. The remaining repairs qualify anonymous
matrix contractions explicitly, pass the exact displayed density fields
to the set/trace integral lemmas, and expand probability mass through its
standard measure-real definition. All mathematical types remain unchanged.
The full 991-target build/audit is still required before marking Lemma 4
complete or increasing the checked declaration count.

Run `49147046521` at `89eacae3` compiled the actual Jensen module.
The density proof had only a pointwise real-order elaboration and one
redundant tactic after a completed trace identity. An explicit scalar
inequality and removal of that trailing tactic repair them without any
statement, constant, witness or option change. The full gate remains 991.

## Checked full local oscillation and actual smoothing bridges

Run `49147387885`, job `151186130425`, at
`4e0c183b793017768902937b922a372af6381f0a` passed the complete
library/Solution build, separate Challenge and all 991 explicit transitive
axiom reports at 18:34:40 UTC / 19:34:40 Berlin on 13 December 2026.
Artifact `16690357333` and SHA-256
`199c35b3b2ecab7a3a3c95c880b00d687bf24fc07f7cda5441707e3f9db5c8fb`
were independently verified. The exact commit and every report agree with
the unchanged 991-name audit list and independent parser output. Evidence:
`verification/2026-12-13-local-oscillation`. G39/G40/E89/G41/E90/E91 are
CHECKED. In particular, G40 closes the full source Lemma 4, with one pair
of actual fields and the exact source constants. Lemmas 1, 2 and 4 are
complete; Lemmas 3/5 and Theorem 1 remain OPEN. AI source comparison does
not constitute author or human Lean review.

The following 76 targets are CHECKED at the full 1067-target gate, commit
`db20fcba644354375d363eaca0c88079609264fe`, run `49151369657`.
Every listed declaration is in namespace `AdmissibleEuler`, with the
additional module namespace shown in its fully qualified name.

| ID | Source passage / module and Lean declarations | Actual statement relationship | Differences, proof and remaining work |
|---|---|---|---|
| E92 | Lemma 3, weighted approximation / `BoundedEnergyTimeAverage.lean`; `AdmissibleEuler.BoundedEnergyTimeAverage.integrable_exp_mul_affineTimeChange`, `AdmissibleEuler.BoundedEnergyTimeAverage.integral_changeVariables`, `AdmissibleEuler.BoundedEnergyTimeAverage.integral_le_convex_bound`, `AdmissibleEuler.BoundedEnergyTimeAverage.integral_le_sharp_error`, `AdmissibleEuler.BoundedEnergyTimeAverage.integral_le_error` | Five targets prove genuine integrability, the exact affine Jacobian, and sharp/coarser exponential weighted upper bounds for the same scalar q with 0≤q≤B on Ici a. For c≥1 the final error is at most B(c−1)exp(−a). | A real activation time is allowed; source a≥0 is a specialization. The bounded-energy hypothesis is essential. No bounded positive-dilation operator on unrestricted exponentially weighted L² is asserted. Expanded replacement argument for the source approximation step; exact change-of-variables precedes comparison. CHECKED at the 1067-target gate. |
| E93 | Lemma 3(e), actual averaged norm / `VariableScaleWeightedBound.lean`; `AdmissibleEuler.variableScaleVelocity_weighted_tail_integrable`, `AdmissibleEuler.variableScaleVelocity_weighted_tail_le`, `AdmissibleEuler.variableScaleVelocity_splice_weightedNormSq_le` | Three targets derive genuine weighted-tail integrability and the bound Q_h≤Q+2Eh exp(−a), both on the tail and for the exact original-prefix splice. | Same actual normalized probability kernel, translated L² path, a≥0,h≥0, source weak continuity and every-time energy ceiling. Fubini uses established joint strong measurability and an actual integrable majorant. Kernel support supplies c=1+hτ with 0<τ<1; no assumed operator bound or representative. CHECKED at the 1067-target gate. |
| E94 | Lemma 3(a),(e), actual splice and integrated weak convergence / `VariableScaleWeightedCross.lean`; `AdmissibleEuler.variableScaleVelocitySplice_zero_scale`, `AdmissibleEuler.variableScaleVelocitySplice_weak_continuousOn`, `AdmissibleEuler.kineticEnergy_variableScaleVelocitySplice_le`, `AdmissibleEuler.variableScaleVelocitySplice_memLp`, `AdmissibleEuler.variableScaleVelocitySplice_weightedCross_integrable`, `AdmissibleEuler.variableScaleVelocitySplice_weightedCross_continuous`, `AdmissibleEuler.variableScaleVelocitySplice_weightedCross_tendsto` | Seven targets give zero-scale equality, weak splice continuity, every-time energy, actual weighted MemLp, cross integrability, continuity in scale and convergence of the exact cross pairing to the original weighted norm square. | The fixed Hilbert test is v(t) at each time; weak convergence plus the energy bound gives domination by 2E exp(−t). Arbitrary real scales are allowed for weak/cross continuity under the existing clamp, strengthening the source positive-scale specialization. Strong path continuity and pointwise spatial representatives are absent. CHECKED at the 1067-target gate. |
| E95 | Lemma 3(e),(f), weighted norm identities / `WeightedPairing.lean`; `AdmissibleEuler.weightedVelocityL2_integrable_weighted_inner`, `AdmissibleEuler.weightedVelocityL2_inner_eq_integral`, `AdmissibleEuler.weighted_inner_integrable_of_memLp`, `AdmissibleEuler.weightedPathL2_inner_eq_integral`, `AdmissibleEuler.weightedPathL2_add`, `AdmissibleEuler.weightedNormSq_sub_eq` | Six targets identify actual weighted Hilbert inner products and integrals, construct the sum class, and give the exact polarization formula for weightedNormSq(u−v). | The hypotheses are actual weighted MemLp of both supplied paths. Genuine inner-product integrability and the withDensity measure identity precede algebra. This general Hilbert-space bridge specializes to the source velocity classes; it assumes no continuity or pointwise representative substitution. CHECKED at the 1067-target gate. |
| E96 | Lemma 3(e), strong weighted approximation / `VariableScaleWeightedConvergence.lean`; `AdmissibleEuler.variableScaleVelocitySplice_weightedNormSq_sub_tendsto`, `AdmissibleEuler.variableScaleVelocitySplice_weightedL2_distance_tendsto_zero`, `AdmissibleEuler.exists_variableScaleVelocitySplice_weighted_close` | Three targets prove the exact squared difference tends to zero through positive scales, the actual weighted-L² class distance tends to zero, and existence of one 0<h<δ with that distance below ε. | Uses only source weak continuity, every-time energy ceiling and a≥0. Exact polarization, E93 and E94 give a nonnegative difference square bounded by a quantity tending to zero. This replaces the source intermediate pointwise Lebesgue differentiation argument with an integrated norm argument and proves the same required weighted conclusion. Original input, activation and kernel witnesses are fixed. No corrected moment, full smoothing subsolution or seven-conclusion parameter choice is yet supplied. CHECKED at the 1067-target gate. |
| E97 | Lemma 3, principal signed-moment convolution / `VariableScaleMoment.lean`; `AdmissibleEuler.variableScaleMomentRadius_continuous`, `AdmissibleEuler.variableScaleMomentTimeWeight_continuous`, `AdmissibleEuler.variableScaleMomentTimeWeight_eq_zero_of_time_gt`, `AdmissibleEuler.variableScaleMomentIntegrand_aemeasurable`, `AdmissibleEuler.variableScaleMomentIntegrand_integrable`, `AdmissibleEuler.variableScaleMomentEntry_continuous`, `AdmissibleEuler.IsSubsolution.moment_entry_variation_bound`, `AdmissibleEuler.IsSubsolution.variableScaleMomentIntegrand_integrable`, `AdmissibleEuler.IsSubsolution.variableScalePrincipalMoment_continuous` | Nine targets define and regularize the actual source-time integral with weight r⁻¹α((s−t)/r)(1+h((s−t)/r)), r=h(t−a)>0, and the same translated spatial kernel. They prove joint continuity and genuine integrability from weak moment measurability and entry variation bounds, and discharge those inputs for an actual IsSubsolution. | Positive scales and t>a use open-interval subtypes. Singular signed moments are tested against continuous kernels; no variation-norm Bochner integral or density is introduced. A compact parameter neighborhood supplies a common forward-time endpoint and an integrable scalar dominator. The source τ formula, corrected velocity cross term, equation and positivity are separate obligations; this is only the principal component. CHECKED at the 1067-target gate. |
| G42 | Lemma 5, closure under the actual localized perturbation / `SmoothSubsolutionPerturbation.lean`; `AdmissibleEuler.SmoothSubsolutionPerturbation.residual_add`, `AdmissibleEuler.SmoothSubsolutionPerturbation.isSubsolution_add` | Two targets prove exact residual addition and full IsSubsolution preservation for v+z and V+Z dx with the same initial datum and generalized energy. | The actual base subsolution, smooth support-localized linear perturbation, zero trace, explicit local continuous representatives/density identities, and pointwise new Reynolds PSD are inputs. Inside the cylinder actual a.e. representatives and density positivity apply; outside both perturbations vanish. All weak terms are genuinely integrable. This expands the closure claim and does not assume or construct the quantitative successor or missing Lemma 3 fields. CHECKED at the 1067-target gate. |
| G43 | Lemma 3, spatial convolution at every positive radius / `PeriodizationIntegral.lean`; `AdmissibleEuler.PeriodizationIntegral.periodicSum_continuous`, `AdmissibleEuler.PeriodizationIntegral.periodize_continuous_of_continuous`, `AdmissibleEuler.PeriodizationIntegral.integrable_periodize_of_continuous`, `AdmissibleEuler.PeriodizationIntegral.integral_periodize_eq_of_continuous` | Four new targets extend the actual lattice-sum continuity, quotient continuity, integrability and exact Euclidean-to-torus integral identity to continuous compactly supported input with a complete real normed target. | The previously checked smooth-input public signatures are preserved. Only the private integral proof is generalized to continuity. Full-lattice local finiteness and the actual quotient/fundamental-domain measure identities are retained; overlaps and Hilbert-valued translation integrands are allowed. L implies the smooth source specialization; no small support or radius premise is inserted. CHECKED at the 1067-target gate. |
| E98 | Lemma 3(b), exact spatial kernel velocity / `SpatialKernelVelocity.lean`; `AdmissibleEuler.spatialKernelVelocityTestL2_continuous`, `AdmissibleEuler.spatialKernelVelocity_joint_continuous`, `AdmissibleEuler.spatialKernelVelocity_continuous_of_weak_bounded`, `AdmissibleEuler.spatialKernelVelocityMap_continuous`, `AdmissibleEuler.spatialKernelVelocity_coordinate_integral`, `AdmissibleEuler.spatialTranslationIntegrand_integrable`, `AdmissibleEuler.spatialTranslationAverage_inner`, `AdmissibleEuler.spatialTranslationAverage_norm_le`, `AdmissibleEuler.spatialKernelVelocityL2_eq_translationAverage`, `AdmissibleEuler.spatialTranslationAverage_coeFn_ae` | Ten targets construct genuine Hilbert kernel tests and the pointwise continuous Euclidean field, prove bounded weak-input continuity, identify coordinate integrals, and show its actual L² class equals the Bochner translation average for every positive radius and actual L² input. | The continuous-input identity follows from Haar translations and Fubini; actual dense continuous fields and continuity extend it to arbitrary L². Continuous full-lattice periodization supplies the exact radius Jacobian. Changes of representatives use proved a.e. equalities and measure-preserving translation. No mean condition, chart restriction or joint source-time representative is assumed. Independent AI review found no mathematical or source gap. CHECKED at the 1067-target gate. |
| E99 | Lemma 3, corrected-equation inverse tests / `MovingAffineTests.lean`; `AdmissibleEuler.MovingAffineTests.movingAffineTest_isSmoothSpaceTime`, `AdmissibleEuler.MovingAffineTests.spatialDerivative_movingAffineTest`, `AdmissibleEuler.MovingAffineTests.hasDerivAt_movingAffineTest`, `AdmissibleEuler.MovingAffineTests.timeDerivative_movingAffineTest`, `AdmissibleEuler.MovingAffineTests.movingAffineTest_hasUpperTimeCutoff`, `AdmissibleEuler.MovingAffineTests.movingAffineTest_zero_of_le`, `AdmissibleEuler.MovingAffineTests.movingAffineTest_initial_eq_zero`, `AdmissibleEuler.MovingAffineTests.timeDerivative_movingAffineTest_eq_advection`, `AdmissibleEuler.MovingAffineTests.spatialDivergence_movingAffineTest`, `AdmissibleEuler.MovingAffineTests.movingAffineTest_isSmoothVectorTest`, `AdmissibleEuler.MovingAffineTests.movingAffineTest_isDivergenceFreeTest` | Eleven targets define the literal inverse affine-time and moving torus pullback, prove genuine smoothness/derivative chain rules, translated divergence, upper/lower cutoff behavior, zero initial trace and membership in the original smooth/divergence-free test classes. | The temporal derivative is exactly c⁻¹(∂tφ−D_xφ b) at the inverse-transformed point. Algebraic derivative statements permit all real c; source cutoff transport needs c>0 and nonnegative-time solenoidality uses a≥0,c≥1. No negative-time divergence premise is added. Source c=1+hτ,b=h z is a specialization. The transformed rough weak equation remains to be proved from these tests. CHECKED at the 1067-target gate. |
| E100 | Lemma 3, singular spatial-moment mass and positivity / `SpatialMomentRegularization.lean`; `AdmissibleEuler.SpatialMomentRegularization.signedKernelPairing_integrable`, `AdmissibleEuler.SpatialMomentRegularization.signedKernelPairing_integral`, `AdmissibleEuler.SpatialMomentRegularization.smoothedMatrix_positiveRadius_continuous`, `AdmissibleEuler.SpatialMomentRegularization.smoothedMatrix_continuous`, `AdmissibleEuler.SpatialMomentRegularization.smoothedMatrix_symmetric`, `AdmissibleEuler.SpatialMomentRegularization.smoothedMatrix_posSemidef`, `AdmissibleEuler.SpatialMomentRegularization.smoothedMatrix_trace_integrable`, `AdmissibleEuler.SpatialMomentRegularization.smoothedMatrix_trace_integral` | Eight targets use the actual signed-measure pairing with K_r to prove radius/spatial continuity, symmetry, pointwise PSD from setwise measure PSD, genuine signed-pairing/trace integrability and exact total signed/trace mass preservation. | All finite signed measures, including singular parts, are retained. The continuous-test-valued kernel is genuinely Bochner integrable and its integral is the constant one; the pairing functional commutes with it. Quadratic positivity is derived through the exact positive directional finite measure. There is no density or signed-measure-valued Bochner premise. Independent AI source review passed. CHECKED at the 1067-target gate. |
| E101 | Lemma 3(b), actual jointly continuous velocity / `VariableScaleVelocityField.lean`; `AdmissibleEuler.variableScaleVelocitySpatialMap_joint_continuous`, `AdmissibleEuler.variableScaleVelocityFieldIntegrand_integrable`, `AdmissibleEuler.variableScaleVelocityFieldMap_continuous`, `AdmissibleEuler.variableScaleVelocityField_joint_continuous`, `AdmissibleEuler.variableScaleVelocityField_eq_time_integral`, `AdmissibleEuler.continuousFieldL2_variableScaleVelocityField`, `AdmissibleEuler.variableScaleVelocity_coeFn_eq_field_ae`, `AdmissibleEuler.variableScaleVelocityField_source_time_integral` | Eight targets construct the continuous-spatial-field-valued time average, prove genuine integrability and joint continuity, identify its actual continuousFieldL2 class with the EXISTING variableScaleVelocity, and obtain the same every-time a.e. representative and unclamped source τ formula. | Only the original source weak continuity and every-time energy bound are used. Compact spatial currying and compact time support give continuity/integrability in C(T,V). The actual toLp and subtypeL maps commute with the integrals, and genuine product Fubini recovers the original Bochner average exactly. For a≥0 the clamp vanishes on the kernel support. This establishes the drafted velocity half of (b), not corrected-moment continuity/equation or full Lemma 3. CHECKED at the 1067-target gate. |

### 1067-target first elaboration pass

Run `49148237827`, job `151188859492`, at `1a7a84036f4becc59a3f1d41daa9a8b3d6314db5`
compiled WeightedPairing and the continuous PeriodizationIntegral extension.
The remaining diagnostics concerned a pinned interval-integrability spelling,
explicit scalar-function normalization, the identity scalar action in a signed
pairing linear map, source-time generic argument inference, and moving-test
composition/CLM derivative elaboration. Two continuity proofs exhausted the
default heartbeat budget while inferring their ambient spaces. Typed maps,
source dimensions and private fixed-parameter helpers resolve those inference
paths; no heartbeat, transparency or global-instance override is added.
The localized perturbation proof now keeps its zero initial term at the
actual VelocityL2 level rather than unfolding the a.e. representative.
Every public mathematical statement, source constant and common witness is
unchanged. The full checked count remains 991 pending the complete 1067 gate.

Run `49149133264`, job `151191716015`, at `f67f71a2e803f1895c1fa509b05b75042e89e5fb`
compiled the bounded-energy time estimate, actual weighted cross limit,
continuous principal signed moment, full smooth-perturbation subsolution
closure, and singular spatial-moment regularization. WeightedPairing and
continuous periodization were already compiled. The new weighted bound
needed exact clamp/affine and endpoint expression normalization. The moving
test had one pointwise-function subtraction conversion. Remaining spatial
continuity timeouts were addressed by constructing each composition before
conversion to its displayed lambda and by explicitly exposing the Euclidean
coordinate goal. Its coordinate-integral proof uses a typed equality step.
No mathematical type or proof option changes; the full gate remains 1067,
and the complete checked checkpoint remains 991.

Run `49149787636`, job `151193804924`, at `c3406760c46f941e64a342f9d27b754648b2b00e`
compiled the actual weighted smoothing norm bound and the inverse moving-affine
tests. All spatial-velocity continuity timeouts were resolved without changing
options; the sole remaining module error was private proof visibility inside
a public continuous-map definition, fixed by an explicit proof block.
The strong weighted convergence module reached its final norm/scale-selection
statements and needed only explicit composition simplification and a typed
eventual positive-scale membership. All mathematical types remain unchanged.
The complete 1067-target gate, including the continuous velocity representative
and full axiom audit, is still required; 991 is the verified count.

Run `49150366297`, job `151195646989`, at `d9c71e3cfa9056368699833e7e79173fd891ef74`
compiled the actual strong weighted convergence and the exact spatial
kernel/L2 translation-average identity. The final velocity-field module
was reached for the first time. Its compact-support proof now explicitly
identifies zero continuous maps and bounds time support by `[0,1]`, avoiding
an overloaded scalar-action inference timeout; its toLp/Fubini step exposes
the exact applied scalar-multiple function before rewriting. All eight public
statements are unchanged. No proof options or axioms changed. The complete
1067-target gate is still required before increasing the checked count.

## Checked actual weighted smoothing and continuous velocity

Run `49151369657`, job `151198789601`, at
`db20fcba644354375d363eaca0c88079609264fe` passed the full library/Solution,
separate Challenge and all 1067 transitive axiom reports at
19:12:24 UTC / 20:12:24 Berlin on 13 December 2026. Artifact `16691014517`
has independently verified SHA-256
`12d010a3fc94ebe6503a60f5e1e40c662e076cc3a7d4f85d902d359894161369`.
Every report and the exact commit match the unchanged 1067-name audit list
and independent parser output. Evidence is in
`verification/2026-12-13-weighted-smoothing`. E92-E101/G42-G43 are CHECKED.
The final compiler repairs changed no statement, constant, source hypothesis,
common witness or proof option. This closes the actual weighted strong
approximation and continuous velocity representation, but not the complete
corrected smoothing subsolution or whole source Lemma 3. Lemmas 1, 2 and 4
remain complete; Lemmas 3/5 and Theorem 1 remain OPEN. AI review is not human
review. Only after independent evidence verification was the audit expanded.

## Actual corrected smoothing and moving weak-equation candidates

The following 104 declarations in fifteen modules are DRAFT until the complete
1171-target gate passes. They preserve the same input paths, fixed normalized
product bump, actual signed moments, and actual weighted L2 classes. The full
source Lemma 3 and the main existence theorem remain open at this checkpoint.

| ID | Source passage / module and Lean declarations | Actual statement relationship | Differences, proof and remaining work |
|---|---|---|---|
| E102 | Lemma 3, symmetric spatial correction / `WeightedSpatialKernel.lean`; `AdmissibleEuler.weightedSpatialKernel_contDiff`, `AdmissibleEuler.weightedSpatialKernel_hasCompactSupport`, `AdmissibleEuler.weightedSpatialKernel_integrable`, `AdmissibleEuler.weightedSpatialKernel_odd`, `AdmissibleEuler.weightedSpatialKernel_integral_eq_zero`, `AdmissibleEuler.weightedSpatialKernel_positiveRadius_continuous`, `AdmissibleEuler.periodizedWeightedSpatialKernel_positiveRadius_continuous`, `AdmissibleEuler.periodizedWeightedSpatialKernel_integrable`, `AdmissibleEuler.periodizedWeightedSpatialKernel_odd`, `AdmissibleEuler.periodizedWeightedSpatialKernel_integral_eq_zero`, `AdmissibleEuler.translatedWeightedSpatialKernel_positiveRadius_continuous`, `AdmissibleEuler.translatedWeightedSpatialKernel_antisymmetric`, `AdmissibleEuler.translatedWeightedSpatialKernel_integrable`, `AdmissibleEuler.translatedWeightedSpatialKernel_center_integrable`, `AdmissibleEuler.translatedWeightedSpatialKernel_integral_eq_zero`, `AdmissibleEuler.translatedWeightedSpatialKernel_integral_center_eq_zero`, `AdmissibleEuler.translatedWeightedSpatialKernel_translate`, `AdmissibleEuler.translatedWeightedSpatialKernelMap_apply`, `AdmissibleEuler.translatedWeightedSpatialKernelMap_continuous` | The literal Euclidean vector kernel is the scalar scaled bump multiplied by q/r. Its full-lattice periodization is then translated on the torus. Nineteen targets establish smoothness at fixed scale, compact support, positive-radius joint continuity, oddness, genuine integrability, zero vector mass, common-translation invariance, and uniform continuous-map continuity. | The factor (q+n)/r is retained inside every lattice summand; no canonical torus difference is substituted. Every positive radius is allowed, including overlapping lattice translates. The actual compact product bump is the fixed permitted source kernel; all zero-mass identities are justified before use. This constructs the source correction kernel without assuming a velocity representative. DRAFT. |
| E103 | Lemma 3(c), directional covariance bound / `WeightedSpatialKernelBound.lean`; `AdmissibleEuler.weightedSpatialKernel_norm_le_half`, `AdmissibleEuler.periodizedWeightedSpatialKernel_norm_le_half`, `AdmissibleEuler.translatedWeightedSpatialKernel_norm_le_half`, `AdmissibleEuler.translatedWeightedSpatialKernel_norm_le` | Four targets prove the sharp actual vector bound norm Gamma <= K/2 and its weaker source bound norm Gamma <= K, before and after full periodization and translation. | The fixed source bump is supported in the half-radius ball, yielding a stronger bound than the unit-ball source requires. Finite lattice support and the triangle inequality preserve the same scalar kernel on the right. No small-radius chart restriction or missing translate is used. DRAFT. |
| E104 | Lemma 3, actual symmetric velocity correction / `SpatialVelocityCorrection.lean`; `AdmissibleEuler.spatialVelocityCorrectionTestL2_continuous`, `AdmissibleEuler.spatialVelocityCorrection_joint_continuous`, `AdmissibleEuler.spatialVelocityCorrection_continuous_of_weak_bounded`, `AdmissibleEuler.spatialVelocityCorrection_continuous`, `AdmissibleEuler.spatialVelocityCorrection_coordinate_integral`, `AdmissibleEuler.spatialVelocityCorrection_symmetric`, `AdmissibleEuler.spatialVelocityCorrection_coordinate_integrable`, `AdmissibleEuler.spatialVelocityCorrection_coordinate_integral_eq_zero`, `AdmissibleEuler.spatialVelocityCorrection_trace_integrable`, `AdmissibleEuler.spatialVelocityCorrection_trace_integral_eq_zero` | Ten targets construct the literal matrix correction by Hilbert pairings of the original L2 velocity against continuous vector-kernel tests. They prove joint continuity, continuity for weak bounded input paths, the genuine coordinate integral formula, symmetry, spatial integrability, and zero entry and trace integrals. | No external h factor is included in this object. The source correction is later subtracted with exactly coefficient h. This works for arbitrary actual L2 classes and positive radii, with no jointly measurable pointwise time representative. Continuous-map-valued kernel integrals and Hilbert pairing commute only after genuine integrability. DRAFT. |
| E105 | Lemma 3, correction and moving-frame equation identification / `SpatialVelocityCorrectionAverage.lean`; `AdmissibleEuler.weightedSpatialTranslationIntegrand_integrable`, `AdmissibleEuler.weightedSpatialTranslationAverage_inner`, `AdmissibleEuler.spatialVelocityCorrection_eq_translationAverage_ae` | Three targets give genuine Bochner integrability and pairing commutation for the literal beta(z) z_i weighted translation average, and identify the same continuous symmetric correction with its actual L2 averages almost everywhere in space. | Continuous fields establish the identity first and their genuine dense image in L2 extends it to all actual velocities. Full-lattice vector periodization and the r^d Haar Jacobian retain every radius and the actual z coordinate. No joint pointwise representative or assumed convolution identity appears. DRAFT. |
| E106 | Lemma 3(c),(d), isotropic normalization / `TraceNormalization.lean`; `AdmissibleEuler.TraceNormalization.traceDiscrepancy_continuous`, `AdmissibleEuler.TraceNormalization.normalizedMoment_continuous`, `AdmissibleEuler.TraceNormalization.normalizedMoment_symmetric`, `AdmissibleEuler.TraceNormalization.trace_normalizedMoment`, `AdmissibleEuler.TraceNormalization.half_trace_integral_normalizedMoment`, `AdmissibleEuler.TraceNormalization.isotropicDensity_pairing`, `AdmissibleEuler.TraceNormalization.isotropicDensity_spatialDerivative_pairing_zero`, `AdmissibleEuler.TraceNormalization.normalizedMoment_reynolds_posDef`, `AdmissibleEuler.TraceNormalization.scalar_gap_of_small_scale` | Nine targets define delta=E-half integral trace A and the literal normalized field A+(2 delta/d)I. They prove continuity, symmetry, exact pointwise and integrated trace identities, zero divergence-free test pairing of the isotropic density, and strict positivity from the displayed covariance and scalar gap. | These are explicit normalization implications for supplied fields, not a smoothed subsolution existence theorem. Positive dimension is required when dividing by d. The scalar smallness theorem uses exactly h<min(1,slack/(2E+d)) and delta>=slack-hE; no arbitrary positive matrix margin is assumed. The actual covariance is supplied by E113. DRAFT. |
| E107 | Lemma 3(c), integrated scalar covariance / `KernelCovariance.lean`; `AdmissibleEuler.KernelCovariance.integrated_covariance_nonneg` | The single general measure-space theorem proves the source centered-square lower bound for k>=0, integral k=1, integral g=0, abs g<=k N, and genuinely integrable k,g,ku,ku^2,gu. | The proof uses the polynomial Young inequality, splitting k=0 from k>0, and never divides the actual vector kernel by a possibly zero scalar kernel. N>=0 and all integrability inputs are explicit here and discharged for the actual spatial kernels in E108. This expanded scalar argument preserves the source covariance conclusion. DRAFT. |
| E108 | Lemma 3(c), spatial covariance with singular moment defect / `SpatialCovariance.lean`; `AdmissibleEuler.SpatialCovariance.spatialKernelVelocity_inner_integral`, `AdmissibleEuler.SpatialCovariance.smoothedVelocityMoment_quadratic`, `AdmissibleEuler.SpatialCovariance.spatialVelocityCorrection_quadratic`, `AdmissibleEuler.SpatialCovariance.velocity_covariance_posSemidef`, `AdmissibleEuler.SpatialCovariance.moment_covariance_posSemidef` | Five targets identify actual directional velocity, moment and symmetric correction integrals, derive the spatial velocity covariance, and prove PSD(smoothed V-h correction+h^2 I-w tensor w) from the actual signed-measure defect positivity. | The spatial velocity is exactly the previously constructed continuous representative of the L2 translation average. The kernel bound and zero vector mass supply E107. Smoothing the genuine possibly singular positive defect gives the final matrix inequality. Actual Euclidean inner products and squared norms are used, not the Pi norm. No moment density, source time regularity or covariance conclusion is an input. DRAFT. |
| E109 | Lemma 3(d), source-time substitution and trace discrepancy / `VariableScaleMomentTrace.lean`; `AdmissibleEuler.variableScaleMomentEntry_source_time_integral`, `AdmissibleEuler.variableScaleMomentIntegrand_prod_integrable`, `AdmissibleEuler.variableScaleMomentEntry_integrable`, `AdmissibleEuler.variableScaleMomentEntry_mass_integral`, `AdmissibleEuler.IsSubsolution.variableScaleMomentEntry_source_time_integral`, `AdmissibleEuler.IsSubsolution.variableScalePrincipalMoment_trace_integrable`, `AdmissibleEuler.IsSubsolution.variableScalePrincipalMoment_trace_integral`, `AdmissibleEuler.IsSubsolution.variableScalePrincipalMoment_trace_source_integral`, `AdmissibleEuler.IsSubsolution.variableScalePrincipalMoment_trace_le` | Nine targets derive the exact source tau formula with coefficient alpha(tau)(1+h tau), genuine source-time/spatial product integrability, entry spatial-mass identities, and the same principal moment trace formula. Actual tail half-trace <= E-slack gives integral trace <= 2(E-slack+hE). | The substitution s=t+r tau cancels the exact r^-1 factor, with r=h(t-a)>0. Positive affine quasi-measure preservation transports the original a.e. moment bounds. Genuine variation estimates precede Fubini, and all signed/singular masses are retained. The final estimate does not add a sign restriction on slack. DRAFT. |
| E110 | Lemma 3, actual time-averaged correction / `VariableScaleVelocityCorrection.lean`; `AdmissibleEuler.variableScaleVelocityCorrectionSpatialMap_joint_continuous`, `AdmissibleEuler.variableScaleVelocityCorrectionIntegrand_integrable`, `AdmissibleEuler.variableScaleVelocityCorrectionMap_continuous`, `AdmissibleEuler.variableScaleVelocityCorrection_joint_continuous`, `AdmissibleEuler.variableScaleVelocityCorrection_eq_time_integral`, `AdmissibleEuler.variableScaleVelocityCorrection_source_time_integral`, `AdmissibleEuler.variableScaleVelocityCorrection_prod_integrable`, `AdmissibleEuler.variableScaleVelocityCorrection_symmetric`, `AdmissibleEuler.variableScaleVelocityCorrection_coordinate_integrable`, `AdmissibleEuler.variableScaleVelocityCorrection_coordinate_integral_eq_zero`, `AdmissibleEuler.variableScaleVelocityCorrection_trace_integrable`, `AdmissibleEuler.variableScaleVelocityCorrection_trace_integral_eq_zero` | Twelve targets define the actual alpha-weighted Bochner integral in continuous torus matrix fields. They prove joint continuity, genuine time and product integrability, exact clamped and unclamped source-time formulas, symmetry, and zero spatial mass for every entry and the trace. | Only original weak continuity and the every-time energy ceiling are used. The max(0,s) extension is removed on the support of the same time bump when a>=0. The object has no h factor; the same later corrected moment subtracts h times it. There is no separate chosen pointwise source representative. DRAFT. |
| E111 | Lemma 3(b)-(d), same corrected and normalized fields / `VariableScaleCorrectedMoment.lean`; `AdmissibleEuler.IsSubsolution.variableScaleCorrectedMoment_continuous`, `AdmissibleEuler.IsSubsolution.variableScaleCorrectedMoment_symmetric`, `AdmissibleEuler.IsSubsolution.variableScaleCorrectedMoment_trace_integral`, `AdmissibleEuler.IsSubsolution.variableScaleCorrectedMoment_discrepancy_ge`, `AdmissibleEuler.IsSubsolution.variableScaleNormalizedMoment_continuous`, `AdmissibleEuler.IsSubsolution.variableScaleNormalizedMoment_symmetric`, `AdmissibleEuler.IsSubsolution.variableScaleNormalizedMoment_half_trace`, `AdmissibleEuler.IsSubsolution.variableScaleNormalizedMoment_posDef_of_covariance` | Eight targets combine principal minus h times the actual correction, prove its continuity/symmetry and unchanged integrated trace, derive delta>=slack-hE, and obtain the exact normalized trace E. The final positivity bridge explicitly takes covariance for that same field. | All objects are literal combinations of E97/E109/E110 and E106. No independent smoothing witnesses are substituted between conclusions. The conditional covariance premise is discharged for the actual velocity field by E113, while the actual weak equation and complete seven-conclusion theorem remain separate. DRAFT. |
| E112 | Lemma 3(c), averaging covariance in time / `MatrixAverageCovariance.lean`; `AdmissibleEuler.MatrixAverageCovariance.integral_coordinate`, `AdmissibleEuler.MatrixAverageCovariance.quadratic_integrable`, `AdmissibleEuler.MatrixAverageCovariance.quadratic_matrixAverage`, `AdmissibleEuler.MatrixAverageCovariance.matrixAverage_isHermitian`, `AdmissibleEuler.MatrixAverageCovariance.directional_average_sq_le`, `AdmissibleEuler.MatrixAverageCovariance.matrixAverage_reynolds_posSemidef` | Six targets for an arbitrary genuine probability measure identify coordinate means and quadratic forms, prove symmetry and scalar variance, and derive PSD(mean M-mean u tensor mean u) from a.e. PSD(M-u tensor u). | The required integrability concerns u, its actual Euclidean norm square, and each matrix entry. No assumed Jensen inequality, continuity or pointwise representative conversion is needed. A direct centered-square proof and finite sum/integral interchange expand the source covariance argument. DRAFT. |
| E113 | Lemma 3(c), actual covariance and strict positivity / `VariableScaleCovariance.lean`; `AdmissibleEuler.smoothingTimeKernelVolume_univ`, `AdmissibleEuler.smoothingTimeKernelVolume_integrable_iff`, `AdmissibleEuler.smoothingTimeKernelVolume_integral`, `AdmissibleEuler.smoothingTimeKernelVolume_integral_source`, `AdmissibleEuler.IsSubsolution.variableScaleCorrectedMoment_covariance`, `AdmissibleEuler.IsSubsolution.variableScaleNormalizedMoment_posDef` | Six targets construct the actual normalized time measure and its integral identities, then prove PSD(correctedMoment+h^2 I-velocityField tensor velocityField) for the original IsSubsolution. The same normalized field is strictly positive under the original positive tail slack and strict small-scale condition. | The probability instance is local. Source null sets are transported through the actual positive affine time map. Sample velocity, squared norm and matrix entries are proved integrable; their means are identified with the existing named fields. The additional h tau smoothed V is positive from the actual source moment. No supplied covariance, strong source time continuity, density or stronger initial-data assumption remains in the final specialization. Full source Lemma 3 still needs the corrected weak equation and witness assembly. DRAFT. |
| E114 | Lemma 3, inverse moving-test weak equation / `MovingSubsolutionEquation.lean`; `AdmissibleEuler.MovingSubsolutionEquation.symmetricDriftDensity_pairing`, `AdmissibleEuler.MovingSubsolutionEquation.symmetricDriftDensity_pairing_solenoidal`, `AdmissibleEuler.MovingSubsolutionEquation.linearSpatialPairing_translate`, `AdmissibleEuler.MovingSubsolutionEquation.movingWeakIntegrand_eq_scaled_pullback`, `AdmissibleEuler.MovingSubsolutionEquation.movingWeakEquation`, `AdmissibleEuler.MovingSubsolutionEquation.movingWeakEquation_zero_of_vanishing` | Six targets establish the actual translated-velocity and symmetric drift-density pairings, the exact pullback integrand identity, and the moving-frame weak equation on the tail with the original activation trace. Tests vanishing before activation give the corresponding interior equation. | The source slope c>=1 and drift b are fixed here. Original divergence-free tests, including nonzero initial traces, pull back through the exact inverse affine time and spatial shift. The c/c^-1 Jacobian cancels; the extra symmetric drift term vanishes by actual velocity solenoidality. Singular original moment pairings are retained. Product averaging is justified separately in E115. DRAFT. |
| E115 | Lemma 3, legitimate joint averaging of the weak equation / `MovingWeakIntegrability.lean`; `AdmissibleEuler.MovingWeakIntegrability.quasiMeasurePreserving_sourceTime`, `AdmissibleEuler.MovingWeakIntegrability.movingTerms_integrable_kernel_product`, `AdmissibleEuler.MovingWeakIntegrability.movingWeakIntegrand_integrable_kernel_product`, `AdmissibleEuler.MovingWeakIntegrability.movingWeakIntegrand_integral_swap`, `AdmissibleEuler.MovingWeakIntegrability.movingWeakEquation_kernel_average` | Five targets establish actual joint affine-time quasi-measure preservation, separate genuine product integrability of linear, principal moment and symmetric drift terms, full integrability and Fubini, and the kernel-averaged weak equation with the exact original activation pairing. | The product is restricted output time times the actual smoothing-kernel probability measure. Kernel support supplies c=1+h tau>=1 for h>=0. Compact time cutoffs and continuous test norms provide the majorants; original energy and signed entry-variation estimates supply the data bounds. No joint-integrability hypothesis is inserted. Identifying this averaged equation with the actual corrected continuous moment is a subsequent bridge. DRAFT. |
| E116 | Lemma 3, common parameter choice / `SmoothingPreparation.lean`; `AdmissibleEuler.IsSubsolution.exists_traceSlack_smoothing_close` | One target constructs a positive activation time, the actual restarted/blended subsolution, positive uniform tail trace slack and one positive smoothing scale. The same scale satisfies h<min(1,slack/(2E+d)) and any prescribed weighted distance to the original path, while retaining the original prefix and D/4 prefix estimate. | The continuation is selected by the checked actual restart before the blend coefficient, which is chosen explicitly from epsilon and sqrt(2E). Then the checked strong approximation chooses h below the source scalar threshold. Positive dimension generalizes the source d>1. The theorem does not assume or assert the smoothed pair is already a subsolution; the true corrected equation/splice subsequently supplies that obligation. DRAFT. |

### 1171-target first elaboration pass

Run `49152252280`, job `151201579671`, at
`881b9ab3836ecdd4837a4398012cec4e051f7233` compiled the actual probability-space
matrix covariance and the common restart/blend/scale parameter choice.
The vector-kernel map needed an explicit continuity proof inside its public
definition. Product projection quasi-measure-preservation names were qualified
with `Measure`. The scalar covariance proof needed properly scoped tactic
blocks and explicitly typed pointwise subtraction before integral splitting.
Trace continuity now uses the actual continuous scalar-test bundle and the
continuous signed-measure pairing, avoiding an unnecessary first-countability
requirement from the parametric-integral helper; its public hypotheses are
unchanged. Moment trace and covariance use explicit affine function equalities,
restricted-measure sum integrability and typed subtype inequalities. The moving
equation removed two trailing tactics and uses actual a.e. integrability
congruence. No public statement, source constant, witness or proof option is
changed. The complete checked count remains 1067 until the full1171 gate passes.

### 1171-target second elaboration pass

Run `49153018211`, job `151204017157`, at
`07c7fb4b792aab72ebf4a1e23708ef8e9367985c` compiled the full weighted vector
kernel and its bound, trace normalization, the actual moment trace formulas,
and the moving-subsolution equation. The remaining three failed modules need
only elaboration/API repairs: the scalar covariance proof removes a redundant
`dsimp`; spatial correction continuity uses explicit intermediate parameter
maps and its zero-mass proof uses a typed integral-commutation equality;
joint moving integrability uses the pinned product quasi-measure-preservation
namespace, explicit indicator membership, a typed measurable composition and
typed derivative cutoff identities. No public statement, analytical hypothesis,
source constant, witness or proof option is changed. The complete checked count
remains 1067 until the full1171 gate passes.

### 1171-target third elaboration pass

Run `49153651371`, job `151206050382`, at
`cd45f14b01ef9dff8bc558e810ff078c530614ae` compiled the actual continuous
spatial velocity correction, the integrated scalar covariance, and genuine
moving-kernel product integrability/Fubini. Their descendants now receive
first-pass diagnostics. The translation-average proof stages continuity and
uses explicitly typed projection-integral equalities. Spatial covariance
normalizes the actual continuous-kernel applications and Euclidean inner
products before its final scalar inequality. The time-averaged correction
uses mathlib's existing local elementwise matrix norm, as do the project's
other matrix Bochner integrals; the velocity norm remains Euclidean. Its
continuity/support proofs use the already checked typed composition patterns.
No mathematical statement, hypothesis, witness or source constant changes.
The targeted preflight now selects only the five still-unverified modules;
the subsequent full library/Solution, separate Challenge and1171-name audit
gates are unchanged. The checked count remains1067 until all gates pass.

### 1171-target fourth elaboration pass

Run `49154370522`, job `151208345803`, at
`b423f48f0d3f9447ab445559f362646e2e597416` compiled the actual spatial
covariance inequality, including the possibly singular positive moment defect.
The spatial translation-average proof now exposes its named function before
applying the already proved continuity. The remaining matrix averaging
elaboration distinguishes the existing matrix topology wrapper from its
nested-function-space normed structure. Local instance selections use the
same existing elementwise supremum norm; they add no global instance and do
not change the Euclidean velocity norm. The covariance module selects this
same local matrix convention. The four remaining targeted modules precede
the unchanged full build and explicit1171-target axiom audit. No source
hypothesis, witness, constant or mathematical conclusion is altered.

### 1171-target fifth elaboration pass

Run `49155278553`, job `151211253257`, at
`a081dcd7249a9e596deb00fb2e0a00322ffc995e` compiled the actual symmetric
correction/translation-average identity. The local matrix and continuous-map
normed-group and continuous-norm selections were accepted. The next errors
concern the corresponding real normed-space and metrizable-topology instance
heads, and explicitly typing evaluations of the actual continuous-field
integral. Their repairs continue to select the same existing finite-product
structures; no new norm, hypothesis or convergence claim is introduced.
Only the time correction, its literal corrected moment, and actual time
covariance remain in targeted preflight before the unchanged complete gate.

### 1171-target sixth elaboration pass

Run `49155720142`, job `151212667852`, at
`966ad0e301218597d7b8229723729cb2fbe02c64` compiled all twelve actual
time-averaged correction theorems, including genuine Bochner/product
integrability, joint continuity, source-time formulas and exact zero trace.
The literal corrected-moment module reached a single remaining elaboration
issue: simplify the identity map in its fixed-time continuity slice. This
one-line repair changes no statement or mathematical argument. The corrected
moment and time covariance are the only remaining targeted modules before
the unchanged full build and1171-report audit.

### 1171-target seventh elaboration pass

Run `49156220366`, job `151214285832`, at
`f39b6435ee6b9f548fff6af9411bf9a51c4edd00` compiled the actual corrected and
normalized moment declarations. Every module in this104-target batch except
the final time covariance has now compiled. Its first-pass errors concern
explicitly supplying the continuous sample-field function and separating the
entrywise integral calculation into typed steps. The mathematical covariance
statement and all hypotheses, source coefficients and same-witness identities
are preserved. The next preflight selects that final module, then performs
the unchanged full library/Solution, separate Challenge and1171-report audit.

### 1171-target eighth elaboration pass

Run `49157050287`, job `151216931291`, at
`0b6f75fa136f4a0a975258db21978b879793c605` reduced the time-covariance
module to one library-name error. Fixed-point evaluation now uses the typed
`continuous_eval` composition already compiled in the actual velocity-field
module. All matrix-average, sample positivity and entry-integral proof steps
passed elaboration in that run. Statements, data and options are unchanged;
complete verification still requires the pending full1171 gate.

## Corrected smoothing checkpoint: 1171 declarations

At commit `d3b38cb2fd1dbfb9e74428916f9ec3685174f1a2`, Mac run
49157385467 (job 151217977140) passed the full library/Solution, separate
Challenge and all 1171 explicit transitive axiom reports at 20:08:27 UTC on
13 December 2026. Artifact 16694223569 has independently verified SHA-256
`c71b303242cd2390e96737e938f12a1369936252b9055bec813603ef7f35c82c`.
E102–E116 are now CHECKED with their stated source relationships, retaining
all prior 1067. Evidence is in `docs/verification/2026-12-13-corrected-smoothing`.
The following final-assembly declarations are DRAFT until their own full gate.

## Final source-proof assembly candidates

These declarations are DRAFT until the complete new gate passes. Independent AI source reviews found no extra analytical premises in the final Lemma 3, Lemma 5 and Theorem 1 statements; this does not replace compilation, the transitive axiom audit, or human mathematical review.

| ID | Source passage / module and Lean declarations | Actual statement relationship | Differences, proof and remaining work |
|---|---|---|---|
| E117 | Lemma 5, actual weighted perturbation and trace identity / `LocalizedWeightedPerturbation.lean`; `AdmissibleEuler.LocalizedWeightedPerturbation.smoothTestL2_memLp`, `AdmissibleEuler.LocalizedWeightedPerturbation.weightedOscillation_norm_sq`, `AdmissibleEuler.LocalizedWeightedPerturbation.weightedOscillation_inner`, `AdmissibleEuler.LocalizedWeightedPerturbation.weightedVelocity_add`, `AdmissibleEuler.LocalizedWeightedPerturbation.reynolds_trace_integral_eq_deficit` | Five targets put the actual smooth compactly supported oscillation into the same weighted Hilbert space, identify its squared norm and its pairing with the actual background, identify the actual successor class with their sum, and prove that the local Reynolds trace is twice the actual deficit integral. | The scalar inner product is integrated only after genuine weighted integrability; background identification is required only on the source cylinder. Actual continuous representatives and signed moment densities are retained. The trace identity uses the same energy ceiling and same L2 class. These are explicit bridges, not an assumed gain or source successor. |
| E118 | Lemma 3, translation formula for the singular principal moment / `SpatialMomentTranslationPairing.lean`; `AdmissibleEuler.SpatialMomentTranslationPairing.scalarTranslationIntegrand_integrable`, `AdmissibleEuler.SpatialMomentTranslationPairing.kernelTest_integral_eq_spatialTranslation`, `AdmissibleEuler.SpatialMomentTranslationPairing.smoothedMatrix_translation_pairing_integrable`, `AdmissibleEuler.SpatialMomentTranslationPairing.matrixDensity_smoothedMatrix_pairing` | Four targets construct the actual continuous-map-valued inverse-translation test integral, prove genuine Bochner and signed scalar integrability, and identify the same smoothed matrix density pairing with the beta-weighted translated original signed-measure pairing. | The full-lattice periodization, exact r^d Haar factor and even bump reflection retain every positive radius and any singular signed moment. The minus spatial shift occurs in the test while the velocity convention uses the positive field shift. No source density is assumed. |
| E119 | Lemma 3, identification of the actual averaged linear term / `VariableScaleVelocityPairing.lean`; `AdmissibleEuler.IsSubsolution.variableScaleVelocity_linear_pairing` | The original subsolution supplies the genuine kernel-average velocity pairing and its equality with the existing variableScaleVelocity at every t>=a. | The actual source-time affine map and positive spatial translation are reconciled before the fixed Hilbert functional passes through the genuine Bochner integral. This includes the activation endpoint and assumes no desired averaging identity. |
| E120 | Lemma 3, continuous matrix-density pairing and time Fubini / `ContinuousMatrixPairing.lean`; `AdmissibleEuler.matrixDensityPairingCLM_apply`, `AdmissibleEuler.matrixDensity_pairing_integral` | Two targets construct the literal continuous linear functional on continuous matrix fields, prove equality with the actual signed-density pairing, and commute it through genuinely integrable field averages. | All ordered matrix entries are retained without transpose or half-factor. This is general in the averaging measure space; actual applications discharge integrability from the constructed kernels and moment bounds. |
| E121 | Lemma 3, symmetric spatial correction in the weak equation / `SpatialVelocityCorrectionPairing.lean`; `AdmissibleEuler.symmetricDriftDensity_pairing_smul`, `AdmissibleEuler.spatialVelocityCorrection_translation_pairing_integrable`, `AdmissibleEuler.matrixDensity_spatialVelocityCorrection_pairing` | Three targets prove linear scaling of the actual symmetric drift pairing, genuine spatial translation-pairing integrability, and the exact beta average identity for the same continuous correction density. | The tensor is z tensor translated-u plus translated-u tensor z. The identity uses the actual L2 averages and coordinate tests, without a jointly measurable pointwise source velocity. No external h or minus sign is included in this object. |
| E122 | Lemma 3, time average of the same symmetric correction / `VariableScaleCorrectionPairing.lean`; `AdmissibleEuler.IsSubsolution.variableScaleVelocityCorrection_pairing_time_integral` | The actual correction density pairs by the genuine all-real-line alpha-weighted source-time integral for every fixed continuous matrix test. | Clamp removal uses the actual bump support; singular original moments are unaffected. The coefficient minus h belongs to the later corrected moment, not to this averaging identity. |
| E123 | Lemma 3, principal signed-moment time pairing / `VariableScalePrincipalPairing.lean`; `AdmissibleEuler.IsSubsolution.variableScalePrincipalMoment_pairing_time_integral` | The actual principal moment density pairs by the genuine alpha(tau)(1+h tau) average of the same spatially regularized signed moments. | Bounded test entries multiply the proved source-time/torus product integrability before Fubini and finite sums. The exact positive affine Jacobian is retained. No density or pointwise representative of the original moment is introduced. |
| E124 | Lemma 3, actual prefix splice and subsolution structure / `VariableScaleSubsolution.lean`; `AdmissibleEuler.variableScaleMomentSplice_eq_original`, `AdmissibleEuler.variableScaleMomentSplice_eq_density`, `AdmissibleEuler.IsSubsolution.variableScaleMomentSplice_symmetric`, `AdmissibleEuler.IsSubsolution.variableScaleMomentSplice_weaklyMeasurable`, `AdmissibleEuler.IsSubsolution.variableScaleMomentSplice_tail_half_trace`, `AdmissibleEuler.IsSubsolution.variableScaleMomentSplice_trace_bound`, `AdmissibleEuler.IsSubsolution.variableScaleMomentSplice_positive_defect`, `AdmissibleEuler.IsSubsolution.variableScaleVelocitySplice_initial_eq`, `AdmissibleEuler.IsSubsolution.variableScaleSplice_test_equation`, `AdmissibleEuler.IsSubsolution.variableScaleSplice` | Ten targets define the actual moment splice, establish prefix/tail identities, symmetry, weak measurability, trace ceiling, positive signed defect and exact initial trace, glue the genuine tail equation, and derive the full existing IsSubsolution predicate. | Both paths retain the original fields through t=a. Continuity of density is needed only on the open tail; no moment continuity across a is assumed. The intermediate tail-equation hypothesis is explicit and is discharged from the original subsolution in the next equation theorem. Weak measurability retains R9; all-time symmetry and actual signed defect positivity are proved. |
| E125 | Lemma 3, actual corrected smoothing equation with original trace / `VariableScaleWeakEquation.lean`; `AdmissibleEuler.IsSubsolution.hasVariableScaleTailEquation` | The theorem derives HasVariableScaleTailEquation from the original IsSubsolution, a>=0 and h>0 alone, including genuine tail integrability and the unchanged activation pairing. | Actual product integrability supplies the slices used by kernel Fubini. The same velocity/principal/correction pairings identify the averaged moving equation; isotropic normalization vanishes against the original divergence-free test. No dimension, slack, scale-smallness, density, averaging-identity or joint-integrability premise is added. |
| E126 | Lemma 3(e)-(g), same-witness closeness and interval choice / `SmoothingDeficitInterval.lean`; `AdmissibleEuler.IsSubsolution.energyDeficit_sub_bound`, `AdmissibleEuler.smoothingTolerance_pos`, `AdmissibleEuler.IsSubsolution.smoothing_estimates_of_weighted_close`, `AdmissibleEuler.IsSubsolution.exists_deficit_interval_of_close`, `AdmissibleEuler.IsSubsolution.exists_deficit_interval_of_weighted_close` | Five targets derive actual-path deficit stability, a positive explicit tolerance, the exact source distance and deficit-error estimates, and one compact interval [b,c] strictly beyond a capturing at least half the original deficit. | The tolerance is min(sqrt(D),D/(256d(sqrt(2E)+1))). The retained prefix and its D/4 bound give a strict tail-mass bound; actual integrability and compact capture then produce a<b<c. No tail-mass or closeness conclusion is assumed in the final specialization. |
| E127 | Full Lemma 3, deficite-smoothing / `Smoothing.lean`; `AdmissibleEuler.IsSubsolution.exists_smoothing` | The original positive-deficit subsolution alone supplies one a, b, c, w, W, hW and continuous tail representatives f,A with every source conclusion (a)-(g), for the same witnesses. | The prepared restart and blend are chosen before the small smoothing scale. The now unconditional tail equation supplies the actual spliced subsolution; actual covariance gives strict positivity, trace normalization gives E, and the same weighted class supplies both errors and the interval mass. General source-permitted E strengthens the source initial-energy specialization. Spatially singular input and arbitrary mean are retained. Weighted strong convergence uses the recorded global weighted proof instead of the pointwise differentiation intermediate. DRAFT until the complete new gate passes. |
| E128 | Lemma 5, actual localized successor from the smoothing outputs / `LocalPerturbationSuccessor.lean`; `AdmissibleEuler.LocalPerturbationSuccessor.exists_successor_of_smoothing` | The supplied actual smoothing data lead internally to one local oscillation and one full successor subsolution, with exact deficit rate 1-1/(128d) and increment at most 3 sqrt(D). | The same z,Z returned by the full local oscillation theorem enter the PDE, positivity, trace, norm and cross bounds. Nonnegative successor deficit is derived from its actual subsolution energy bound. This intermediate theorem explicitly takes the displayed smoothing outputs; they are discharged by the full one-step theorem. |
| E129 | Theorem 1, actual recursion and final representative / `SubsolutionSequence.lean`; `AdmissibleEuler.exists_subsolution_sequence_of_step`, `AdmissibleEuler.exists_admissible_solution_of_subsolution_step` | Two targets construct one sequence of actual subsolution states from the proved Galerkin initial state and a displayed actual successor theorem, then obtain the admissible representative of the same genuine weighted limit and its exact original initial trace. | Dependent choice chooses a successor for every state and ordinary Nat recursion gives the common sequence. No sequence or limit witness is input. The one-step statement is an explicit intermediate premise; the final source specialization supplies the actual proved perturbation construction. |
| E130 | Full Lemma 5, convex-integration-step / `ConvexIntegrationStep.lean`; `AdmissibleEuler.IsSubsolution.exists_perturbation_step` | Every actual source subsolution at d>1 has an actual successor with the same datum and generalized energy, exact contraction 1-1/(128d), and increment 3 sqrt(D). | Zero deficit keeps the original pair. Positive deficit invokes the full smoothing theorem, restricts its same continuous representatives to the selected compact interval, and invokes the actual localized successor. No smoothing, gain, covariance, oscillation-family or convergence premise remains. General permitted E is a recorded strengthening. DRAFT until checked. |
| E131 | Full Theorem 1, main-thm / `AdmissibleExistence.lean`; `AdmissibleEuler.exists_admissible_weak_euler_solution`, `AdmissibleEuler.globalAdmissibleEulerExistence` | Two targets prove existence of an actual global admissible weak Euler solution for every d>1 and arbitrary datum in the actual solenoidal L2 space, with exact initial equality, and prove the transparent GlobalAdmissibleEulerExistence target. | The actual perturbation step discharges the only premise of the recursive construction. The same weighted limit gives the actual weakly continuous representative, original weak equation and every-time energy bound. Arbitrary means are retained, and the extra explicit initial equality strengthens the displayed source conclusion. R6/R7 periodic-lift and real-time-extension conventions remain explicit; no alternative one-sided/manifold equivalence is asserted. DRAFT until full compilation and transitive axiom audit. |
| E132 | Introduction Limitations, a.e. energy equality (U3) / `AdmissibleEnergyEquality.lean`; `AdmissibleEuler.IsAdmissibleWeakEulerSolution.energy_eq_ae_of_zero_deficit`, `AdmissibleEuler.exists_admissible_weak_euler_solution_energy_eq_ae` | Two targets derive a.e. energy equality from zero actual deficit of an admissible solution, then construct one solution with admissibility, exact initial trace and equality to the initial energy almost everywhere on the nonnegative half-line. | The actual recursive sequence uses the proved perturbation step. Continuity of the genuine weighted deficit gives zero deficit of the same weighted limit; its actual representative equality transports the deficit to the same admissible path. Genuine integrability and positivity of the exponential weight give the a.e. conclusion. No pointwise equality at every positive time or two-time monotonicity is asserted. DRAFT. |
| E133 | Theorem 1 and U3, standalone specification / `Challenge.lean`, `Solution.lean`; `AdmissibleEuler.main_existence_specification` | The ninth compared theorem exposes arbitrary ambient Euclidean L2 datum with explicit distributional divergence, one global weakly continuous path, exact initial value, solenoidality, every original divergence-free test equation with genuine time integrability, every-time energy bound, and a.e. energy equality. | The Solution packages the actual datum with the proved membership equivalence and exposes the same constructed canonical solution. The thirteen copied canonical definitions are exact source bodies and all are listed in Comparator definition_names; Challenge imports only Mathlib. The checked solenoidal_weak_continuousOn_iff supplies the formal ambient/H weak-topology bridge. The conclusion implies source T1 and includes its construction's additional U3 claim; no converse from bare T1 alone to the extra a.e. energy equality is asserted. R6/R7 smooth periodic-lift and real-time-extension conventions remain explicit. Nine deliberate Challenge holes are excluded from proof-completion claims. DRAFT until separate compilation and audit; Comparator remains a separate required check for submission readiness. |

### Final source inventory review before compilation

An independent AI review of the unchanged manuscript found no omitted numbered
result needed for Theorem 1. T2/U1/U2/U4 remain open. The introduction's
"weakest requirement" wording is explanatory discussion, not a separately
formalized minimality theorem. Boundary-domain, local-admissibility and
isolated-energy-drop discussions are limitations or unknowns, not proved
counterexamples. R6/R7/R9 and G11 remain explicit: periodic lifts and real-time
extensions, auxiliary a.e. moment measurability, and a finite-dimension
defect-to-zero bound replacing the source sharper intermediate constant.
The actual L1 witness has Borel pairings; no general Borel conversion is
asserted for every recursive moment family. The final Euler predicate has no
moment-family field. AI review does not assert human author review.

### Final assembly compiler pass 1214a

Commit `3445cef9333270041583467a5a5fe8b27df176a2`, run 49158865354
(job 151222767095), compiled E118/E119/E123/E124/E126/E129 individually.
The full gate did not pass: E117 needed the existing GeometricIteration
import and explicit unfolding of its actual weighted oscillation; E120
needed the Bochner integral explicitly typed in continuous matrix fields
before coercion to functions. These repairs change no statement, norm,
integrability premise or source meaning. Descendants were not checked.
The next preflight skips already compiled independent modules, while the
full library/Solution, separate Challenge and all 1214 audit targets remain.

### Final assembly compiler pass 1214b

Commit `1529dcf8fa1b41c678dbc21a40cb4a8854edd90e`, run 49159558269
(job 151224981851), compiled the genuine continuous-matrix pairing E120.
The full gate remains pending. E117 now explicitly displays its existing
continuous-field L2 definition before rewriting. E121 needs beta reduction
and explicitly pointwise integrability before finite-sum rewrites. These
are definition/elaboration repairs; no theorem premise or conclusion changes.

### Final assembly compiler pass 1214c

Commit `b8515fa91cd74d92261dc1c199aa10a2f2b84b4e`, run 49159920924
(job 151226171698), compiled E117, E121, E122 and E128 individually.
The full gate is blocked only by E125 before its descendants. Its repairs
make lambda/product reduction, fixed-time continuity and pointwise sum
integrability explicit in the actual kernel pairing equation. The normalized
moment pairing itself produced no error. Public hypotheses, formula signs,
source-time Jacobians and actual fields are unchanged.

### Final assembly compiler pass 1214d

Commit `abf8f7cb5f7426ef4ec209d58ede05002b1218ff`, run 49160531710
(job 151228109851), compiled the unconditional actual tail equation E125.
The full gate is blocked at E127 by three positive-time extension rewrites:
the source membership proof and its literal strict inequality need explicit
identification before reducing the dependent branch. No analytic hypothesis
or source conclusion is changed. L5/T1/U3 descendants remain untested.

## Main existence checkpoint: full 1214-target verification

Commit `f717bdf1cb9f4120224603fbbd564d4500a03600`, Mac run 49160854068
(job 151229147516), passed the full library/Solution, separate Challenge
and all 1214 explicit transitive axiom reports at 20:41:46 UTC / 21:41:46
Berlin on 13 December 2026. Artifact 16696071601 has independently verified
SHA-256 `14d4208d71e91b2270522deb1d9a60abdeaf15733d9d58ba52b0c434b6ab776e`.
Its exact commit and reports were parsed against the unchanged target list.
Only propext, Classical.choice and Quot.sound occur. Exact evidence is in
`docs/verification/2026-12-13-main-existence`.

E117–E133 are CHECKED. Full L3, L5, T1 and U3 are CLOSED under the recorded
source conventions, in addition to the previously closed L1/L2/L4. The last
repairs changed proof reductions only; their public statements were unchanged.
The same actual sequence, limit and representative occur throughout. Final
existence has no analytic step, smoothing, covariance, oscillation, convergence
or successor premise. Arbitrary solenoidal L2 data, arbitrary means, every
d>1, initial trace, original tests and every-time energy are retained. The
source-target comparison and review of mathematical proof replacements were
performed independently by AI agents; human author review is not claimed.

T2/U1/U2/U4 remain OPEN. U3 is existential and almost everywhere; it gives
neither energy equality at all times nor a two-time inequality. The R6/R7
periodic-lift/real-time-extension and R9 auxiliary measurability conventions
remain explicit. L1 has a Borel moment witness, but no general Borel conversion
for every recursive moment is asserted. G11's sufficient finite dimension
defect bound and E96's integrated weighted convergence replace the source
intermediate estimates without asserting their sharper/pointwise versions.

The independent Comparator is enabled with a narrow branch/path push trigger
after this completed proof gate. It compares nine theorem statements and
thirteen canonical definitions in separate environments and invokes con-ron,
Nanoda and Lean's default checker. Its outcome is a separate pending check.
No paranoid-mode checks, human review, release or registration are asserted.

## Independent Comparator verification: 13 December 2026

The official Comparator passed at code/documentation checkpoint
`0eb54e0216270a03e1b87a3f2562936b2fe587de`, Linux Actions
[run 49161681914](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49161681914),
job `151231813563`. GitHub records completion by 21:12 UTC / 22:12 Berlin.
The Lean source is unchanged from the fully audited `f717bdf1` proof snapshot.
The theorem list has nine entries and the canonical definition list thirteen.
Separate Challenge and Solution builds, statement/definition comparison,
permitted axioms, and the exported proof checks all succeeded.

The original log records acceptance by con-ron, Nanoda and Lean's default
kernel and finishes with `Your solution is okay!`. Con-ron reports 72,000
accepted declarations in verified mode. The nine deliberate Challenge holes
do not enter the Solution proof environment. This is actual independent-kernel
evidence; it does not assert an unrun paranoid-mode option or human review.

Artifact `16697101871` was downloaded and its ZIP SHA-256 verified as
`e110eb10b5fb5766c70efabdfd5fdcc8bf6c7ee97c9a359d3307f836ecad2b2b`.
Its `commit.txt` matches the exact run commit. The original `comparator.log`
and `commit.txt` are preserved unchanged in
`docs/verification/2026-12-13-comparator`.

Recovery compared every tracked local file with the GitHub tree; all blob
hashes matched and no tracked source was missing. The current source coverage
remains T1/L1–L5/U3 under the recorded conventions. T2/U1/U2/U4 remain open.
The next proof work addresses U1, starting with the actual initial trace and
the tensor-moment subsolution of an arbitrary admissible weak solution.
No source hypothesis, definition, dependency pin or manuscript byte changed
in this verification checkpoint.

## Nonuniqueness continuation: candidate forward implication

The eight new declarations below are DRAFT until the new 1222-target Mac gate
passes. The existing T1/L1–L5/U3 proof and its independent Comparator evidence
remain valid at their explicitly recorded commits.

| ID | Source / Lean location | Statement and proof relationship | Verification |
|---|---|---|---|
| E134 | D1 initial datum / `AdmissibleSubsolution`: `WeakPath.eq_on_Ici_of_weak_continuousOn_of_ae_eq`, `IsAdmissibleWeakEulerSolution.initial_eq` | Derive the exact initial trace for every actual admissible weak solution. The equation already includes the prescribed initial pairing. Its canonical weighted class has the proved representative with that initial trace; equality a.e. and weak continuity identify it with the original solution at every nonnegative time. No initial-equality hypothesis or positive-time norm continuity is added. A general Hilbert-space representative-uniqueness helper is stronger than the source instance. | DRAFT; uses the existing checked representative theorem, independently of the final existence theorem. |
| E135 | D2 and U1 / `AdmissibleSubsolution`: `velocityMoment_weaklyMeasurable_of_weak_continuousOn` | Prove actual continuous-test a.e. measurability of `u ⊗ u dx` along every weakly continuous L2 path. Each scalar entry pairing is represented as the genuine quadratic integral of a continuous rank-one operator field; norm-continuity of that functional and derived a.e. strong measurability supply the result. No jointly measurable pointwise representative is assumed. The R9 auxiliary measurability convention is retained. | DRAFT. |
| E136 | D1 to D2, implicit in U1 / `AdmissibleSubsolution`: `IsAdmissibleWeakEulerSolution.isSubsolution` | Every admissible weak solution is a subsolution with its same velocity, initial datum and initial-energy ceiling, using the actual tensor-density moment. Initial equality, moment measurability, trace bound and the exact residual identity are proved. The defect is zero as a matrix of signed measures. This is the source specialization, not a new condition on admissibility. | DRAFT. |
| E137 | U1 strict convexity / `NonuniquenessDeficit`: `kineticEnergy_midpoint`, `eq_on_nonnegative_of_midpoint_deficit_eq_zero` | Exact Euclidean L2 identity: E((u+v)/2)=(E(u)+E(v))/2-||u-v||²/8. For two weakly continuous paths with one common ceiling, zero midpoint deficit forces equality a.e. by that identity and then at every nonnegative time by weak continuity. This stronger functional-analytic helper does not require the Euler equation. | DRAFT. |
| E138 | U1 forward direction / `NonuniquenessDeficit`: `IsAdmissibleWeakEulerSolution.midpoint_positive_deficit`, `exists_positive_deficit_subsolution_of_nonunique` | Two admissible solutions with the same arbitrary datum and differing at some actual t≥0 yield the explicitly displayed midpoint velocity and midpoint tensor moment as one positive-deficit subsolution. The existing genuine convex-blend theorem supplies all D2 fields. Strict positivity follows by contradiction from E137 and deficit nonnegativity. Thus Lean implies the forward source implication under the recorded conventions. Dimensions are generalized to every natural d; specialize to d>1. Negative-time extensions cannot witness nonuniqueness. | DRAFT. The reverse implication, complete U1 equivalence, T2 and U4 are not proved or assumed here. |

The source states U1 without a proof. This supplies one direction with an
expanded strict-convexity argument and genuine initial/moment bridges. All
witnesses are shared and the energy ceiling is exactly the original initial
energy. No manuscript statement, source byte, dependency pin or primary
existence declaration is changed. These candidates introduce no custom
axiom, deliberate hole or placeholder analytical premise.

### Nonuniqueness compiler pass 1222a

Candidate `8b49c14cd75327563459ed36088802667bb277b5`, Mac run 49167391766,
reached the new AdmissibleSubsolution module. Its tensor-test identity left
real conjugations unreduced after expanding the Euclidean coordinate inner
products. The correction explicitly simplifies real conjugation and scalar
multiplication. No statement, assumption, witness or norm changes. The
NonuniquenessDeficit module and full 1222-target audit were not reached in
that failed run; the new continuation remains DRAFT pending the next gate.

### Nonuniqueness compiler pass 1222b

Candidate `a81cf4c6f90db5e24537abc4de4b01b38f269b13`, Mac run 49167613290,
compiled AdmissibleSubsolution, including the initial trace and genuine
moment/subsolution bridge. NonuniquenessDeficit required an explicit lambda
form for addition and scalar multiplication of weakly continuous functions.
The correction unfolds those function operations before applying the weak
linear-equivalence identities. Public theorem statements and mathematical
arguments are unchanged. The full audit has not yet passed for this extension.


### Verified forward checkpoint: 1222 targets

The complete library/Solution, separate Challenge and all 1222 transitive
axiom reports passed at `8f97a3475942628cf155e0e11365f579c8851bdd`, Mac run
49167830688, job 151251395966, at 21:45:13 UTC / 22:45:13 Berlin on
13 December 2026. Artifact 16698049656 has independently verified ZIP hash
`35b6ab63c0550f3c3bf10af246025cd6ef4c017be26c4d57118330e3f39194a5`.
Its exact source commit and every report match the unchanged 1222-name audit
list, and the independently parsed report JSON equals the artifact JSON.
Evidence is in `docs/verification/2026-12-13-nonuniqueness-forward`.
E134–E138 are now CHECKED; the above DRAFT/compiler statuses are historical.
An independent AI source review confirmed arbitrary data, exact initial-energy
ceiling, shared midpoint witnesses, and distinctness on the nonnegative
half-line. No added initial-trace assumption enters admissibility. The R9
auxiliary measurability convention is inherited. No human review is claimed.

## Converse nonuniqueness continuation: candidate equivalence

The following nine declarations are DRAFT until the new 1231-target Mac gate
passes. The forward implication is already checked at the preceding checkpoint.
The source states U1 without a proof; these modules supply a complete proposed
construction preserving a separating scalar pairing through the iteration.

| ID | Source / Lean location | Statement and proof relationship | Verification |
|---|---|---|---|
| E139 | L3 construction and U1 / `WeakSmoothing`: `IsSubsolution.exists_smoothing_close` | Strengthens the checked smoothing theorem by arbitrary weighted L2 closeness, retaining all original outputs for the same witnesses. Use the minimum of the requested tolerance and the source tolerance in the already arbitrary-small smoothing construction. No original premise is strengthened and exact source constants are retained. Generalized ceiling E is unchanged. | DRAFT; independent AI static/source review found no discrepancy. |
| E140 | L4 high-frequency choice and U1 / `WeakLocalOscillation`: `exists_local_oscillation_pairing_small` | For one prescribed continuous cylinder test and positive tolerance, the same actual wave has arbitrarily small test pairing in addition to every original L4 output. Intersect its eventual scalar-pairing smallness with the original frequency requirements. Actual product integrability and the interval identity are proved. No uniformity over all tests is asserted. | DRAFT; independent AI static/source review found no discrepancy. |
| E141 | L5 construction and U1 / `WeakPerturbationStep`: `PairingPerturbation.exists_successor_of_smoothing_pairing`, `IsSubsolution.exists_perturbation_step_pairing` | One actual successor retains the source deficit contraction and 3 sqrt(D) distance while changing a fixed smooth weighted test pairing by at most any prescribed delta. The smoothing and wave consume half of that allowance each. The outer theorem constructs all smoothing/wave inputs; zero deficit uses the original pair. It has no analytical successor premise. | DRAFT. |
| E142 | Iteration used for U1 / `PairingIteration`: `exists_admissible_solution_pairing_close_of_step` | Starting from any actual subsolution with initial-energy ceiling, recursively choose successors with scalar allowances epsilon/2 times 2^(-q). The actual weighted limit and its admissible representative preserve the pairing within epsilon. This intermediate theorem explicitly assumes a strengthened successor for one fixed weighted test; E144 discharges it with E141. It does not assert such successors for arbitrary weighted classes without that premise. | DRAFT; independent static API review completed. |
| E143 | U1 separation / `SubsolutionSeparation`: `IsSubsolution.exists_pairing_separated_subsolutions` | A positive-deficit subsolution gives two actual subsolutions with the same datum and ceiling. Smooth once, add one genuine local wave, and use that wave itself as the smooth compactly supported test. The pairing gap is its squared weighted norm, strictly positive by the exact source gain and interval mass. All integrability and subsolution witnesses are constructed. | DRAFT. |
| E144 | U1 reverse implication / `Nonuniqueness`: `IsSubsolution.exists_admissible_pairing_close`, `exists_nonunique_admissible_solutions_of_positive_deficit` | Discharge E142's successor premise using E141 for the actual smooth test from E143. Starting at the two separated subsolutions with tolerance one quarter of their pairing gap gives two admissible solutions with distinct weighted pairings. Equality at every nonnegative time would give equal weighted L2 classes, a contradiction. Both use the same arbitrary datum and exact initial-energy ceiling. No regularity or zero-mean hypothesis is added. | DRAFT. |
| E145 | U1 equivalence / `Nonuniqueness`: `nonunique_iff_exists_positive_deficit_subsolution` | Combines checked midpoint implication E138 with the proposed converse E144. For every d>1 and arbitrary solenoidal L2 datum, the source nonuniqueness predicate on nonnegative time is equivalent to existence of one actual positive-deficit subsolution with the same datum and initial-energy ceiling. No intermediate construction premise remains. Under R6/R7/R9 conventions, both directions recover the source claim. | DRAFT; full U1 not yet counted complete. |

The independently reviewed wrapper quantifiers preserve exactly the U1
source time domain and energy ceiling. A.e. equality of weighted classes
cannot hide an exclusively negative-time difference. T2/U2/U4 remain open.
Manuscript bytes, pins, original source definitions and primary existence
statements are unchanged. No custom axiom or proof placeholder is introduced.

### Converse compiler pass 1231a

Candidate `c2e7aaf937d7348e4a9cb79f6a6d776c7a02be19`, Mac run 49168721682,
compiled WeakSmoothing, WeakLocalOscillation, PairingIteration and
SubsolutionSeparation. WeakPerturbationStep had one obsolete triangle-inequality
identifier (`abs_add`); using the real norm triangle inequality leaves the
proof, statements, witnesses and constants unchanged. The final Nonuniqueness
module and full audit were blocked by that compile failure. The converse
remains DRAFT pending the complete gate. An independent AI source review of
the final wrapper found no leaked successor premise or initial-energy/time
mismatch.

### Converse compiler pass 1231b

Run 49169110219 at `ef3d6299fb69f3bd6347f265222a8802ccde8f96`
showed that the pinned library names the norm triangle inequality
`norm_add_le`. This exact API is already used by the checked PerturbationStep;
the new scalar estimate now uses the same name. The only failure was this
identifier, and no mathematical statement or argument changed.


### Verified full U1 checkpoint: 1231 targets

The complete library/Solution, separate Challenge and all 1231 explicit
transitive axiom reports passed at `f27a1d58836307eb3a8d8c8f6628e4056b059528`,
Mac run 49169305950, job 151256126017, at 21:59:56 UTC / 22:59:56 Berlin
on 13 December 2026. Artifact 16698942861 has independently verified ZIP hash
`fe79b9ead274c2c8785802bb65a77d843a02b6a37c06781c8cd5079bba9d8d6c`.
Its exact source commit and every report match the unchanged 1231-name list,
and the independently parsed report JSON equals the artifact JSON. Only
propext, Classical.choice and Quot.sound occur. Unchanged evidence is in
`docs/verification/2026-12-13-nonuniqueness`.

E139–E145 are now CHECKED, and full U1 is CLOSED under recorded conventions.
The earlier DRAFT and failed-compiler descriptions are historical. The final
wrapper supplies every actual construction and retains arbitrary data, d>1,
the exact initial-energy ceiling and a nonnegative distinctness witness.
An independent AI review found no new hypothesis or quantifier mismatch.
No human review or independent Comparator check of the new U1 statement is
claimed. Primary-existence Comparator evidence remains at its own exact commit.

## Genuine C1 weak–strong uniqueness groundwork

The following modules are candidates only. Their analytic statements are
needed by T2, but the full C1 test-density and moving-test bridges, strong
energy identity and final weak–strong uniqueness theorem are not yet proved.
No C-infinity or global-in-time strong-solution condition replaces source C1.

| ID | Source / Lean location | Statement and proof relationship | Verification |
|---|---|---|---|
| E146 | T2 periodic first-order calculus / `TorusC1Calculus` | Eleven actual spatial derivative, quotient-continuity, boundedness, product, integration-by-parts and solenoidal-membership results with precisely ContDiff R 1 periodic lifts. The existing smooth arguments use only first derivatives and are generalized without changing the derivative, measure or H definitions. No time extension is assumed. | DRAFT. |
| E147 | T2 pressure and transport cancellation / `TorusC1Advection` | Ten C1 gradient/advection results with genuine integrability. Every rough velocity in the existing solenoidal space annihilates an actual C1 scalar gradient by closedness of its continuous L2 pairing kernel and checked smooth-solenoidal density. The actual norm-square chain rule gives self-advection cancellation and mixed U dot DU(v) cancellation; the latter needs only v in H, not div U. No C1 scalar density is assumed. | DRAFT. |
| E148 | T2 time calculus / `C1SpaceTimeCalculus` | Twelve first-derivative and actual L2-path results plus two canonical embeddings for globally C1 periodic lifts. FTC in the continuous-map norm proves the actual L2 derivative. This helper is to be applied to interior cutoffs of a source finite-cylinder field; it is not a global regularity premise on that field. | DRAFT. |
| E149 | T2 strong-solution representation / `ClassicalEuler` | Defines actual C1 regularity on Icc(0,T) times the Euclidean cover and the classical pointwise Euler equation on interior times, with divergence zero including endpoints. Pressure has C1 spatial slices on interior times; no pressure time derivative, energy or weak equation is assumed. Four bridges give endpoint spatial C1, joint cylinder continuity, the genuine H-valued representative and its norm-continuous path. Values outside the cylinder are arbitrary; ordinary endpoint time derivatives are never required. This is the proposed exact classical representation, not yet a proved T2 statement. | DRAFT; independent AI static/source review found no extra time-extension or energy premise. |
| E150 | T2 scalar integral argument / `RelativeEnergyGronwall`: `eq_zero_of_nonneg_le_const_mul_integral` | A continuous nonnegative F on [0,T] with F(t) at most C times its own integral from zero must vanish there. Only its integral primitive is differentiated; a clamped extension supplies FTC at endpoints without exterior assumptions. Apply pinned mathlib Gronwall, including T=0 and C=0. No differentiability or norm continuity of weak kinetic energy is assumed. | DRAFT. |
| E151 | T2 fixed-test boundary identity / `FixedTestEndpoint` | Three results derive actual interval integrability and the weak Euler endpoint identity for every t>=0 against fixed smooth divergence-free spatial tests. The weighted class is used internally; its scalar primitive is identified at every endpoint via weak continuity, and actual quadratic integrals are transferred by a.e. equality. The original prescribed initial term is retained. | DRAFT. |
| E152 | T2 finite-cylinder cutoff / `C1TestDensity` | One explicit cutoff field and nine preparation results turn a C1 closed-cylinder field into a global C1 field by an actual smooth compact cutoff supported strictly inside (0,T). Exterior regularity is unnecessary because the field is locally zero there. Product derivatives and divergence preservation are proved. The actual C-infinity density construction is a separate unfinished next step, not assumed or asserted in this module. | DRAFT; independent AI static/source review completed. |
| E153 | T2 continuous relative-energy envelope / `WeakStrongPairing` | Four results prove continuity of the pairing of a uniformly norm-bounded weakly continuous path with a strongly continuous path (also on arbitrary subsets), and the exact canonical kinetic-energy difference identity and envelope bound. The first is a public generalized form of an existing checked private argument. No norm continuity of the weak path is inferred. | DRAFT. |

Source T2 and U4 remain OPEN. The finite-cylinder pointwise classical-to-weak
interpretation and the final initial trace/endpoint usage must be reviewed
again at full assembly. The paper's immutable baseline and all dependency pins
remain unchanged. The next Actions gate includes every new public theorem,
definition and predicate in its explicit transitive axiom report list.


### C1 groundwork compiler pass 1291a

Candidate `a8ac355fb5c5071fc4b411ff0217a03794e5885e`, Mac run 49170020058,
compiled TorusC1Calculus, TorusC1Advection, C1SpaceTimeCalculus, ClassicalEuler,
RelativeEnergyGronwall, FixedTestEndpoint and WeakStrongPairing. C1TestDensity
needed three explicit function reductions: unfold the composed time slice
before the torus representative identity, and expose the lambda in the two
zero-cutoff spatial derivative/divergence branches. These corrections change
no hypotheses, witnesses, endpoint convention, regularity or estimates.
The full audit was not reached, so E146–E153 remain candidate scope until a
complete gate passes. The previously checked U1 result is unchanged.

## Closed-cylinder derivatives and relative-energy algebra

The next candidate gate has 1310 explicit axiom targets. The new modules below
supply actual closed-interval derivative control and the spatial relative-energy
identity, but do not assume or establish the missing moving C1 test identity.

| ID | Source / Lean location | Statement and proof relationship | Verification |
|---|---|---|---|
| E154 | T2 closed-cylinder derivatives / `ClassicalDerivative` | Defines the genuine derivative within [0,T], proves its within derivative property and equality to ordinary timeDerivative on interior times. For T>0, the full closed cylinder has unique differentiability. Continuous fderivWithin, composed with actual time/spatial inclusions, yields joint closed-cylinder continuity of the within-time derivative and the existing spatial derivative. Compactness gives a nonnegative operator bound including endpoints. No external extension or higher derivative is assumed. | DRAFT; one definition and six public theorems. |
| E155 | T2 source-time representative / `ClassicalPath` | Explicitly clamp real time into [0,T] and compose with the already constructed classical H-valued path. The resulting extension is norm continuous and agrees with the exact source field at every source time. This is a chosen continuous extension; no Euler equation or differentiability outside the source interval is claimed. Includes T=0. | DRAFT; two definitions and five public theorems. |
| E156 | T2 relative-energy spatial identity / `ClassicalRelativeEnergy` | At each interior time, use the actual classical equation and proved C1 pressure/transport cancellations to identify the moving-test integrand with the quadratic form DU on the difference of rough and classical velocities. Prove all spatial integrability before splitting. The actual operator norm bounds the form by twice C times the canonical kinetic energy of that L2 difference. No norm-continuity or spatial regularity of the rough solenoidal velocity is assumed. The time moving-test identity remains a separate obligation. | DRAFT; five public theorems. |

All original source statements and dependency pins are unchanged. T2/U2/U4
remain OPEN, including the independent source review of the final assembled
classical-to-weak and moving-test bridges.


## User scope decision: Theorem 2 excluded

On 13 December 2026 the user explicitly instructed that Theorem 2 need not
be formalized. T2 work stopped immediately. E146–E156 and the following two
additional drafts are outside the requested active scope and are preserved
in commit history only; their proof candidates are not counted as complete.
The active code is restored by a forward commit to the verified U1 snapshot.
No history rewrite or loss of the completed T1/L1–L5/U3/U1 proofs occurs.

| ID | Paused source / Lean work | Exact relationship and status |
|---|---|---|
| E157 | T2 C1 approximation / `C1MollifiedTests` | Draft auxiliary normalized bump convolution of the actual periodic lift, with proposed smoothness, derivative commutation, compact support, uniform first-derivative approximation and divergence preservation. The final candidate asserts approximation of actual globally C1 compact interior tests by original smooth divergence-free tests. This was not compiled or audited before the user's scope decision and is not an established result. |
| E158 | T2 classical energy / `ClassicalEnergy` | Draft conservation argument for the actual finite-cylinder classical path, using its interior pointwise equation, derived spatial integrability/cancellation and a dominated derivative of the actual energy integral, then source endpoint continuity. It introduces no assumed energy law or pressure time derivative, but compilation and source audit were not completed. Not counted as an established result. |

T2 is excluded at the user's request rather than recorded as a blocker to the
requested formalization. U2 remains the manuscript's informal whole-space
extension claim without a supplied theorem/proof; it is not established by
the torus code. U4's global-smooth-solution interpretation remains outside
proved claims because its uniqueness premise was cited through T2 in the
source. The verified substantive scope is T1, L1–L5, U3 and both directions
of U1. This change in active scope is explicit; no unproved assertion is
relabeled as a completed Lean theorem.


### Active tree after scope cleanup

Paused Theorem 2 draft work is preserved in forward commit
`d8113d0e0bbffbff1f91766c673eb6649fe048d4`. The following cleanup commit
restores every active Lean file, the 1231-name audit and ordinary workflow to
exactly the verified `f27a1d58836307eb3a8d8c8f6628e4056b059528` state, while
retaining U1 verification evidence and this explicit source-scope record.
The cleanup uses a normal forward commit, not a force push or history rewrite.
All E146–E158 descriptions are historical excluded candidates. No T2 theorem,
strong-solution predicate, cutoff approximation or C1 auxiliary module remains
in the active build. T1/L1–L5/U3/U1 and their original source meanings are
unchanged. The active scope table and metadata distinguish the user's T2
exclusion from U2/U4's unformalized explanatory claims.

### Scope-cleanup verification

Forward cleanup commit `561164a7c89d38e8e748f3d0e33bcd455ca1dc08` passed
Mac run `49171383223`, job `151262755862`, with the complete library/Solution,
separate Challenge and all 1231 explicit transitive axiom reports. GitHub
records success by 22:18:29 UTC / 23:18:29 Berlin on 13 December 2026.
All Lean sources, audit, dependency pins and workflows are byte-identical to
the previously verified f27a1d58 snapshot, as confirmed by Git blob hashes.
Only six documentation/metadata files and the seven original U1 evidence
files differ. Thus the active proof claims remain exactly T1/L1–L5/U3/U1;
this gate does not promote any excluded T2 draft or unformalized U2/U4 claim.
Independent read-only review also confirmed the scope metadata, the 1231
distinct audit names and all 179 active module imports. Human author review
and release/registration are separate later steps.

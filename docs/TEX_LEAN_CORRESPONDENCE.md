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

The primary target is Theorem 1 with its complete proof chain. Theorem 2 and
the additional mathematical claims below remain in the inventory; they are
not silently counted as consequences already formalized or removed from
whole-paper coverage. Historical literature descriptions are bibliographic
context, not new results claimed by this project.

## Status and implication conventions

- **OPEN:** the source item has no completed, checked formalization.
- **DRAFT:** Lean source exists, but its compilation or correspondence is pending.
- **CHECKED:** the named declaration and its dependencies passed the recorded
  compiler and axiom checks. This alone does not close a source item.
- **CLOSED:** the required declaration is checked and its statement, definitions,
  dependencies and mathematical differences have been reviewed against the source.

All principal source results are initially **OPEN**. A checked helper is not a
completed numbered lemma. Verification records must identify the tested commit
and actual declarations; a promised or running workflow is not verification.

For a paper claim `P` and Lean claim `L`, record whether `L ⇒ P`, `P ⇒ L`, both,
or neither has been established. A bridge with an unproved hypothesis remains
open. Extra regularity, restricted dimensions, changed time quantifiers, or
weakened conclusions must not enter unnoticed. Target declaration names below
are assigned only when actual code exists.

## Shared conventions and definition obligations

These are source requirements. Entries explicitly marked pending are not
claims that a Lean representation or conversion theorem already exists.

| ID | Source meaning | Formal representation and bridge obligation |
|---|---|---|
| C1 | `d` is an integer greater than one; the domain is `(ℝ/ℤ)^d`. | Torus representation and probability-normalized spatial measure pending. Preserve all `d ≥ 2`, with no restriction to dimension two or three. |
| C2 | Vector norms and dot products are Euclidean; `a ⊗ b` has entries `aᵢ bⱼ`. | Coordinate functions are suitable for algebra. Ordinary `Fin d → ℝ` carries a supremum norm, so later analytic code must use a Euclidean normed representation or explicit sums of squares with proved identifications. |
| C3 | `H` consists of divergence-free vector-valued `L²` classes. No zero-mean hypothesis is imposed. | Actual divergence-free predicate and closed-space construction pending. Any quotient/representative conversions must preserve the weak equation and initial datum. |
| C4 | Time is `[0,∞)`; `u ∈ C_w([0,∞);H)` and `u(0)=u₀`. | Weak continuity means continuity of all Hilbert-space pairings. A space-time almost-everywhere class is insufficient without the representative reconstruction in the final proof. |
| C5 | Smooth divergence-free test functions can be nonzero at time zero and have compact support in the time half-line. | Exact smooth-test representation pending. A convention forcing vanishing at zero would lose the initial-data term and is unacceptable. |
| C6 | `E[v] = (1/2)∫ |v|²`; admissibility is `E[u(t)] ≤ E[u₀]` for every `t ≥ 0`. | Energy must use the Euclidean vector norm and correct spatial measure. This is not the stronger two-time inequality `E[u(t)] ≤ E[u(s)]` for all `s < t`. |
| C7 | `V_t` is a weakly measurable family of finite symmetric matrix-valued measures; positivity and trace bounds are initially almost everywhere in time. | Component measures or a vector-measure representation must carry the actual pairing, positivity and trace semantics. Replacing `V_t` by a density requires proof and is not an allowed initial simplification. |
| C8 | `D(v)=∫₀∞ e⁻ᵗ(E[u₀]−E[v(t)])dt`; `‖v‖ₑ²=∫₀∞ e⁻ᵗ‖v(t)‖₂²dt`. | Weighted measure, integrability and norm identifications pending. When generalized energy is `E[u₀]`, `D(v)=E[u₀]−(1/2)‖v‖ₑ²`. |
| C9 | Matrix positivity is quadratic-form positivity; `(A)_sym=(A+Aᵀ)/2`. | The helper module defines `symmPart`, `reynoldsStress`, `velocityIncrement` and `momentIncrement` by the displayed source formulas. It uses `Matrix.PosSemidef` and `Matrix.PosDef`; over `ℝ`, their Hermitian/quadratic-form conditions have the source's symmetric/positive meaning. The half-bound is stated pointwise on quadratic forms. Static statement comparison is complete; compilation and the later matrix-norm inequalities remain pending. |

## Principal source inventory

No entry in this table is closed by the initial finite-dimensional helper.
For each OPEN entry, the full statement relationship and dependency audit are
pending; no equivalence with an unspecified future Lean statement is asserted.

| ID | Source location | Required content | Lean coverage | Status |
|---|---|---|---|---|
| D1 | Definition 1, line 124 | Weak continuity; solenoidality; the distributional equation with its initial term for every admissible test; energy admissibility at every time. | No completed definition/bridge yet. | OPEN |
| T1 | `main-thm`, line 135 | For every `u₀ ∈ H`, one global admissible weak solution with that initial datum. | Full theorem and proof chain pending. | OPEN |
| T2 | Theorem 2, line 155 | A `C¹` Euler solution `U` and an admissible weak solution with the same initial datum agree on `[0,T]`. | Stated and cited, without proof, in the manuscript. A formal proof or suitable checked library theorem is required. | OPEN |
| D2 | `def-sub`, line 180 | Actual weak formulation, initial trace, measure-valued symmetric moment, positive semidefinite defect almost everywhere, and generalized-energy bound almost everywhere. | No completed definition/bridge yet. | OPEN |
| L1 | `existence-sub`, line 201 | For every `u₀ ∈ H` and `Ē ≥ E[u₀]`, a subsolution with initial datum `u₀` and generalized energy `Ē`. | Galerkin construction and compactness pending. | OPEN |
| L2 | `properties-sub`, line 230 | Every subsolution of generalized energy `Ē` satisfies `E[v(t)] ≤ Ē` at every time. | Almost-everywhere bound plus weak lower semicontinuity pending. | OPEN |
| L3 | `deficite-smoothing`, line 248 | From `D(v)>0`, obtain one `a>0`, one compact `I ⊂ (a,∞)` and one subsolution `(w,W)` satisfying all seven conclusions below. | Variable-scale smoothing and its measure formulation pending. | OPEN |
| L4 | `local-oscillations`, line 343 | From continuous `w,W` and positive definite `R=W−w⊗w` on `[b,c]×Tᵈ`, obtain smooth perturbations compactly supported in `(b,c)×Tᵈ`, satisfying the linear equations, zero integrated trace, strict remaining positivity and both quantitative bounds below. | Step A identities and positivity for a supplied unit eigenvector, plus the frozen-background equality, are drafted below. The maximal eigendirection and complete Steps A–D remain open. | OPEN |
| L5 | `convex-integration-step`, line 448 | One successor subsolution with `D(v_{q+1}) ≤ (1−1/(128d))D(v_q)` and `‖v_{q+1}−v_q‖ₑ ≤ 3√D(v_q)`, with the same datum and generalized energy. | Integration of L3 and L4 pending; the `D=0` case must also be covered. | OPEN |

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
| P1 | L1 proof | Fourier/Leray Galerkin ODE, global energy bound, weakly continuous subsequential velocity limit, measurable moment family, positivity and limit weak equation. | OPEN |
| P3a | L3, continuation and convex combination | Choose `a`; restart L1 at `v(a)`; glue at the common trace; prove the convex-combination defect formula and uniform energy slack. | OPEN |
| P3b | L3, variable-scale convolution | Interpret convolution of `V_t` as measures; justify derivatives distributionally, continuity at `a`, the symmetric correction and identity-matrix shift. | OPEN |
| P3c | L3, estimates | Prove positivity, strong weighted convergence and deficit control; make the time-average norm limit explicit using the needed differentiation/integration theorem; choose `θ`, then `h`, then `I`. | OPEN |
| P4a | L4 Step A, `eq:barzdef`, `reynoldscorr` | Exact rank-one identity and half-bound/positive definiteness for a supplied unit eigenvector are drafted. Choosing a maximal eigendirection and the associated trace estimate remain open. | OPEN; algebra and conditional positivity helpers DRAFT |
| P4b | L4 Step B, `eq:traceest`, `eq:reynoldsboundbelow` | Finite local partition and uniform estimates, with cuboids fixed before frequency. | OPEN; equality-only helper DRAFT |
| P4c | L4 Step C and start of D | Orthogonal unit direction using `d>1`; cutoffs with the weighted mass bound; localized potential; exact PDE identities; zero trace integral; smooth gluing on the torus. | OPEN |
| P4d | L4 Step D, `eq:zasympt` | Uniform `O(1/N)` estimates with constants independent of `N`; cosine averaging; simultaneous positivity, energy gain and cross-term estimate. | OPEN |
| P5 | L5 proof | Deficit identity, contraction arithmetic, increment bound and preservation of the actual subsolution structure. | OPEN |
| P6 | Final proof of T1 | Summable increments in weighted `L²`; local strong `L²` convergence; vanishing measure defect via its trace; tensor convergence in `L¹`; weak Euler equation; one weakly continuous representative with initial trace; all-time energy bound. | OPEN |
| U1 | Introduction, weak–strong uniqueness discussion | Nonuniqueness of admissible solutions for given data is equivalent to existence of a positive-deficit subsolution. The manuscript states this without a proof. | OPEN; scope explicitly tracked |
| U2 | Introduction, limitations | Extension to `ℝᵈ` with modifications. No whole-space theorem or proof is supplied. | OPEN; torus development does not establish this claim |
| U3 | Introduction, limitations | The constructed solution has `E[u(t)]=E[u₀]` for almost every time. | OPEN; should follow from weighted convergence and vanishing deficit, with the representative bridge |
| U4 | Introduction, weak–strong uniqueness discussion | A global smooth solution leaves the construction inactive; there is no conflict with uniqueness. | OPEN; requires the relevant uniqueness/zero-deficit argument |

### Actual helper declarations

Module: `AdmissibleEuler/MatrixPerturbation.lean`. Every name in this table has
namespace prefix `AdmissibleEuler.MatrixPerturbation.`. All fifteen declarations
are **DRAFT**: their definitions, algebraic statements and supplied-eigenvector
positivity statements have been compared with the source, but Actions compilation
and transitive axiom checks are pending. The initial workflow checks an earlier
snapshot; it must not be used as evidence for later additions. The module does
not choose a maximal eigenvector or construct a localized PDE perturbation.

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

The corresponding `Solution.lean` exports are
`AdmissibleEuler.stress_cancellation` and
`AdmissibleEuler.rank_one_perturbation_posDef`. They respectively expose the
expanded cancellation formula and the supplied-unit-eigenvector positive-definite
rank-one update, for separate Challenge/Solution comparison. Their assumptions
match the actual helpers above. Both wrappers are **DRAFT** and add no further
mathematical coverage; neither is the main Euler theorem.

## Difference and proof-expansion record

Record mathematical and representational differences, not routine tactic edits.
At this initial stage, no source correction or accepted weakening has been made.
Entries below describe planned first translations or identified proof-expansion
obligations; their verification must be updated after actual code is reviewed.

| ID | Source / Lean location | Difference and mathematical effect | Justification and verification |
|---|---|---|---|
| R1 | P4a / `AdmissibleEuler/MatrixPerturbation.lean` | Coordinate vectors use `ι → ℝ`, outer products use `Matrix.vecMulVec`, symmetry uses transpose, and finite dot products use `dotProduct`. These are the source's coordinate formulas, with no analytic norm claim. | Actual definition bodies and the specialization `ι := Fin d` compared statically. Trace, matrix-vector action and quadratic-form helpers require a finite index type; entrywise identities do not. Actions verification pending. |
| G1 | Equation `reynoldscorr` / `AdmissibleEuler.MatrixPerturbation.reynoldsStress_perturbation` | The identity is stated for arbitrary index type and arbitrary `W`, without source positivity/symmetry hypotheses or `d>1`. This is a stronger helper; specialization recovers the source identity (`L ⇒ P`). | Entrywise polynomial expansion agrees with the equality. Static source comparison passed; compilation/axioms pending. Neither the whole Step A nor L4 is thereby proved. |
| G2 | Equality in `eq:reynoldsboundbelow` / `reynoldsStress_frozen_perturbation` in the same namespace | Cancel the source's separately added/subtracted frozen stress and use `R−r²n⊗n+2r((wBar−w)⊗n)_sym`. Adding/subtracting that same frozen stress recovers the source equality. The source's inequality remains entirely open. | Both directions for the algebraic reformulation follow by matrix addition/cancellation; actual entrywise formula compared statically. No symmetry, positivity or closeness estimate is assumed or proved here. Compilation pending. |
| G3 | P4a half-bound and strict positivity / `rankOne_sub_half_quadratic`, `rankOne_sub_posDef`, `reynoldsStress_perturbation_posDef` | Make the paper's already chosen unit eigenvector and eigenvalue explicit hypotheses. The half-bound also holds for semidefinite `R` and any eigendirection, not just a maximal one. Specializing to the source's positive definite matrix and maximal pair recovers these source conclusions (`L ⇒ P` for this conditional step). This is not an existence theorem for that pair or the whole Step A. | The assumptions `n·n=1`, `Rn=λn`, `r²≤λ/2` were inspected. The quadratic domination estimate is derived by `eigenvector_quadratic_le`, not assumed. Real Hermitian matrices give the source symmetry; the pointwise quadratic inequality states the source matrix order. Static comparison passed; compilation/axioms pending. |
| E1 | P4a / the symmetry and trace helpers listed above | Expand implicit symmetry/trace calculations into named lemmas; add the explicit general and unit-direction trace reductions as helper consequences of the same identity. | Same algebraic argument. Finite-index assumptions and the unit hypothesis were inspected. No additional substantive paper theorem is claimed. Compilation/axioms pending. |
| E2 | P1, P3b, P3c, P6 / no Lean declarations yet | Expand compactness, measure convolution, time differentiation and representative-selection steps compressed in the paper. These are formalization obligations, not findings that the paper is wrong. | Exact theorem choices and any replacement arguments must be recorded when implemented. No unproved analytical premise may close T1. |
| E3 | P4a's one-sentence positivity argument / `outer_self_mulVec`, `quadratic_outer_self`, `eigenvector_quadratic_le` | Expand the argument by testing positivity on `x−(n·x)n`, using the actual symmetry and eigenvector identity, and then subtracting the rank-one quadratic form. This supplies a direct proof of the half-bound without first constructing a whole eigenbasis. | Mathematical derivation reviewed statically. All finite-index, symmetry, unit and eigenvector assumptions are visible. No new positivity premise equivalent to the desired conclusion is introduced; compiler/axiom checks pending. |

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

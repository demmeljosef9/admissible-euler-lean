# Admissible Euler: Lean formalization workflow

The current mathematical scope is recorded in [CORRESPONDENCE.md](../CORRESPONDENCE.md),
and the development checkpoint in [STATUS.md](../STATUS.md). Historical plans
and compilation records are in [archive/](archive/). This document specifies
the contribution and verification workflow.

## 1. Goal and completion standard

Develop the formalization of the supplied admissible Euler paper with eventual Palomar registration in view. The main theorem and its proof chain come first. Inventory the remaining mathematical claims as well, and record their coverage explicitly. Any proposed reduction of the target scope must be identified rather than silently adopted.

Distinguish the paper's original results from introductory background when
describing formalization coverage. Record any background result actually used
by the Lean proofs as an external mathematical input.

The final deliverable has three parts: checked Lean proofs; a reproducible repository snapshot prepared for Palomar; and a complete account of how that snapshot corresponds to the supplied LaTeX. Formal proof checking and mathematical correspondence are separate obligations.

Palomar records a fixed public GitHub commit and subjects it to mechanical checks and automated review. Passing our checks establishes submission readiness, not guaranteed registration. Its review does not replace the author's mathematical comparison of the paper with Lean. [About Palomar](https://palomar-registry.org/about)

## 2. Establish the manuscript baseline

When the files arrive:

1. Identify the authoritative TeX sources, bibliography, auxiliary inputs, and matching PDF.
2. Record their version and commit or checksums. Retain the supplied text as the comparison baseline.
3. Inventory definitions, numbered results, important unnumbered claims, estimates, and external mathematical inputs. Use stable TeX labels or precise section/equation references.
4. Record the intended target scope. A result used from mathlib still needs a source correspondence entry.
5. If the manuscript later changes, record the new baseline and revisit every affected Lean statement and correspondence entry.

If formalization reveals an apparent error or missing justification, record the original passage, the exact issue, and a proposed repair. Keep that finding distinct from an implementation obstruction. Do not silently rewrite the reference manuscript or weaken the formal target to make a proof compile.

## 3. Repository organization

Use the official [Palomar starter](https://github.com/PalomarRegistry/PalomarTemplate) as a structural reference, adapting any repository the user supplies. Keep normal proof development modular.

| File or directory | Project role |
|---|---|
| `paper/` | Reference manuscript files and version information, with their recorded attribution and licensing. |
| `lean-toolchain`, Lake configuration, `lake-manifest.json` | Compatible, pinned Lean and library versions. |
| `Challenge.lean` | Compact mathematical specification of the advertised result and the definitions determining its meaning. |
| `Solution.lean` | The corresponding declarations proved using the development. |
| `AdmissibleEuler/` | Mathematical definitions, auxiliary lemmas, and proofs used by the Solution. |
| `comparator.json` | The declarations to be checked against the Challenge. |
| `formalization.yaml` | Structured sources, attribution, automation, scope, correspondence, and review information. |
| `CORRESPONDENCE.md` | The current mathematical comparison, statement map and proof differences. |
| `AGENTS.md` | Instructions implementing this workflow. |
| `STATUS.md` | Current dependencies, completed mathematical steps, remaining problems, and next action. |

The source licence and metadata must agree. Distinguish the paper's bibliographic authors from formalization contributors and responsible maintainers; record AI assistance in its appropriate fields. Do not invent endorsements, reviewer participation, model identities, elapsed effort, or monetary costs.

### Statement architecture

Prefer mathlib for the Challenge's imports. Current policy excludes project-specific files from its transitive import closure. Therefore, any project-specific notions needed to understand the theorem must be defined transparently in the Challenge itself; it cannot simply import `AdmissibleEuler.Definitions`. Comparator must also preserve the meanings of the definitions on which the theorem depends. [Submission policy, sections 2.2–2.4](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

In particular, weak solution, admissibility, initial data, and energy must have actual definitions in the specification. An unspecified predicate or an assumed existence property must not stand in for one of these notions.

The Challenge and Solution are compiled in separate environments. The deliberate theorem holes permitted in Challenge are distinguished from unfinished proofs in the development. The completed Solution must depend only on `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`, `Lean.ofReduceBool`, or custom axiom may enter its proof dependencies. [Submission guide](https://palomar-registry.org/how-to-submit)

Use Lean's `module` system from the beginning. Current limits are 1,000 lines and 100 KiB for Challenge, and 10,000 physical lines for each regular Lean source file in the submitted repository. Keep the specification substantially smaller where practical. [Submission guide](https://palomar-registry.org/how-to-submit)

## 4. The TeX–Lean correspondence record

Maintain `CORRESPONDENCE.md` throughout development. Update it in the same commit as each relevant mathematical change. Every principal paper result has an entry, including results that remain open. Every advertised Lean result has a source reference or is identified as an additional result.

### Shared conventions

Start with a compact glossary explaining common translation choices: representations of the torus and vector spaces, functions versus almost-everywhere equivalence classes, tensor conventions, measures, time intervals, and notation. Individual entries refer to those conventions. Record all mathematical and representational differences; routine tactic syntax does not need its own entry.

### Required information for each result

| Field | Required content |
|---|---|
| Source | Manuscript version, TeX label or precise location, and the mathematical claim. |
| Lean | Fully qualified declaration names and module paths; multiple declarations may implement one paper step. |
| Statement relationship | Same statement under recorded conventions, equivalent reformulation, one-way implication, partial coverage, or not yet formalized. |
| Exact difference | Changed assumptions, quantifiers, conclusions, constants, domains, endpoints, definitions, or representations. Write “none identified” only after the comparison. |
| Mathematical effect | State which implication holds between the Lean result and the paper result, and which claim remains unestablished. |
| Justification | A proved conversion lemma where appropriate, or a precise mathematical explanation with its review status. An unproved bridge remains open. |
| Proof relationship | Same argument, expanded details, replacement argument, use of a library theorem, or incomplete argument; explain substantive changes. |
| Verification | Whether it is only stated, proved conditionally, compiled, audited, and reviewed for correspondence; include remaining dependencies. |

If the paper statement is P and the Lean statement is L, record the direction explicitly. Proving L implies P is sufficient to recover the paper's result, but any stronger claim L must be described. Proving only P implies L does not recover P from the Lean proof. Claim equivalence only when both directions are justified.

Record statement differences separately from proof differences. A replacement proof may establish precisely the same result. Conversely, faithfully imitating the paper's proof structure does not establish that its hypotheses or conclusion were translated correctly.

Classify apparent source errors separately from missing formalization infrastructure. A theorem that assumes an unproved analytical ingredient is a conditional intermediate result until that ingredient is supplied.

### Euler-specific comparison points

Check dimension and domain; arbitrary divergence-free initial data and their mean; quantifier order; time horizon; function spaces; weak continuity; the initial trace; test-function classes and the weak equation; positivity of measure-valued stresses; the time quantifier in the energy inequality; and all constants or parameter restrictions used in the proof. Inspect implicit and typeclass assumptions, uniformity of constants, and whether simultaneous conclusions hold for the same solution or sequence. Rule out accidentally empty data classes or circular assumptions.

For example, an almost-everywhere energy bound and a bound at every time need a justified passage between them. The log must identify the corresponding argument. This is a checking requirement, not an assertion that the supplied paper or future Lean code contains such a discrepancy.

### Synchronize the registry metadata

Keep the readable log authoritative for detailed comparisons. Summarize its actual findings in `formalization.yaml`, including `fidelity.divergences`, `alignment.statements`, and `status.scope`. Link the log from the README and include substantive qualifications directly in the metadata or narrative that Palomar reads. The official template supplies these fields. [Metadata template](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/formalization.yaml)

## 5. Work cycle

For each mathematical task:

1. Select an actual dependency of the target theorem and identify its manuscript location.
2. State the Lean goal and inspect its assumptions and definitions before extended proof search.
3. Prove a small coherent piece and run a targeted compilation check.
4. Review the proof's dependencies and the statement's meaning. Parallel work may help independent lemmas; one integrator maintains the specification and correspondence record.
5. Update the comparison record and any affected metadata in the same change.
6. Integrate with a complete build and appropriate audits. Record the tested commit and remaining mathematical tasks.

Routine implementation choices proceed autonomously. A proposed change to the advertised theorem or manuscript is explicitly presented as a mathematical change, with its consequences and available options. Progress reports describe completed paper arguments and remaining obligations.

## 6. Verification environments

Preserve the user's preference for Lean compilation through GitHub Actions. Use the Mac runner for ordinary targeted and full builds. Add a Linux Actions job for the sandboxed Palomar checks: the official starter's complete verification uses Linux and bubblewrap, together with the documented runtime tools. [Starter verification instructions](https://github.com/PalomarRegistry/PalomarTemplate)

Build the Challenge separately and keep its deliberate statement holes out of the proof-completion count. Audit the Solution and all dependencies of the results claimed complete. Ensure that the actual target declarations are included in the relevant build and Comparator configuration.

Choose a supported Lean/mathlib pair when configuring the repository and pin it. Check current Palomar compatibility again before release. Use the official Comparator workflow and independent-kernel checks as supported by those pins; a source-text search for `sorry` alone is not adequate.

For a public release candidate, use Palomar's reusable mechanical preflight at an exact workflow revision where appropriate. It uses the registry verifier but does not itself submit or register the project. [Verification implementation](https://github.com/PalomarRegistry/PalomarSubmission)

## 7. First milestone after files and repository arrive

Establish the baseline, claim inventory, concise Euler specification, and initial comparison entries. Verify the runner and ordinary build, then exercise the separate Challenge/Solution comparison on a completed small result. Clearly distinguish this infrastructure check from completion of the paper's main theorem.

Begin with a useful finite-dimensional piece of the perturbation argument while auditing the larger analytical dependencies, especially Galerkin compactness and smoothing. The exact task order will follow the supplied source and actual mathlib availability.

## 8. Final release and submission preparation

Before describing the project as ready:

- The advertised results have complete checked proofs, with all substantive intermediate hypotheses discharged.
- The manuscript inventory has been reviewed from beginning to end. Remaining unformalized material is explicitly identified; a partial result is not described as the entire paper.
- The final Challenge and its definitions have been compared with the reference TeX, independently of proof compilation.
- The correspondence record covers statement changes, representation choices, alternative arguments, expanded steps, external inputs, and any source corrections. Its implications and bridge status are accurate.
- Clean builds, axiom checks, Comparator, and the applicable independent checks pass for the release candidate.
- Metadata, attribution, licensing, review status, source links, and known limitations match the code and comparison record. Template placeholders have been removed.
- The public release snapshot is identified by its full commit SHA, with pinned dependencies and reproducible verification instructions.

Deliver the Lean source, the completed comparison report, verification evidence, and exact submission details together. Submission and eventual registration remain distinct later steps. Palomar gives the submitter its review before registration; the final public registration decision follows review of that concrete result. [Submission process](https://palomar-registry.org/how-to-submit)

Recheck the current registry rules at that stage. This document fixes our mathematical workflow while allowing the technical packaging to follow verified policy changes.

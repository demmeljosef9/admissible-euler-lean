# Project instructions

## Goal and source

Formalize the supplied admissible Euler paper and prepare eventual Palomar
registration. Preserve the manuscript's actual statements and definitions.
The reference files are `paper/main.tex` and `paper/2612.15427v1.pdf`, with
hashes in `paper/BASELINE.json`. Read `CORRESPONDENCE.md`,
`docs/WORKFLOW.md`, and `STATUS.md` before continuing. Historical entries in
`docs/archive/` are not an active task list.

## Mathematical fidelity

- Keep each result tied to a source label or precise passage.
- Record all mathematical statement and proof differences in the correspondence
  report in the same commit as the change. Shared representation conventions
  can be recorded once and referenced.
- Record the logical implication between source and Lean statements; an
  unproved equivalence bridge remains open.
- Do not add smoothness, zero-mean, dimension, time, or other hypotheses to the
  main target merely to obtain a proof. Preserve common witnesses, quantifier
  order, and bounds at every time.
- Coordinate vectors `Fin d → ℝ` have the ordinary function-space norm. Do not
  confuse it with Euclidean length. Use EuclideanSpace or explicit dot products
  and prove any required identification.
- A proof conditional on an unproved analytical ingredient is intermediate work.
- Report source errors separately from formalization gaps; retain the reference
  manuscript while presenting any proposed correction explicitly.

## Compilation and checks

- All Lean/Lake execution runs through GitHub Actions. Do not run Lean or Lake
  in the ChatGPT scratch environment. Local source editing and Python checks
  are permitted.
- Keep Lean, mathlib, and transitive pins fixed; upgrades are deliberate changes.
- Compile Challenge and Solution in separate environments. Never import both.
- The Challenge imports only permitted canonical libraries; it cannot import
  this project's definition modules. Essential meanings must be explicit.
- Deliberate Challenge holes are allowed. Completed Solution proofs and their
  dependencies use only propext, Classical.choice, and Quot.sound. No custom
  axioms, sorryAx, native_decide/Lean.ofReduceBool, or hidden proof assumptions.
- Run targeted checks while developing, then the full build and explicit axiom
  audit. A passing build is not by itself a source-correspondence review.
- Use Lean's module system in every source file. Respect Palomar's current
  source-size and Challenge-size requirements.

## Integration

- The initial formalization is integrated on `main` at the user's request.
- Use development branches for subsequent changes and keep new PRs draft
  until review.
- Prefer small complete mathematical results. Do not expand administrative
  machinery or add tests that merely repeat the implementation.
- Root/integrator owns shared configuration and public statement wrappers;
  delegate nonoverlapping proof files and reviews.
- Keep STATUS concise, with actual tested commits/runs and next mathematical
  tasks. Do not describe uncompiled work as checked or promise background work.
- Josef Demmel approved the Apache-2.0 licence and public release on
  15 December 2026. Integrate the release and run the official public-source
  preflight under that authorization. Palomar submission and registration
  remain separate later actions.

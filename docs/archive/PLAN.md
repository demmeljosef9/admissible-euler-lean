> Historical document preserved from commit `2b83a98214e7aa7f8c993409a0e79d6f97877aa1`.
> Its dated statuses describe development at the time. Current mathematical coverage
> is in [CORRESPONDENCE.md](../../CORRESPONDENCE.md); current checks are in
> [docs/VERIFICATION.md](../VERIFICATION.md). Relative evidence links have been adjusted.
> Review-status wording was updated on 15 December 2026; see the
> [archive note](README.md).

# Completed proof scope and review plan

The active requested mathematical scope is complete: Theorem 1, its full
Lemmas 1–5 proof chain, the same-solution a.e. energy equality U3, and both
directions of the nonuniqueness/positive-deficit equivalence U1.
Theorem 2 is excluded at the user's explicit request.

## Checked dependency chain

1. Construct an actual Galerkin subsolution with arbitrary mean, exact initial
   datum, singular moments and original tests.
2. Restart and smooth using the actual variable-scale kernel, retaining all
   source smoothing estimates and common witnesses.
3. Construct the actual localized oscillation and quantitative successor with
   the source constants; iterate to the genuine weighted limit and its weakly
   continuous admissible representative.
4. Transfer zero weighted deficit to that same solution for a.e. energy equality.
5. For U1, derive the genuine subsolution of every admissible solution, use the
   exact midpoint identity for the forward implication, and preserve a separating
   smooth scalar pairing through two actual iterations for the converse.

## Verification

The full library/Solution build, separate Challenge and all **1231 explicit
transitive axiom checks** passed at
[`f27a1d58836307eb3a8d8c8f6628e4056b059528`](https://github.com/demmeljosef9/admissible-euler-lean/tree/f27a1d58836307eb3a8d8c8f6628e4056b059528),
[Mac run 49169305950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49169305950),
job `151256126017`, at 21:59:56 UTC / 22:59:56 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The artifact ZIP hash, exact source commit and every report were independently
verified against the unchanged 1231-name list; parsed JSON equals the saved
artifact JSON. Original evidence is in `docs/verification/2026-12-13-nonuniqueness`.

The primary-existence snapshot passed the official Comparator at
[`0eb54e0216270a03e1b87a3f2562936b2fe587de`](https://github.com/demmeljosef9/admissible-euler-lean/tree/0eb54e0216270a03e1b87a3f2562936b2fe587de),
[Linux run 49161681914](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49161681914).
All nine theorem types and thirteen canonical definitions were accepted in
separate environments, and con-ron, Nanoda and Lean's default kernel accepted
the exported proof. Con-ron reports 72,000 accepted declarations. Evidence:
`docs/verification/2026-12-13-comparator`.

That independent-kernel result applies to its exact primary-existence snapshot.
The new U1 theorem has the separate full Mac build and 1231-target axiom
verification above; an independent Comparator check of U1 is not claimed.
Nine deliberate Challenge statement holes remain separate from all Solution
proof-completion claims. Source comparison was independently AI-reviewed.

## Scope and next review steps

Theorem 2 is **excluded at the user's explicit request** on 13 December 2026.
Its unfinished candidate development was removed from the active proof tree
and preserved in commit history at
[`d8113d0e`](https://github.com/demmeljosef9/admissible-euler-lean/tree/d8113d0e0bbffbff1f91766c673eb6649fe048d4).
No T2 candidate is counted as a proved result or a blocker to the requested scope.

The informal whole-space extension U2 and global-smooth-solution inactivity
interpretation U4 are not formalized. U3 is almost-everywhere energy equality,
not all-time equality or a two-time energy inequality. The periodic-lift and
real-time-extension conventions R6/R7 and a.e.-measurable auxiliary moment
convention R9 remain explicit in the correspondence ledger. Their alternative
formalism equivalences are not claimed. Source bytes and dependency pins are
unchanged.

All Lean/Lake execution runs through GitHub Actions. Ordinary builds use the
Mac ARM64 runner; Comparator uses Linux. [PR #1](https://github.com/demmeljosef9/admissible-euler-lean/pull/1)
remains draft. Licensing, final release review and Palomar registration remain
later steps. No merge, release or registration has occurred.

Keep checked proof snapshots and the TeX–Lean correspondence explicit during
review. A new mathematical source change requires its own Actions build/audit.
No theorem-2 task remains active and no background continuation is promised.

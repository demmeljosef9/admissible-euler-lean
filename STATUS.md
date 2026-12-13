# Formalization status

Updated: 13 December 2026.

## Verified substantive scope

**T1, Lemmas 1–5, U3 and both directions of U1 are proved and axiom-audited.**

For every d>1 and arbitrary divergence-free Euclidean L² datum on the unit
torus, the construction gives one global weakly continuous Euler solution
with the prescribed initial datum and kinetic energy bounded by its initial
energy at every nonnegative time. The same constructed solution has equality
to its initial energy almost everywhere. No zero-mean or extra regularity
hypothesis is imposed.

The full Lemmas 1–5 proof chain constructs the Galerkin subsolution, actual
smoothing, localized oscillation, quantitative successor, iterating sequence,
weighted limit and weakly continuous representative. No analytic existence
premise remains in the final theorem.

U1 is also complete: admissible nonuniqueness for any fixed datum is equivalent
to existence of a positive-deficit subsolution with that same datum and exact
initial-energy ceiling. Distinctness is at a nonnegative time. The forward
proof uses the actual midpoint; the converse constructs two solutions while
preserving one separating smooth test pairing through the iterations.

## Exact verification

The full library/Solution build, separate Challenge and all **1231 explicit
transitive axiom checks** passed at
[`f27a1d58836307eb3a8d8c8f6628e4056b059528`](https://github.com/demmeljosef9/admissible-euler-lean/tree/f27a1d58836307eb3a8d8c8f6628e4056b059528),
[Mac run 49169305950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49169305950),
job `151256126017`, at 21:59:56 UTC / 22:59:56 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The artifact ZIP hash, exact source commit and every report were independently
verified against the unchanged 1231-name list; parsed JSON equals the saved
artifact JSON. Original evidence is in `docs/verification/2026-12-13-nonuniqueness`.

## Independent primary-existence check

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
proof-completion claims. Source comparison was independently AI-reviewed;
human author review is not claimed.

## Scope decision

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

## Review status

All Lean/Lake execution runs through GitHub Actions. Ordinary builds use the
Mac ARM64 runner; Comparator uses Linux. [PR #1](https://github.com/demmeljosef9/admissible-euler-lean/pull/1)
remains draft. Licensing, final release review and Palomar registration remain
later steps. No merge, release or registration has occurred.

The active Lean tree, audit and ordinary workflow were restored to the
verified f27a1d58 proof snapshot by forward commit
`561164a7c89d38e8e748f3d0e33bcd455ca1dc08`. Git blob comparison confirms
that only documentation and preserved verification evidence differ.
[Mac run 49171383223](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49171383223),
job `151262755862`, passed the full library/Solution build, separate Challenge
and all 1231 axiom checks; GitHub records success at 22:18:29 UTC / 23:18:29
Berlin on 13 December 2026. No further T2 development is active.

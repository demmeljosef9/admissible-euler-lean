# Current checkpoint

Updated: 14 December 2026.

## Mathematical scope

Theorem 1, Lemmas 1–5, the same-solution a.e. energy equality, and both
directions of the nonuniqueness criterion are proved and axiom-audited under
the explicit conventions in [CORRESPONDENCE.md](CORRESPONDENCE.md).

Theorem 2 is excluded at the user's request. Its unfinished drafts are preserved
in [commit d8113d0e](https://github.com/demmeljosef9/admissible-euler-lean/tree/d8113d0e0bbffbff1f91766c673eb6649fe048d4).
The informal whole-space extension and global-smooth-solution inactivity
remark are not formalized.

## Verification

| Check | Exact snapshot | Result |
|---|---|---|
| Complete library/Solution, separate Challenge, 1,231 axiom reports | `561164a7c89d38e8e748f3d0e33bcd455ca1dc08` | [Run 49171383223: passed](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49171383223) |
| Full nonuniqueness proof, original saved artifact | `f27a1d58836307eb3a8d8c8f6628e4056b059528` | [Run 49169305950: passed](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49169305950) |
| Independent primary-existence Comparator and kernel checks | `0eb54e0216270a03e1b87a3f2562936b2fe587de` | [Run 49161681914: passed](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49161681914) |

The proof source at the first two snapshots is identical. The documentation
cleanup adds the readable comparison and archives obsolete plans and logs;
it changes no Lean source, dependency, proof-check script, workflow or manuscript
byte. See [docs/VERIFICATION.md](docs/VERIFICATION.md) for precise evidence and
the distinction between the current proof audit and the earlier Comparator scope.

## Continuation

Start with [README.md](README.md) and [CORRESPONDENCE.md](CORRESPONDENCE.md).
The latter is the current statement/proof comparison; entries in
[docs/archive/](docs/archive/) retain their historical statuses and are not
an active task list.

`main` contains the completed requested scope and companion files, integrated
through [PR #1](https://github.com/demmeljosef9/admissible-euler-lean/pull/1)
at the user's request on 14 December 2026. Subsequent changes use development
branches and pull requests.
Human author review, release licensing and Palomar registration are later
steps. Any future mathematical change requires an updated correspondence
entry and its own Actions verification. Theorem 2 has no active task.

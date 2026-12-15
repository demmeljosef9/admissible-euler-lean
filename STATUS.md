# Current checkpoint

Updated: 15 December 2026.

## Mathematical scope

Theorem 1, Lemmas 1–5, the same-solution a.e. energy equality, and both
directions of the nonuniqueness criterion are proved and axiom-audited under
the explicit conventions in [CORRESPONDENCE.md](CORRESPONDENCE.md).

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

## Palomar release candidate

The submission package now exposes the proved nonuniqueness criterion in
the independent Challenge as well as the main existence/a.e.-energy result.
It selects ten theorems and fifteen transparent definitions. The two new
representation bridges and final wrapper expand the axiom audit to 1,234
targets; their fresh Actions checks are required before the candidate is
described as verified. The mathematical library and dependency pins are
unchanged.

Metadata follows v0.4. The private release candidate proposes Apache-2.0
for the formalization; the reference manuscript retains CC-BY-4.0. See
[docs/PALOMAR.md](docs/PALOMAR.md) for the submission fields and release steps.

## Continuation

Start with [README.md](README.md) and [CORRESPONDENCE.md](CORRESPONDENCE.md).
The latter is the current statement/proof comparison; entries in
[docs/archive/](docs/archive/) retain their historical statuses and are not
an active task list.

`main` contains the completed requested scope and companion files, integrated
through [PR #1](https://github.com/demmeljosef9/admissible-euler-lean/pull/1)
at the user's request on 14 December 2026. Subsequent changes use development
branches and pull requests.
On 15 December 2026, Josef Demmel inspected the repository and Lean sources
and confirmed that he was satisfied with them. Release licensing and Palomar
registration are later steps. Any future mathematical change requires an
updated correspondence entry and its own Actions verification.

> Historical document preserved from commit `2b83a98214e7aa7f8c993409a0e79d6f97877aa1`.
> Its dated statuses describe development at the time. Current mathematical coverage
> is in [CORRESPONDENCE.md](../../CORRESPONDENCE.md); current checks are in
> [docs/VERIFICATION.md](../VERIFICATION.md). Relative evidence links have been adjusted.

# Latest verified proof scope: T1, L1–L5, U3 and U1

The full library/Solution build, separate Challenge and all **1231 explicit
transitive axiom checks** passed at
[`f27a1d58836307eb3a8d8c8f6628e4056b059528`](https://github.com/demmeljosef9/admissible-euler-lean/tree/f27a1d58836307eb3a8d8c8f6628e4056b059528),
[Mac run 49169305950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49169305950),
job `151256126017`, at 21:59:56 UTC / 22:59:56 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The artifact ZIP hash, exact source commit and every report were independently
verified against the unchanged 1231-name list; parsed JSON equals the saved
artifact JSON. Original evidence is in `docs/verification/2026-12-13-nonuniqueness`.

Theorem 2 was subsequently excluded by the user. The active proof tree is
restored to this exact verified Lean snapshot; its unverified T2 continuation
is retained only in history at d8113d0e. Earlier chronological checkpoints
below retain their historical scope labels and counts.

## Verified scope cleanup

The forward cleanup commit `561164a7c89d38e8e748f3d0e33bcd455ca1dc08`
passed [Mac run 49171383223](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49171383223),
job `151262755862`: full library/Solution, separate Challenge and every
1231-target transitive axiom report. The job log explicitly records
`Axiom audit passed for 1231 declarations` at 22:18:18 UTC, and GitHub
records overall success by 22:18:29 UTC / 23:18:29 Berlin on 13 December 2026.
All Lean source, the audit, dependencies and workflows have exactly the same
Git blob hashes as the verified f27a1d58 snapshot. The only tree differences
are six documentation/metadata files and seven preserved U1 evidence files.
The original f27a1d58 artifact remains the exact substantive proof evidence.
No T2 candidate survives in the active code, and no new proof is asserted
by the cleanup.

---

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

---

# Complete weighted-smoothing verification: 13 December

The full library/Solution build, separate Challenge build and all **1067
transitive axiom checks** passed at
[`db20fcba644354375d363eaca0c88079609264fe`](https://github.com/demmeljosef9/admissible-euler-lean/tree/db20fcba644354375d363eaca0c88079609264fe),
[Mac ARM64 run 49151369657](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49151369657),
job `151198789601`, at 19:12:24 UTC / 20:12:24 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 1067-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-weighted-smoothing`.

Artifact `16691014517` has independently verified SHA-256
`12d010a3fc94ebe6503a60f5e1e40c662e076cc3a7d4f85d902d359894161369`.
Its tested commit and all 1067 unique reports exactly match the unchanged
audit list and independent parser output. E92-E101/G42-G43 are CHECKED.
All 991 predecessor reports are retained. The final compiler repairs concern
explicit functions, continuous-map zero/support and typed composition; public
statements, constants, hypotheses, witnesses and proof options are unchanged.

This verifies actual strong weighted convergence and arbitrary positive-scale
selection, continuous actual velocity and signed principal-moment fields,
spatial convolution identities, moving tests and smooth perturbation closure.
It does not close the corrected moment equation or full Lemma 3. Only after
independent verification was the audit expanded to the 104 new DRAFT targets
in the 1171-target gate. Lemmas 1, 2 and 4 remain complete under recorded
conventions. No human review, release or registration is claimed.

---

# Complete local oscillation verification: 13 December

The full library/Solution build, separate Challenge build and all **991
transitive axiom checks** passed at
[`4e0c183b793017768902937b922a372af6381f0a`](https://github.com/demmeljosef9/admissible-euler-lean/tree/4e0c183b793017768902937b922a372af6381f0a),
[Mac ARM64 run 49147387885](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49147387885),
job `151186130425`, at 18:34:40 UTC / 19:34:40 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 991-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-local-oscillation`.

Artifact `16690357333` has independently verified SHA-256
`199c35b3b2ecab7a3a3c95c880b00d687bf24fc07f7cda5441707e3f9db5c8fb`.
Its tested commit and all 991 unique reports exactly match the unchanged
audit list and independent parser output. G39/G40/E89/G41/E90/E91 are CHECKED.
The full source Lemma 4 theorem has an allowed transitive axiom report.

The preceding compiler passes isolated expression normalization, scalar
continuity/structure inference, a probability-mass lemma spelling and one
cumulative elaboration heartbeat. Splitting the latter into private proofs
resolved it without increasing any heartbeat/transparency option. Public
mathematical statements, exact constants, source hypotheses and witnesses
remained unchanged. Full pass 49147387885 includes every predecessor target.

Only after independently verifying this evidence was the audit expanded to
76 further DRAFT targets in the 1067-target gate. Lemmas 1, 2 and 4 are
complete under the recorded conventions. Lemmas 3/5 and Theorem 1 remain
open; no human review is claimed.

---

# Complete spectral-family verification: 13 December

The full library/Solution build, separate Challenge build and all **953
transitive axiom checks** passed at
[`45846c62f60fe0296374ebd7c4b88971948bb84d`](https://github.com/demmeljosef9/admissible-euler-lean/tree/45846c62f60fe0296374ebd7c4b88971948bb84d),
[Mac ARM64 run 49145067659](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49145067659),
job `151178714340`, at 18:12:56 UTC / 19:12:56 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 953-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-spectral-family`.

Artifact `16689925051` has independently verified SHA-256
`9c68ac45cdaca1e41db514aee10d1202fe95e5425db00d1fc389d1008a1588e1`.
Its tested commit and all 953 unique reports exactly match the unchanged
audit list and independent parser output. E87/E88/G34–G38 are CHECKED.
Runs 49143871307 and 49144422027 isolated two folded-expression repairs,
an unavailable tactic import and a reserved local proof identifier. Their
repairs changed no public mathematical statements or source assumptions.

The full 905-target predecessor at `fa04c42d4bd2faf7ff40c6a43a7b7bf5c03d335f`,
run `49143203711`, was independently verified at 17:55:35 UTC / 18:55:35 Berlin.
Its artifact `16688128890` has SHA-256
`f605d8a1ef565b01144004d5b7145bef3ccc243140ef9711a64e5dee4aa6dbd6`;
exact saved evidence is in `verification/2026-12-13-averaging-and-finite-waves`.

Only after verifying the 953-target evidence was the audit expanded to the
38 new candidates in the 991-target gate. They include the full source
Lemma 4 witness construction, which remains DRAFT until that gate passes.
Lemmas 1 and 2 remain complete under the recorded conventions; Lemmas 3–5
and Theorem 1 are not yet complete. No human review is claimed.

---

# Complete translation and actual-cell verification: 13 December

The full library/Solution build, separate Challenge build and all **863
transitive axiom checks** passed at
[`51267a23ee89d4358fb55e7b04f29c5925dac0de`](https://github.com/demmeljosef9/admissible-euler-lean/tree/51267a23ee89d4358fb55e7b04f29c5925dac0de),
[Mac ARM64 run 49141396359](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49141396359),
job `151166928713`, at 17:37:31 UTC / 18:37:31 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 863-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-translations-and-cells`.

Artifact `16687214659` has verified SHA-256
`f11733a3bcf5bb87f56c67f0fdbe1838692c09157e2f66c0626c2dc52212229f`.
The artifact commit and all 863 unique reports exactly match the independent
parser applied to the unchanged audit list. Evidence includes the raw job log,
axiom reports, tested commit and per-file checksums. E84/G30 are CHECKED.

Runs 49140358476, 49140674398 and 49141076036 isolated the translation-map
coercion and explicit coordinate-bound elaboration errors. The repairs
preserved every public statement, volume, norm and source hypothesis. No
source bytes, dependency pins, heartbeat or transparency settings changed.

The audit was expanded only after saving and independently verifying this
evidence. The next 42 DRAFT targets request the full 905-target gate for
actual kernel moments and velocity averaging, the local-cylinder cross-term
limit, and finite-wave regularity/equations/energy/common-frequency bounds.
These remain supporting construction results; Lemmas 3–5 and Theorem 1
are not complete. Lemmas 1 and 2 remain complete under the recorded conventions.

---

# Complete restart and localization verification: 13 December

The full library/Solution build, separate Challenge build and all **836
transitive axiom checks** passed at
[`3471cf75db895b3ce11aa695e022190d1941b3fa`](https://github.com/demmeljosef9/admissible-euler-lean/tree/3471cf75db895b3ce11aa695e022190d1941b3fa),
[Mac ARM64 run 49139788747](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49139788747),
job `151161795714`, at 17:23:10 UTC / 18:23:10 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 836-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-restart-and-localization`.

Artifact `16686169456` has verified SHA-256
`fdc1890774d5efe099a91ce025ce3f654a17c8de88702cd4505f84ea0cceffeb`.
The downloaded commit and all 836 unique transitive reports exactly match
an independent parser run against the unchanged audit list. Evidence includes
the raw job log, axiom reports, tested commit and per-file checksums.

The 47 continuation targets E78–E83/G27–G29 are CHECKED. This proves the
actual restart and trace-slack preparation of Lemma 3 and the specified
analytic/geometric helpers for Lemmas 3–4. It does not complete their
variable-scale smoothing or finite wave assembly. Lemmas 1 and 2 remain
complete; Lemmas 3–5 and Theorem 1 remain open.

Passes 49137236393, 49138039108 and 49139225524 localized elaboration errors.
The final one-line continuity repair preserved all mathematical statements.
No source bytes, dependency pins, heartbeat or transparency options changed.

The next 27 DRAFT targets (18 torus translations, nine actual space-time
coordinate/cuboid bridges) request a complete 863-target gate. The audit was
expanded only after saving and independently verifying the 836-target evidence.

---

# Complete recovery and Lemma 1 verification: 13 December

The full library/Solution build, separate Challenge build and all **789
transitive axiom checks** passed at
[`4be9ecb3b3822e7f391ea4286946027804856093`](https://github.com/demmeljosef9/admissible-euler-lean/tree/4be9ecb3b3822e7f391ea4286946027804856093),
[Mac ARM64 run 49134301770](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49134301770),
job `151144401457`, at 16:33:07 UTC / 17:33:07 Berlin on 13 December 2026.
Every report uses only `propext`, `Classical.choice` and `Quot.sound`.
The downloaded artifact SHA-256 was verified and every saved report was
independently parsed against the unchanged 789-name list before expansion.
Exact evidence: `docs/verification/2026-12-13-subsolution-existence`.

Artifact `16685041076` has verified SHA-256
`d5175bd2652abcfba349aae61bfef121fa5824cc569226d9b4337095410ffeca`.
The artifact reports exactly match the independent parser and tested commit.
Saved evidence includes the raw job log, reports and per-file checksums.

Runs 49133077086 and 49133785024 identified local elaboration errors; their
repairs preserved mathematical statements. The successful gate includes all
18 prior actual-limit candidates, two nonlinear limits, two equation lemmas,
three existence statements and seven wave-positivity targets. No heartbeat,
transparency, source assumption or dependency pin was changed.

Independent source review closes Lemma 1 with the same witnesses and stronger
Borel moment pairings, under the recorded smooth-lift/extension convention.
The exact dimension and construction differences are in E42–E77. Lemma 2 is
already complete. Lemmas 3–5 and Theorem 1 remain open. No human review or
independent Comparator success is claimed.

The next gate requests **822 reports**, adding 33 DRAFT targets:
TimeTranslationTests (11), SubsolutionRestart (5), FrozenStressMargin (2),
CutoffMass (2), SmoothingKernel (9) and SubsolutionSlack (4).
They construct source test translations, finite-time trace cancellation,
actual restart/splicing, positive trace slack with weighted approximation,
a normalized smoothing kernel, local frozen margins and half-mass cutoffs.
These 33 remain outside the verified count until the complete gate passes.
Correspondence E78–E81/G27–G28 records their exact statements and differences.

---

# First 775-target pass and unchanged-statement repairs: 13 December

[Run 49130729341](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49130729341)
at `fcc929930a42960a985ff7be1764211062576bda`, job `151132933885`, completed
on the Mac runner. WeightedTimeTest, GalerkinLinearLimit, WeightedKernelTest
and PolarizationKernelCombination compiled. VelocityQuadraticMeasure and
GalerkinMomentOrder reported three elaboration errors in total; the dependent
positive-defect module was skipped. The full library, Challenge and audit
therefore have not passed for this batch.

The repair exposes entrywise matrix subtraction and finite-measure addition
by explicit type changes and removes one spurious argument to `zero_le`.
Public statements, definitions, witnesses, constants and source endpoints
are unchanged. No options, pins or manuscript bytes change. The full checked
baseline remains 757 declarations. The raw failure log is retained in the
working record; no Lean/Lake process ran locally.

---

# Eighteen actual-limit candidates: 13 December

The complete 757-target evidence was saved, independently parsed and committed
before expanding the audit list. The next batch requests **775 reports**:
VelocityQuadraticMeasure (3), WeightedTimeTest (3), GalerkinMomentOrder (1),
GalerkinLinearLimit (2), WeightedKernelTest (2), PolarizationKernelCombination
(4 theorems + 2 finiteness instances) and GalerkinDefectPositivity (1).

These candidates connect the existing constructions without changing them.
They identify the genuine velocity quadratic measure, form bounded weighted
tests preserving time zero, pass the linear equation terms, compare actual
product measures, reconstruct positive kernel combinations and assemble the
actual signed positive defect on one common time-null set. Singular spatial
moments and the same common index map, velocity and moment family are retained.
Root source review and independent review cover the scalar and signed-measure
identities, compact clamp, Fubini/integrability distinction and countable
exceptional-set passage. All 18 additions remain uncompiled DRAFT work.

The focused list checks these seven modules before the unchanged full
library/Solution, separate Challenge and complete axiom gates. Correspondence
E68–E74 records every statement/proof difference and remaining construction
input. Lemma 1's nonlinear limiting equation remains open. The TeX/PDF and
pins are unchanged; no local Lean/Lake process ran.

---

# Complete 757-target verification: 13 December

[Run 49129507014](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49129507014)
at `0eb5fd2fd00c5c6578a19e67f47e140dc3ff0225`, job `151129032363`, **passed**.
The full library/Solution build, separate Challenge build and all 757 explicit
transitive axiom reports succeeded. The audit completed at 15:46:33 UTC /
16:46:33 Berlin. Every dependency report contains only `propext`,
`Classical.choice` and `Quot.sound`.

The complete log and reports were saved and independently parsed against the
unchanged 757-name audit list before expanding it. Evidence is retained in
`verification/2026-12-13-galerkin-tests/`: `job.log`, `axioms.txt`,
`axioms.json` and `record.json`. Artifact `16682672865` has SHA-256
`d5a030a5e6ffe8f49653d2cb2c34c6d5e8fe4efe7eabfeb4c34a0e0807534d34`.
The saved UTF-8 job log is 275472 bytes with SHA-256
`9c64acba51610e8a00f6e288325e33b3c442e1c3fb9a3808fbabcc5f7d7331b6`.

The 13 additions prove localized Fatou for the actual velocity kernel,
rational whole-measure positivity, exact finite positive/negative polarization
combinations and full smooth-test Galerkin residual convergence. They retain
the actual projected datum, original test class, common subsequence and
moments. All preceding elaboration errors are resolved without changing any
public statement or mathematical formula, adding options or replacing norms.

Lemma 1 still requires the actual positive-defect assembly and the nonlinear
limiting weak equation. The next seven modules are prepared but uncompiled;
Lemma 2 remains the only complete numbered source lemma. The manuscript and
pins are unchanged, and no Lean/Lake process ran locally.

---

# Second 757-target pass: 13 December

[Run 49128994504](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49128994504)
at `95249447b56130c814831049fb728eb96919b23d`, job `151127381448`, compiled
GalerkinMomentLowerBound and retained the successful RationalMeasurePositivity
build. The full gate still failed before the Challenge and axiom steps.

Only two modules report errors. PolarizationCombination needs the same typed
scalar conversion that now compiles in the lower-bound module, and a direct
reduction of the actual finite-measure constructor. GalerkinFullTestEquation
needs its three local NNReal tolerance coercions made explicit. Its previous
notation, operator-norm and simplifier-timeout errors are resolved.

The next repair keeps all public statements, definition bodies, witnesses,
coefficients, constants and endpoint conditions fixed. No options or pins are
changed. The complete checked count remains 744 until all 757 reports pass.
The raw compiler log is saved in the working record; no local Lean/Lake ran.

---

# First 757-target run and statement-preserving repairs: 13 December

[Run 49128071338](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49128071338)
at `b11b6ad4818797e09a0ce3600d1f59614e8f4831`, job `151124430089`, failed in
the focused build. RationalMeasurePositivity compiled successfully. The full
library/Solution, separate Challenge and 757-report audit have not passed.
The verified checkpoint remains the complete 744-target run below.

The next repair preserves every new public statement and defining formula:

- GalerkinMomentLowerBound specializes the same nonnegative scalar density
  identity before applying it to the concrete L² integrands.
- PolarizationCombination corrects the scope of a finite-sum binder and
  spells out nonnegative-real and finite-measure coercions in the existing
  polynomial/density identities.
- GalerkinFullTestEquation opens the NNReal notation scope, names the
  nonnegativity proof of its existing operator norm, and replaces a broad
  commutativity simplification by one explicit multiplication equality.

No dependency pin, norm, source assumption, constant, subsequence, initial
term or endpoint changes. No heartbeat or transparency override is added.
The 13 candidates retain their source/API review and await the complete gate.
The manuscript integrity and project source checks pass locally; no local
Lean/Lake process ran. The raw failure log is retained in the working record.

---

# Thirteen follow-on candidates prepared: 13 December

The exact successful 744-target evidence was saved and independently parsed
before expanding the audit list. The next build requests 757 reports, adding
GalerkinMomentLowerBound (2), RationalMeasurePositivity (2),
PolarizationCombination (7) and GalerkinFullTestEquation (2). All 13 additions
are DRAFT and have not yet compiled. Source/API review checked the common
witnesses, exact polarization coefficients, uniform residual constants,
time-zero term and countable exceptional-set argument.

Only new proof modules, their root imports and audit targets are added. The
focused CI list now checks these four modules before the unchanged full
library/Solution, separate Challenge and complete axiom gates. The original
TeX/PDF and dependency pins are unchanged. No local Lean/Lake process ran.
The current fully verified count is 744; no numbered source result is newly
closed by these drafts.

---

# Complete 744-target verification: 13 December

[Run 49125820106](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49125820106)
at `13ad5c3f01636fe96d2e2d7193c740ef91edf95d`, job `151117213377`, **passed**.
The full library and Solution built, Challenge built separately, and all
744 requested transitive axiom reports passed at 15:10:49 UTC / 16:10:49 Berlin.
The exact log and reports were saved before changing the audit list, and
`scripts/check_axioms.py` independently accepted all 744 saved reports.
Only `propext`, `Classical.choice` and `Quot.sound` occur.

Evidence is in `verification/2026-12-13-galerkin-waves/` beside this document:
`job.log`, `axioms.txt`, `axioms.json` and `record.json`. GitHub artifact
`16680998471` has SHA-256
`c72854d0319079c25e859b3f9ab8274d98d74ea39e4a89e45f71192eaa4539fc`.
The saved UTF-8 job log has 228690 bytes and SHA-256
`60ca6cd1121b1ee7d0ddc6d266cd719d8f59de9c97069e8895575f227d0bd34d`.

The 296 additions to the earlier 448 checkpoint are now checked supporting
constructions. This includes the actual common Galerkin limit, disintegration,
signed moments and exact trace bound; finite-mode weak equation; velocity-density
kernel and order bridge; and actual localized-wave identities and estimates.
Defect positivity, the full limiting test equation, smoothing, finite wave
assembly and the existence theorem remain open. No new numbered manuscript
result is declared complete. Manuscript bytes and dependency pins are unchanged;
all Lean/Lake execution occurred on the Mac through Actions.

The older failed and queued results below are historical diagnostics, not the
current verification status. Their repairs are now covered by this full audit.

---

# Seventh 744-target compiler result: 13 December

[Run 49125397273](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49125397273)
at `aff23246ae14180d709c0a6ef3350b3d108c73b6`, job `151115886352`,
completed normally with failure at 15:05 UTC / 16:05 Berlin. Both measure
scalar-action identities now compile. Only the final trace-mass product cast
remains: simplification inside the real order relation has not identified
the two displayed forms. The next proof separates the order estimate and
explicit scalar equality. Mathematical statements, constants and audit targets
are unchanged; the full 744-report gate remains pending. The raw log was
recovered and no local Lean/Lake process ran.

---

# Sixth 744-target compiler result: 13 December

[Run 49124966728](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49124966728)
at `7e8c57656d2f326174d4162cc14bc3438ec834c8`, job `151114540261`,
completed normally with failure at 15:01 UTC / 16:01 Berlin. Its three remaining
MatrixMomentLimit goals expose NNReal/ENNReal scalar actions and the NNReal
product cast in the real trace bound. Removing the earlier rewrites was not
sufficient: these equalities need explicit scalar-conversion identities.
The next proof supplies them without changing any statement, construction,
constant or audit target. Full verification remains pending; 448 is still the
fully audited count. The raw log was recovered and no local Lean/Lake ran.

---

# Fifth 744-target compiler result: 13 December

[Run 49124370140](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49124370140)
at `ded260e68431f1db2945d1ef3c700a7871bd97d6`, job `151112664621`,
completed normally with failure at 14:57 UTC / 15:57 Berlin. MomentDisintegration
built in 20 seconds, VelocityMomentKernel in 13 seconds and KernelOrder in
12 seconds. Twenty-one new modules have now compiled individually. The full
raw log was recovered.

MatrixMomentLimit is the only failing focused target. Two rewrites attempt
a scalar-coercion conversion after the goal already has the desired form;
the next revision removes those redundant rewrite entries. A trace-mass
conversion explicitly unfolds `Measure.real` and the local energy abbreviation.
All statements, signed measures, shared kernels and exact constants are
unchanged. No new axiom target, assumption, instance or setting is introduced.

The full library/Solution build, separate Challenge and complete 744-report
audit are not yet reached; the fully verified count remains 448. Source bytes
and dependency pins remain fixed, and no local Lean/Lake process ran.

---

# Fourth 744-target compiler result: 13 December

[Run 49123817866](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49123817866)
at `7316b94166372c82da5999d9493524ebe26010e6`, job `151110925072`,
completed normally with failure at 14:52 UTC / 15:52 Berlin. WeightedMomentMarginal
built in 16 seconds and GalerkinWeakEquation in 15 seconds. Eighteen new modules
have now compiled individually. The full raw job log was recovered.

MomentDisintegration reports two density-rewrite elaboration failures: a
measurability proof for a product-space function does not infer the implicit
curried density. The next repair makes those existing density functions explicit.
The identical call pattern is repaired in MatrixMomentLimit and KernelOrder.
VelocityMomentKernel's timeout is gone; its local helper instead introduced rigid
universe parameters. Restricting that local helper to `Type` matches all its
actual universe-zero spaces. The public declarations and mathematical operators
are unchanged, with no new axiom target or setting override.

MatrixMomentLimit and KernelOrder were skipped because their dependency failed;
they remain NOT CHECKED. Full library/Solution, separate Challenge and all 744
axiom reports remain pending. The fully verified count is 448. Manuscript bytes
and pins are unchanged, and no Lean/Lake process ran locally.

---

# Third 744-target compiler result: 13 December

[Run 49122263434](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49122263434)
at `0f1b23951a5443889728795bff6af17e95943ebb`, job `151106023521`,
completed normally with failure at 14:38 UTC / 15:38 Berlin. The full raw log
was recovered. WeightedMomentTightness built in 15 seconds, GalerkinCommonLimit
in 30 seconds and GalerkinTestFunctions in 21 seconds. This confirms the
explicit measure-constructor and ambient-derivative repairs. Sixteen new
modules have now built individually during recovery.

Three newly reached modules report errors. WeightedMomentMarginal needs the
explicit bounded-continuous-function type, pinned `lintegral_mono'` API,
pointwise density normalization and a numerical norm calculation. The first
VelocityMomentKernel failure is elaboration of the indicator-constant MemLp
proof; its next version proves that bound abstractly before specializing to
the same directional operator. GalerkinWeakEquation needs one reversed
inner-product rewrite and reflexivity for its terminal zero function. The
same scoped-notation correction is also applied to downstream KernelOrder.
These are proof-only repairs: all public headers, defining formulas, common
witnesses, constants and the 744-target audit list are preserved. No additional
assumption, private public-definition witness or setting override is used.

MomentDisintegration, MatrixMomentLimit and KernelOrder remain unchecked.
The full library/Solution gate, separate Challenge and complete axiom audit
have not passed; the fully verified count remains 448. No local Lean/Lake
process ran and manuscript bytes and dependency pins are unchanged.

---

# Explicit conversion diagnostics: 13 December

[Run 49121740953](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49121740953)
at `ff11300d58b74bcd6185cef20279356ed8ec068f`, job `151104396789`,
completed normally with failure at 14:31 UTC / 15:31 Berlin. The same two
modules fail, but the derivative elaboration timeout is gone.

WeightedMomentTightness now exposes the finite-measure constructor while its
ordinary `toMeasure` coercion remains. The next proof explicitly applies the
pinned `FiniteMeasure.toMeasure_mk` identity before the existing cylinder bound.
GalerkinTestFunctions reports the inherited normed additive/module projections
in its generic derivative against the direct Lp instances in a concrete
intermediate annotation. The next proof avoids that annotation: it carries
the established generic derivative directly into the generic half-line
uniqueness lemma and unfolds the actual ambient map only in ordinary equalities.
No alternate structure, new assumption, changed formula or setting override
is introduced. Public statements and the time-zero conclusion are unchanged.

All downstream skipped targets remain NOT CHECKED. The full build, separate
Challenge and 744-report audit are still pending; the checked count remains 448.

---

# First 744-target compiler result recovered: 13 December

[Run 49105069855](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49105069855)
at `d51d826fdeb4ab1319e1e0f7095e7cf20efa3bbf`, job `151051698633`,
was accepted by the Mac and completed normally with failure. Compilation ran
at 11:47–11:50 UTC / 12:47–12:50 Berlin. The full raw job log was recovered on
resumption at 14:25 UTC / 15:25 Berlin.

GalerkinVelocityLimit built in 19 seconds, WeakLpLimit in 16 seconds and
PeriodizedStressEstimates in 2.4 seconds. PeriodizedWave rebuilt successfully
with its actual stress-decomposition wrapper, followed by PeriodizedWaveEstimates.
The only reported failing modules are WeightedMomentTightness, with one bundled
finite-measure normalization mismatch, and GalerkinTestFunctions, with one
200000-heartbeat elaboration timeout in the last derivative identification.

The next repairs expose the exact existing measure bundle and compose the
same projection/inclusions on the ambient L² test path. Public theorem headers,
field definitions, common witnesses, source constants and endpoint zero remain
unchanged. No heartbeat/transparency override or new axiom target is added.
Descendants skipped by the dependency-aware driver remain NOT CHECKED. The
full library/Solution, separate Challenge and 744-report audit did not complete;
the last fully verified count is still 448. The manuscript baseline check passed.

The former queue delay is resolved as a lack of compiler feedback: this run
did execute. No cause of the earlier wait or historical Abandoned event is
inferred from the later successful runner assignment.

---

# Queued successor and prepared proof bridges: 13 December

The 729-target repair commit
`cc866f34caa2ee160e5bc26197e9c36cd05906dd` triggered
[run 49103517568](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49103517568),
job `151046797284`. It remained **queued**, with no job steps assigned,
from its first observation at 11:24 UTC through 11:37 UTC / 12:37 Berlin.
This provides no compiler feedback and does not establish whether the Mac
runner is stopped, sleeping, busy or disconnected. The author was asked for
the current runner-terminal status; no answer had been received when this
checkpoint was prepared.

During the wait, a coherent 15-theorem follow-on increment was prepared:
VelocityMomentKernel (6), KernelOrder (2), GalerkinWeakEquation (3), and the
actual periodized stress wrapper/estimates (4). All are **DRAFT**. Focused source
reviews checked the common witnesses, one-null-set order conclusion, finite-test
quantifiers, time-zero boundary and matrix-norm convention. They have not run
through Lean. The next complete audit therefore requests **744 reports**,
with **296 DRAFT additions** beyond the fully checked 448-target checkpoint.

A single additional cast annotation in MomentDisintegration repeats the
already identified NNReal-to-ENNReal repair, preserving the exact `2E` bound.
The focused build list includes the eight unresolved targets plus four new
small modules; the full library/Solution, separate Challenge and every
explicit axiom report remain mandatory. No pins, manuscript files, verification
gates or permitted axiom set change, and no Lean/Lake process has run locally.
The workflow's normal per-branch concurrency may supersede the older queued
revision when this checkpoint is pushed; that is distinct from an abandoned
runner job or a compiler result.

---

# Seventh completed repair cycle: 13 December

[Run 49101841679](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49101841679)
at `f2137249333e6007d9f57a67fc6811fa8c151c50`, job `151041518482`,
compiled GalerkinTrajectories in 20 seconds and completed normally with failure.
The new errors are in GalerkinVelocityLimit (composition normalization),
WeightedMomentTightness (omitted section hypotheses, function products and
coercion/API annotations), WeakLpLimit (Lp and continuous-inclusion interfaces),
and GalerkinTestFunctions (typed integration/differentiation and endpoint
identification). Descendants blocked by an actual failure remain NOT CHECKED.

The next candidate repairs these four modules and the exact repeated
common-limit hypothesis omission in WeightedMomentMarginal and MatrixMomentLimit.
E52/E57/E59 explicitly record the corrected DRAFT auxiliary interfaces.
The actual paths, finite measures, common subsequence, exact constants,
finite-mode index and time-zero conclusion are unchanged. Focused source/API
peer reviews found no concrete blocker. No new public declaration or audit
target is added. Only eight unresolved targets need separate diagnostic builds;
the full library/Solution, separate Challenge and all 729 axiom reports still
must pass. The fully verified checkpoint remains 448.

---

# Sixth completed repair cycle: 13 December

[Run 49101330632](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49101330632)
at `8261ef05511692c27dd9f56202465a1e4b269602`, job `151039903270`,
compiled GalerkinEvolution in 21 seconds. GalerkinTrajectories then reported
one root timeout at `galerkinTrajectory_continuous`; its two later errors
are missing-declaration consequences. The next candidate proves the same
continuity via a private generic pointwise-derivative helper, with the actual
space, chosen trajectory and vector field supplied explicitly. Focused peer
review found no statement or witness change. No new audit target or heartbeat
setting is introduced. Descendant limit modules remain unchecked until this
module builds. The complete proof/audit gates are pending: 448 fully verified,
729 requested.

---

# Fifth completed repair cycle: 13 December

[Run 49100828179](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49100828179)
at `3361c3cc4d22d3caf08635a61ef438ecb182e3d1`, job `151038312840`,
passed the Galerkin representative and bilinear conversion declarations.
GalerkinEvolution now has two reported proof errors: the concrete generic
smoothness specialization exceeds the default elaboration budget, and a bare
inner-negation rewrite leaves its scalar unresolved. The next source explicitly
fixes the Hilbert space and real scalar in those two uses, preserving statements,
norms and witnesses. No heartbeat override is introduced.

The raw diagnostic confirms that the inherited ContinuousAdd proof now works
and the explicitly typed bilinear conversion elaborates. Several unused broad
operator-instance searches still fail or time out, so the diagnostic is not
reported as passed. Its temporary workflow step and source are retired; normal
required module/library/Solution, separate Challenge and explicit axiom checks
continue. No new proof count is certified. The request remains 729, with the
fully audited 448-target checkpoint unchanged.

---

# Fourth completed repair cycle: 13 December

[Run 49100085054](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49100085054)
at `9083fd5ebf4ff836a1249593e473f231e283b068`, job `151035962156`,
compiled FourierTestApproximation in 5.4 seconds and PeriodizedWaveEnergy in
11 seconds. Only GalerkinEvolution failed at the current dependency layer;
its descendants remained unchecked. The full integration/audit gates were
not reached.

The optional instance diagnostic's displayed step conclusion was success,
but its raw log contains compiler errors and exit code 1. It is not a passed
check. The base Galerkin additive group, module, topology, normed group,
normed space, topological additive group and scalar actions were found.
ContinuousAdd was not synthesized; the subsequent operator instances and
bilinear conversion failed. The exact diagnostic excerpt and source/run
identity are retained in `verification/2026-12-13-galerkin-diagnostic`.

The next candidate supplies ContinuousAdd by projecting the already proved
topological additive-group instance. It explicitly fixes the real scalar
field and every source/target space in the finite-dimensional conversions.
It changes no norm, topology, operation, theorem assumption or witness. The
named continuity proof is explicitly audited, restoring **729** requests.
A focused diagnostic rerun tests this concrete issue; a successful optional
step label alone will not count as compiler evidence. The verified count is
still **448**, with **281** DRAFT reports awaiting the full gates.

---

# Third completed repair cycle: 13 December

[Run 49099213313](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49099213313)
at `50ddbac967030336247da68ddf265f78fefc8813`, job `151033222261`,
completed normally with compiler failures. PeriodizedWave compiled in 15 seconds
and PeriodizedWaveEstimates in 9.9 seconds. PeriodizedWaveEnergy then reached
one unapplied-function product normalization error, matching the focused
review finding. GalerkinEvolution still has canonical structure mismatches;
FourierTestApproximation is reduced to one negation-invariance instance.
Dependent Galerkin/moment modules remained unchecked. Full library/Solution,
separate Challenge and axiom gates have not passed; the certified count is 448.

The next candidate retains the same representatives and actual bilinear map,
but constructs the representative CLM directly and infers the bilinear
conversion before matching its expected concrete type. The failed operator
projection is removed, bringing the request to **728** reports. Negation
invariance is now proved explicitly by the continuous, surjective circle
homomorphism and coordinatewise product preservation. The diagnosed energy
support proof uses the actual product lambda and `Pi.mul_def`.

A temporary separate Mac-only diagnostic checks the inherited base and
operator structures without changing them. Its failure is informational;
normal target builds, full library/Solution, separate Challenge and the complete
axiom audit remain mandatory. No Lean runs locally. All 280 reports beyond the
fully verified 448 remain DRAFT pending those gates.

---

# Second completed repair cycle and next 729-report candidate: 13 December

[Run 49098131757](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49098131757)
at `0b7a360a11a9cdec0b268c36dde03dd791608172`, job `151029771884`,
completed normally with compiler failures. WeakQuadratic compiled in 11 seconds
and ChartVolume in 9 seconds. The earlier SpatialAdvection and HilbertPathLimit
repairs remain built. No full library/Solution, Challenge or axiom success is
inferred from these individual module results.

The remaining failures at this layer are GalerkinEvolution, PeriodizedWave and
FourierTestApproximation. The next candidate preserves all public theorem
statements and construction witnesses. It removes the redundant Galerkin
base-space seminormed projection, leaving the inherited Hilbert structure and
ordinary operator projection. Private generic bilinear/inner-derivative and
periodic-derivative contraction helpers avoid the failing concrete elaboration.
Fourier membership targets its established subalgebra carrier; the existing
normalized-Haar product identity supplies negation invariance. The latter
repair is propagated to the identical downstream GalerkinTestFunctions use.

There are no new public theorem statements and no heartbeat or transparency
overrides. The deleted redundant instance reduces the requested audit from
730 to **729 reports**, with **281** beyond the fully verified 448. Focused
independent source/API review found no concrete blocker. Compilation and the
complete transitive audit are still pending; the manuscript's main theorem
remains open.

---

# Completed repair cycle and next 730-report candidate: 13 December

[Run 49096475725](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/49096475725)
at `9187c6c39f7ef9a078f836acade54a4400bb5254`, job `151024541012`,
completed normally with compiler failures. The original two repairs passed:
SpatialAdvection compiled in 6.2 seconds and HilbertPathLimit in 14 seconds.
The dependency-aware sequential driver then reported independent diagnostics
in GalerkinEvolution, PeriodizedWave, WeakQuadratic, FourierTestApproximation
and ChartVolume; dependent targets were explicitly left unchecked. Artifact
upload succeeded. The full integration and audit gates remain uncompleted.

The next source candidate repairs the five files without changing theorem
statements or defining formulas. Exposed definitions now use exposed supporting
proof witnesses. Three local instances project the already used normed
structures, preserving the actual Hilbert, operator and elementwise matrix
norms. Explicit typed intermediate terms replace the elaboration bottlenecks;
there is no global heartbeat increase. Measure-preserving products receive
the existing SFinite instance, unapplied function operations are normalized,
and the finite Fourier convolution uses the exact pinned integration and
derivative APIs. The same observed visibility/support fixes are applied to
WeightedMomentTightness and PeriodizedWaveEnergy.

Nine supporting proofs and three standard structure projections are now
explicitly audited, bringing the request to **730 reports**. This changes
visibility and audit coverage; it closes no additional manuscript result.
All **282** reports beyond the last fully checked 448 remain DRAFT until a
complete build and audit succeeds. Independent source/API cross-reviews found
no concrete blocker in the proposed repairs; compilation remains decisive.

---

# Recovered compiler output and focused repair: 13 December

The 718-target checkpoint `c0a4f839fae855604c5a472b804f827c6bafbc4f` was
eventually taken by the Mac runner. [Run 48955294704](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48955294704),
job `150571773910`, started on 12 December at 09:25 UTC / 10:25 Berlin.
Its complete log was retrieved on 13 December and is retained in
[`verification/2026-12-13-recovery`](../verification/2026-12-13-recovery).

Six explicit target invocations completed successfully using cached/replayed
builds: ScalarCompactness, EnergyConservingODE, GalerkinSpaces,
MatrixMeasurePolarization, MatrixMeasureExtraction and SpaceTimePeriodization.
The earlier repaired 532-target log also became available and records fresh
successful builds of ScalarCompactness, MatrixMeasurePolarization,
SpaceTimePeriodization and MatrixMeasureExtraction. Neither attempt completed
the full integration, separate Challenge and axiom gates.

The recovered 718-target diagnostics are:

| Source | Error | Focused repair |
|---|---|---|
| SpatialAdvection, squared-norm derivative | Natural scalar multiplication `2 • r` remained unequal syntactically to real multiplication `2 * r`. | Use `nsmul_eq_mul` and `Nat.cast_ofNat`. |
| HilbertPathLimit, weak convergence from pairings | The target retained the flipped dual/weak-space evaluation while the Riesz identity already gave the scalar evaluation. | Expose the definitionally equal scalar Tendsto goal. |

Statements, assumptions, witnesses, source constants and all version pins are
unchanged. Independent review confirmed the narrow API fixes; the repaired
code still needs compilation. The log shows repeated actual rebuilds of the
failed dependencies, so the sequential driver now skips descendants of known
failed targets while continuing independent targets. Skips are labelled NOT
CHECKED and keep the build failing; no verification gate is relaxed.

The operation was cancelled at 10:01 UTC / 11:01 Berlin, and artifact upload
was rejected because the job was already completed. The log does not identify
the cause of cancellation. The raw recovered log supplies the evidence instead
of an artifact. **The last fully checked snapshot remains 448 declarations.**

---

# Preserved 718-target source checkpoint: 12 December

**The last complete compiler and axiom result remains 448 declarations** at
`28f9170dff729651c6ede440aa34d15ee5bb59ff`, run `48950277638`. The current
source checkpoint requests 718 explicit reports, so all 270 additions remain
DRAFT. No further numbered source result is declared complete.

The preceding recovery commit `d03c43b29523aca3addce18b438984badb8b2f72`
queued [run 48952994750](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48952994750),
job `150564382132`. It had no steps and remained queued at 08:54 UTC /
09:54 Berlin. Completed-job log requests for the interrupted repair job
`150558493183` still returned BlobNotFound at 08:51:55 UTC. These observations
supply no compiler result. Follow the workflow for this new source commit
for the next actual build, rather than treating the old queued run as verified.

The 119 additional candidates since the 599-target source batch are:

| Module | New audit targets |
|---|---:|
| WeakQuadratic | 9 |
| WeakLpLimit | 5 |
| FourierTestApproximation | 31 |
| WeightedMomentMarginal | 9 |
| MomentDisintegration | 8 theorems + 2 instances |
| MatrixMomentLimit | 8 |
| ChartVolume | 12 |
| PeriodizedWaveEstimates | 7 |
| PeriodizedWaveEnergy | 17 |
| GalerkinTestFunctions | 11 |

These are complete source candidates without proof placeholders. They have
received separate mathematical/API review, including common witnesses,
the exact trace ceiling, singular spatial measures, time zero and zero-energy
cases. Such reviews are not compilation or kernel evidence. The full audit
must still report every requested declaration with only the allowed axioms.

All Lean/Lake execution remains on the Mac. The workflow retains sequential
target builds with resource diagnostics, followed by the full library/Solution,
separate Challenge and explicit transitive axiom checks. It does not assert
that resource pressure caused the runner interruption. Mac terminal diagnostics
have been requested because the repository connection cannot restart the local
runner process. No additional uncompiled expansion is planned before feedback.

The original paper bytes and dependency pins are unchanged. Static manuscript,
source-format, import-separation and audit-inventory checks are part of the
checkpoint, but do not change its proof status. Exact proof differences and
remaining inputs are recorded in E54–E60/G22–G24; continuation details for
the defect inequality and integrated Galerkin equation are in PLAN.md.

The records below describe their own historical snapshots.

---

# Runner interruption and 599-target integration: 12 December

The latest fully verified snapshot remains the 448-target commit below. The
532-target candidate at `06b5fd152d0eb81cecd1eb5c5d873772d9e3a8ab` reached the
compiler in [run 48950661373](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48950661373).
EnergyConservingODE and GalerkinSpaces compiled; errors in four other modules
were repaired without changing their statements.

The repair at `799f26f4b97f3daf3c69e2c796c9c19467e40f46` started
[run 48951166572](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48951166572),
job `150558493183`. At 08:27 UTC / 09:27 Berlin GitHub marked the job
completed/failure while the build step still appeared in progress and the
remaining steps were pending. Completed-job log requests returned BlobNotFound.
The observed job snapshot is retained in
[`verification/2026-12-12-runner-retry/record.json`](../verification/2026-12-12-runner-retry/record.json).
The cause is unestablished; no build or axiom success is inferred.

The current integration requests **599** explicit reports. All **151** additions
after the checked 448-target snapshot remain DRAFT. The extra 67 candidates
construct the actual Galerkin common velocity/moment limit and localized torus
waves with their linear constraints. Source correspondence and common-witness
reviews are recorded separately from compilation.

For diagnosis and recovery, the next workflow compiles the new large modules
sequentially and records target timing/memory and machine/swap totals. The full
library/Solution build, separate Challenge and complete explicit axiom audit
remain required. Pins and mathematical statements are unchanged. This does not
assert that resource pressure caused the interruption.

---

# Checked scalar, density and representative batch: 12 December

Code commit [`28f9170dff729651c6ede440aa34d15ee5bb59ff`](https://github.com/demmeljosef9/admissible-euler-lean/tree/28f9170dff729651c6ede440aa34d15ee5bb59ff)
passed [Mac run 48950277638](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48950277638),
job `150555577574`. The library/Solution and separate Challenge built; at
08:05:46 UTC / 09:05:46 Berlin all **448** explicit transitive axiom reports
passed with only `propext`, `Classical.choice` and `Quot.sound`.

The 71 additions are TemporalPrimitive (10), TimeSeparatedTests (8),
FixedTestPairings (7), FourierSolenoidal (13), SmoothSolenoidal (7),
EulerRepresentative (3), PerturbationStep (3), TorusPeriodization (15),
GlobalODE (3), and FiniteMeasureCompactness (2).

These supply actual smooth divergence-free density, scalar primitives from the
weak equation with its initial term, and the same-weighted-class admissible
representative with exact initial value and every-time energy bound. The final
implication takes a converging source subsolution sequence as an explicit input;
constructing that sequence remains open. The exact one-step constants, genuine
spatial periodization, global bounded-Lipschitz trajectories and finite positive
measure extraction are also checked. No further numbered lemma is closed.

Original logs and extracted/parsed axiom reports are retained in
[`verification/2026-12-12-representative`](../verification/2026-12-12-representative).
Artifact `16606511607` has SHA-256
`1100f616a75a4c806c9a609c87d1a9cd3c94ad376e2937b03a61fadd029fef26`.
Compiler repairs expose actual pointwise operations, specialize quotient and
integral APIs, provide the existing probability metrizability import, and make
the Picard radius coercion explicit. The mathematical statements are unchanged.
The subsequent integration remains DRAFT as explained above.

---

# Checked wave, activation and averaging batch: 12 December

Code commit [`af8de7b351d0870d8068b8f3b03aeb8acda5e095`](https://github.com/demmeljosef9/admissible-euler-lean/tree/af8de7b351d0870d8068b8f3b03aeb8acda5e095)
passed [Mac run 48949168075](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48949168075),
job `150552016877`. The library/Solution and separate Challenge built; at
07:53:04 UTC / 08:53:04 Berlin all **377** explicit transitive axiom reports
passed with only `propext`, `Classical.choice` and `Quot.sound`.

The 54 additions are WaveProfile (18), WaveBounds (7), ActivationTime (3),
SubsolutionBlend (14), and OscillatoryAveraging (11 theorems plus its local Haar
instance). These prove the actual cutoff-wave expansions, uniform frequency
bounds, positive-gap activation choice, convex blending of actual subsolutions,
and weighted cosine/squared-cosine averaging. No further numbered lemma is
closed; Lemma 2 remains complete. Remaining support, gluing, strict positivity
and common-witness construction obligations are explicit in the correspondence.

Original logs and extracted/parsed axiom reports are retained in
[`verification/2026-12-12-waves`](../verification/2026-12-12-waves).
Artifact `16605849011` has SHA-256
`66ead19ffe70e14fcb059fde4e0c5f85885faf06d1e423afe932897480eebdd3`.
The compilation repairs normalize actual function applications, integral
real-part identities and finite-sum scopes; source constants and statements
are unchanged. The next 448-target batch remains DRAFT.

---

# Checked Fourier and representative batch: 12 December

Code commit [`35a054a25d4131f2ed3050285c3b24d20b600444`](https://github.com/demmeljosef9/admissible-euler-lean/tree/35a054a25d4131f2ed3050285c3b24d20b600444)
passed [Mac run 48947780271](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48947780271),
job `150547583030`. The library/Solution and separate Challenge built; at
07:37:15 UTC / 08:37:15 Berlin all **323** explicit transitive axiom reports
passed with only `propext`, `Classical.choice` and `Quot.sound`.

The 36 new checked declarations are FourierTorus (18), TorusIntegrationByParts
(10), DenseWeakContinuity (4), and WeakRepresentative (4). These supply actual
ambient Fourier approximation, periodic integration by parts and the general
dense-pairing/representative arguments. Smooth-H density and specialization to
Euler are separate drafted modules. No further numbered lemma is closed by
this batch; Lemma 2 remains complete from the preceding checkpoint.

Decoded logs, extracted/parsed axiom reports and checksums are retained in
[`verification/2026-12-12-fourier`](../verification/2026-12-12-fourier).
Artifact `16605512100` has SHA-256
`e344d0b5e3257087dfe773d67b939395c662e51af19867acfaff07eb25f909f0`.
The Fourier normalization proof transports a variable finite-measure instance
with the measure equality; public statements and normalization are unchanged.
The torus and representative repairs only expose pointwise function operations.

The next wave/activation/blending/averaging batch requests 377 reports and
remains DRAFT. This checkpoint certifies only the 323-target code commit above.

---

# Checked 287-target analysis checkpoint: 12 December

Code commit [`4d43128631555f00461ff4882d67fe75143d5fd3`](https://github.com/demmeljosef9/admissible-euler-lean/tree/4d43128631555f00461ff4882d67fe75143d5fd3)
passed [Mac run 48946400403](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48946400403),
job `150543141522`, on 12 December 2026. The complete library/Solution and
separate Challenge built successfully. At 07:21:46 UTC / 08:21:46 Berlin the
explicit transitive audit passed for **287 declarations**, containing only
`propext`, `Classical.choice` and `Quot.sound`.

This checkpoint includes the actual source theorem
`AdmissibleEuler.IsSubsolution.kineticEnergy_le`. Independent source comparison
confirmed the same subsolution path, generalized energy ceiling, singular
moments and all nonnegative times including zero. The integral-energy and
weak-H-inclusion bridges are supplied. **Lemma 2 is complete**, with its
all-dimension generalization and alternative neighborhood proof recorded in
the correspondence report. The main theorem and the analytical construction
lemmas remain open. Conditional sequence-limit theorems are not existence
proofs for those sequences.

Original decoded job output, extracted axiom output, parsed axiom reports and
an exact record are retained in
[`verification/2026-12-12-analysis`](../verification/2026-12-12-analysis).
Artifact `16604613501` has SHA-256
`77eade3ebb976bcfe32796836d732f115a031ff308ec604e893aa179fa6046d3`.
The source baseline check passed. The separate Challenge still contains eight
intentional statement holes; no Challenge hole is included in this proof audit.

The abandoned-job recovery is complete. Subsequent jobs terminated normally.
QuadraticForm's timeout was expected-type propagation through its composition;
`exact (hF.comp_aestronglyMeasurable hpair :)` made Lean infer the argument first.
It compiled without a heartbeat override. LocalizedStress and the remaining
weighted/limit modules passed after notation, API and beta-reduction repairs.
No mathematical statement was weakened. The temporary Mac idle-sleep assertion
was observed active in the actual workflow logs.

The next four-module batch requests 323 audit reports and remains unverified.
It adds Fourier approximation, periodic integration by parts, dense-test weak
continuity and representative reconstruction. This record certifies only the
287-target code commit above. Linux Comparator/independent-kernel preflight,
author review and a complete paper formalization remain separate requirements.

---

# Recovery from the abandoned Mac job: 12 December

Run [48902007225](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48902007225),
job `150395166787`, checked code commit
`ea4e978ecd0e68249c1360083a0cbfa8bfc40821`. It started at 00:31:25 UTC
(01:31:25 Berlin). The exact toolchain, manuscript check and dependency
preparation passed. LocalizedPotential, MeasureDensityPairing and
MeasurePositivity compiled successfully. The complete library build failed:

- QuadraticForm's measurability proof exhausted its 800000-heartbeat limit.
- LocalizedStress needed the existing scoped elementwise matrix norm and
  focused derivative/sum expression repairs.

The next source revision replaces the expensive measurability elaboration
with composition of a continuous scalar function of `(time, velocity)` and
the given measurable path. It removes the heartbeat override. Matrix
smoothness uses the existing nested-Pi norm; no operator-norm equality is
asserted. These repairs were subsequently checked in the successful 287-target snapshot above.

The GitHub run was already terminal at 00:41:26 UTC. Local logs continued to
00:54:41 UTC, ending with cancellation and an artifact rejection saying the
job was completed. The author's terminal reported Abandoned at 00:54:45 UTC.
In the exact
[runner v2.338.2 dispatcher](https://github.com/actions/runner/blob/v2.338.2/src/Runner.Listener/JobDispatcher.cs),
Abandoned is selected when job renewal ends before the worker. The listener
then cancels the worker and prints the final status after handling its exit.
This distinguishes the runner's job-ownership problem from the independent
Lean errors; it does not identify Mac sleep, connectivity or resource pressure
as the actual cause.

The next workflow creates a temporary macOS idle-sleep assertion tied to the
verified Runner.Worker parent PID. It releases when that worker exits and
changes no persistent power setting. This is a precaution during the requested
compilation, not a diagnosis of the abandoned job. Both output streams are
redirected so the background assertion does not hold a step's pipes open.
The behavior of `caffeinate -i -w` is specified in Apple's
[manual](https://github.com/apple-oss-distributions/PowerManagement/blob/d415e45501842834a280930c3eed9186544a67f0/caffeinate/caffeinate.8).

The recovered decoded job log and its byte-count/SHA-256 record are preserved
in [`verification/2026-12-12-recovery`](../verification/2026-12-12-recovery).
The separate Challenge and axiom-audit steps did not run in that abandoned job.
The later successful 287-target snapshot above supersedes this recovery status.

---

# Earlier compiler recovery: 11 December

Run [48894167228](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48894167228),
job 150368227355 at `a8f1c5e5a1a2f07d7f97509dd76c5bbde6e78776`, reached Lean
on the Mac at 23:02 UTC (00:02 Berlin, 12 December). TensorContraction,
TorusIntegration, TestSupport and LpOperator compiled. All four temporary
QuadraticForm instance probes succeeded, resolving the earlier norm/topology
failure. The remaining quadratic failure was a single 200000-heartbeat
elaboration timeout. LocalizedPotential, MeasureDensityPairing and
MeasurePositivity had localized proof-shape/API failures.

The current repair removes the instance diagnostics, splits the quadratic
measurability proof with explicit types and a theorem-local heartbeat limit,
normalizes the derivative proof shapes, and fixes the density-pairing
extensionality/negative-function simplification. Statements are unchanged.
The MeasurePositivity repair now uses explicit matrix actions, typed positivity
transport, expanded quadratic forms, normalized real inequalities and the
finite-measure argument required by the zero-mass API. These are elaboration
repairs only; no statements or hypotheses change. Run 48895067116 was still
queued without assigned steps when this follow-up was prepared. No complete
287-target audit or new checked-snapshot claim is made until the whole dependent
build succeeds.

---

# Earlier integration attempts

The candidate now requests 287 axiom reports. The latest complete audit remains
the 93-target snapshot below. Runs 48888643196, 48889285978 and 48889838596
reached Lean. MeasurePairing and SolenoidalTopology compiled in the first;
WeakPath compiled after explicit function-equality and complement-subtype
repairs. QuadraticForm still fails norm/topology instance elaboration, so no
integrated 123-target audit was produced. Its temporary narrow diagnostics
confirmed that the normed field structure exists; the current retry explicitly
selects the seminormed projections, preserving the actual operator/uniform norms.

The newly integrated dependent predicates and analytic bridges are DRAFT.
The later run 48892314598 has been queued without assigned steps; the expanded
limit and localized-stress batch has not yet received compiler feedback.
Source integrity remains unchanged, and no Lean/Lake process ran locally.

---

# Latest checked test and solenoidal batch

Commit [`f746560d89fe9e8b33effe05ac411ebe9d5c1401`](https://github.com/demmeljosef9/admissible-euler-lean/tree/f746560d89fe9e8b33effe05ac411ebe9d5c1401)
passed [Mac run 48887589071](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48887589071),
job `150345392414`, at 22:18 UTC / 23:18 Berlin on 11 December 2026.
The manuscript integrity, full proof build, separate Challenge and all **93**
axiom reports passed; only the standard three permitted axioms occur.

Five original evidence files are preserved unchanged under
[`verification/2026-12-11-tests`](../verification/2026-12-11-tests):
`commit.txt`, `build.txt`, `challenge.txt`, `axioms.txt`, `axioms.json`.
Artifact `16575311361` matched its downloaded SHA-256
`31e8fdcde8d0cfdbfb1e7a6478d809f342b8ccda9a6903bc15df2857046abaf2`.
The preceding run compiled SpatialIntegrals and Solenoidal and identified two
elaboration errors in the SmoothTests cutoff proof. Explicit filter use and
qualification of the derivative definition repaired them without changing the
statement. The successful run includes all 28 additions to the 65-target
checkpoint below.

The new 123-target candidate adds WeakPath, SolenoidalTopology, QuadraticForm
and MeasurePairing. Its 30 additions remain DRAFT until separately checked.
No numbered theorem or lemma is complete, and no Comparator run is claimed.

---

# Current checked continuation

Code commit [`aecf9b172c1ec5abd7a02b9c51bda975f17c4da2`](https://github.com/demmeljosef9/admissible-euler-lean/tree/aecf9b172c1ec5abd7a02b9c51bda975f17c4da2)
passed [Mac run 48886599137](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48886599137),
job `150341936585`, on 11 December 2026 at 22:13 UTC / 23:13 Berlin.
Source integrity, the library/Solution build, the separate Challenge build and
the 65-declaration axiom audit all passed. Challenge had eight expected holes.
All reported transitive axioms belong to `propext`, `Classical.choice`, `Quot.sound`.

The artifact's five files are preserved unchanged:
[commit.txt](../verification/2026-12-11-continuation/commit.txt),
[build.txt](../verification/2026-12-11-continuation/build.txt),
[challenge.txt](../verification/2026-12-11-continuation/challenge.txt),
[axioms.txt](../verification/2026-12-11-continuation/axioms.txt), and
[axioms.json](../verification/2026-12-11-continuation/axioms.json).
Downloaded artifact `16574157998` matched SHA-256
`d81e930896d126e1c44ab6d0a9d63898f6e23e6d4384db08d5ed2bd818514463`.

This completes verification of the 45 additions described as pending in the
historical recovery record below. The successful build reused the runner's
pinned Lake build products and rebuilt the changed MeasureEnergy and exports;
the audit checked every named declaration in the resulting proof environment.
This is not a fresh independent Linux/Comparator build.

When the Mac returned, run 48822224018 compiled the corrected AllTimeBound and
TorusRegularity modules but exposed matrix-predicate elaboration and norm-rewrite
errors in MeasureEnergy. Commit `af9436d8` corrected those and run 48886025643
identified an unavailable integral lemma name. The successful snapshot uses
`Measure.restrict_univ` for that final simplification. These compiler repairs
changed no mathematical premise or conclusion.

The new SmoothTests, SpatialIntegrals and Solenoidal candidate has 28 additional
audit targets (93 total). Its source exists but is not covered by this 65-target
verification. No numbered result is closed. Source correspondence and compiler
success remain separate checks.

---

# First checked matrix milestone

## Second continuation compiler pass

Run `49138039108` at `e70763fe91b03b540394c3bbb73e80dce318611e`,
job `151156248874`, compiled the translation, cutoff, smoothing-kernel and
general-periodization modules; the finite adapted partition remained
compiled. Restart was reached for the first time and produced twelve
elaboration diagnostics (some cascading). Slack was explicitly skipped
behind Restart. FrozenStressMargin had one continuity-composition inference
error; AffineTimeChange had one real additive-group instance mismatch in
the derivative specialization. The full gate therefore did not pass.

The next snapshot fixes only these concrete proof interfaces. In particular,
the affine derivative is proved directly by its identically zero linear
remainder in the generalized TVS definition, so no alternate real instances
or transparency options are introduced. All 47 additions remain outside
the verified 789 count. Source bytes, pins, public mathematical statements,
and the required full/Challenge/axiom gate are unchanged.

## First continuation compiler pass and repairs

The Mac resumed after the last queued-state check below. The superseded
822-target job began its build at 16:55:53 UTC, exposed the translation and
reserved-binder errors, then was cancelled by the existing workflow
concurrency rule when the consolidated snapshot was submitted. This supersedes
the earlier observation of no compiler output; that observation was accurate
at its recorded check time.

Commit `a4bd0ec0993b4a131681e8630a4482e1cb0290b8`, run `49137236393`,
job `151153830443`, completed the 836-target candidate's independent builds
with failure. AdaptiveCuboids compiled unchanged. The other root diagnostics
were: three translation normalization/IntegrableOn errors; two reserved
`λ` binders; the cutoff constructor's ℕ∞ order argument; missing canonical
Euclidean measurable/volume instances for the smoothing kernel; three affine
derivative/map-expression errors; and two integer-action simplifier failures.
The kernel errors downstream of the missing instances were cascading.
Restart and Slack were explicitly skipped behind the failed translation.

The next snapshot repairs these concrete diagnostics without changing any
source-level statement or formula. The original full build, separate
Challenge and transitive axiom audit remain required. The verified count is
still 789, and all 47 continuation additions remain DRAFT. No local Lean/Lake
execution was used.

## Continuation awaiting the Mac runner, 13 December 2026

At 16:55:13 UTC / 17:55:13 Berlin, run `49135410704`, job `151147918924`,
at `3d50129aeb30957f9249f542fa615b15f490ec34` was still queued. It was
created at 16:39:17 UTC and had produced no compiler diagnostics. The runner
was last observed successfully completing the verified 789-target gate below.
The user was asked to check that the Mac runner is active and the Mac awake.
The repository's rule requiring Actions-only Lean execution is unchanged.

While queued, the next source dependencies were drafted and independently
source/API reviewed: AffineTimeChange (9 targets), AdaptiveCuboids (3), and
PeriodizationIntegral (2). The requested next gate is now 836 targets, with
all 47 additions to the verified 789 baseline explicitly DRAFT. The same full
library/Solution, separate Challenge and axiom gates remain in place. Static
checks confirm unchanged manuscript hashes and source constraints, 836 distinct
audit targets, and no proof-hole or native-decide shortcut in the new modules.
These are source checks, not Lean compilation evidence.

The general periodization proof's review corrected two pinned-API names before
submission: `PiLp.continuous_toLp` and
`Measure.measure_preimage_of_map_eq_self`. Its mathematical statement is
unchanged. The exact reciprocal affine Jacobian, closed-tail a.e. equivalence,
finite partition boundary convention and unrestricted compact-support integral
normalization are documented in correspondence E82–E83/G29. The proof plan
records the remaining actual convolution and finite-wave assembly obligations.

## Exact checked snapshot

- Code commit: [`c69a214514caa1ef1a8b9d3e77249b2029e0c374`](https://github.com/demmeljosef9/admissible-euler-lean/tree/c69a214514caa1ef1a8b9d3e77249b2029e0c374).
- Workflow: [Lean proof checks, run 48804166950](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48804166950), job `150049967239`.
- Date: 11 December 2026. Axiom check completed at 14:41 UTC / 15:41 Berlin.
- Runner: macOS ARM64. No Lean or Lake execution was performed in the ChatGPT scratch environment.
- Lean: `4.35.0-rc2`, source commit `11acb17ec6b07a8f9e9173e6845197929540936b`.
- mathlib: `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

The later documentation-only commit records this result. The checked code
snapshot is the explicit commit above, not an unspecified moving branch tip.

## Gates and original evidence

| Check | Result | Preserved evidence |
|---|---|---|
| Supplied TeX/PDF bytes and hashes; source structure | Passed | Workflow log and `paper/BASELINE.json` at the checked commit |
| `lake build AdmissibleEuler Solution` | Passed | [build.txt](../verification/2026-12-11/build.txt) |
| `lake build Challenge` | Passed, with three deliberate statement-hole warnings | [challenge.txt](../verification/2026-12-11/challenge.txt) |
| `lake env lean scripts/Audit.lean` and Python audit | Passed for all 20 requested declarations | [axioms.txt](../verification/2026-12-11/axioms.txt), [axioms.json](../verification/2026-12-11/axioms.json) |
| Checked source commit | Confirmed | [commit.txt](../verification/2026-12-11/commit.txt) |
| Artifact upload | Passed | [Artifact 16534061932](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48804166950/artifacts/16534061932) |

These five small evidence files were downloaded from the original Actions
artifact and preserved unchanged. The downloaded ZIP matched the recorded
SHA-256 `5f6b2594e44eae32cafeae103ca93a92ba4f42e7bf02ea57fd945c0aa2790b98`.

The 20 declarations consist of 17 matrix helpers and three transparent exported
theorems. Every report lists only `propext`, `Classical.choice`, and `Quot.sound`.
No report includes `sorryAx`, `Lean.ofReduceBool`, or a custom axiom. The audit
requires a report for every named target and fails on missing or duplicate
reports. Challenge is a separate specification environment; Solution does not
import its three intentional statement holes.

## Meaning of the checked mathematics

The development proves the stress cancellation identity, trace identities,
and the quadratic lower bound for the rank-one update. It constructs a unit
eigenpair from a positive definite real matrix on a nonempty finite index type,
with positive eigenvalue at least trace divided by dimension, and supplies
positivity of the actual Reynolds stress for every allowed amplitude.

The proof chooses a maximal eigenvalue internally. Its public existential
statement exports the needed eigenpair and numerical bound; it does not export
a separate maximality certificate. The exact hypotheses and comparison with
the paper are in [TEX_LEAN_CORRESPONDENCE.md](TEX_LEAN_CORRESPONDENCE.md).

No complete numbered lemma or theorem of the manuscript is checked yet.
There is no localized PDE perturbation, rough-subsolution construction,
smoothing theorem, or Euler existence proof. The proposed analytic definitions
are still a proposal. The Linux Palomar Comparator and independent kernels have
not run; author review and final source equivalence remain open.

## Initial runner issue

[Run 48800269775](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48800269775)
failed before compilation when the Lean release redirector timed out; its
artifact endpoint also encountered a DNS error. The superseded second run was
cancelled. The workflow now supports a pinned, SHA-256-verified official GitHub
release fallback without changing `lean-toolchain` or shell profiles.

The successful run reused an already installed exact toolchain, validating
its local version, source commit and architecture. Therefore this run checks
the reuse branch of the bootstrap; it does not exercise a fresh ZIP download.
Mathlib preparation, both builds, the proof audit and artifact upload all
subsequently succeeded. Build and audit failures remain fatal; artifact upload
is best-effort so an upload outage cannot obscure the compiler outcome.


# Recovery and continuation checkpoint

Recorded on 11 December 2026 after the chat connection interruption.
The latest proof/workflow snapshot is
[`4ab8b84c0ef15372d3a27cc24d5d1fb25fb5148a`](https://github.com/demmeljosef9/admissible-euler-lean/tree/4ab8b84c0ef15372d3a27cc24d5d1fb25fb5148a),
with 65 requested audit targets: 56 helpers, eight Solution exports and the
probability-measure instance. There are eight deliberate Challenge holes.
The original 20-declaration checked result above remains valid. The 45 newer
declarations are DRAFT until a successful complete build and axiom audit.

| Snapshot/run | Observed result |
|---|---|
| `12d3697f`, run 48812472252, attempts 1 and 2 | Dependency Git downloads failed before any project Lean compilation. |
| `b1b0f6df`, [run 48816874041](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48816874041) | Source integrity and pinned Lean passed. TorusEnergy, PerpendicularDirection, TorusDerivative and MatrixPerturbation compiled. AllTimeBound failed at the final weak-pairing composition simplification; Solution/Challenge/audit did not complete. The run was later superseded while a redundant 2.2 GB Actions cache upload was still running. Its build error is not evidence against the mathematical statement. |
| `bed9c99b`, run 48819577004 | Added the signed-measure energy and quotient-regularity modules and their correspondence. Superseded during setup by the known proof correction. No new proof verification claimed. |
| `5cdbed8e`, [run 48819863181](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48819863181) | Corrected the composition elaboration and removed the redundant large Actions cache transfer. The job stopped reporting progress in dependency preparation and was later marked cancelled. No proof-build or audit result, or completed job log, is available at this checkpoint. |
| `4ab8b84c`, [run 48822224018](https://github.com/demmeljosef9/admissible-euler-lean/actions/runs/48822224018) | Latest candidate. Retains only `.lake/` on the dedicated runner while resetting tracked sources and cleaning other generated files. Git has a 60-second idle-transfer timeout, HTTP/1.1 and three preparation attempts. Queued for the self-hosted Mac ARM64 runner after the previous run was marked cancelled. |

The composition correction explicitly expands the unapplied composition under
`ContinuousOn` before simplifying the weak-space equivalence. No mathematical
hypothesis or conclusion changed. New mathematical content and its differences
from the TeX are recorded in the correspondence report, including actual signed
measures (singular parts allowed), proven density integrability, the trace-energy
identity, and quotient descent of derivative continuity and compact bounds.

Mathlib's own downloaded cache is already present on the Mac; the successful
dependency-preparation log reported no cache files needed downloading. Routine
CI now reuses the runner's local Lake files as well. This is not a claim of a
fresh independent build. The separate Linux Comparator and independent kernels
remain unrun. No local ChatGPT Lean/Lake process has been used.

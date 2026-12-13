# Proof plan

## Target and working rules

Prove Theorem 1 of the supplied Demmel–Wiedemann manuscript: every
solenoidal L² datum on the d-dimensional unit torus, for d>1, admits a
global weakly continuous Euler solution with the prescribed initial datum
and kinetic energy at most its initial energy at every nonnegative time.
Retain the zero Fourier mode and allow singular matrix-valued moments.

The immutable manuscript and exact mathematical differences are recorded in
[TEX_LEAN_CORRESPONDENCE.md](TEX_LEAN_CORRESPONDENCE.md).
[STATUS.md](../STATUS.md) is authoritative for tested commits and runs.
All Lean/Lake execution uses the Mac GitHub Actions runner. Keep source bytes
and dependency pins fixed. Code and its correspondence record are committed
together. Challenge's intentional holes are never proof completions.

## Verified mathematical checkpoint

The complete 863-target checkpoint at
`51267a23ee89d4358fb55e7b04f29c5925dac0de`, run `49141396359`, passed
the library/Solution build, separate Challenge and every transitive axiom
check. Downloaded evidence is independently hashed and parsed in
`verification/2026-12-13-translations-and-cells`.

**Lemmas 1 and 2 are complete and source-reviewed.** The same actual
Galerkin limit witnesses give arbitrary initial solenoidal L² data,
weak continuity, exact initial trace, original tests, symmetric possibly
singular moments, genuinely Borel moment pairings, positive defect and
the exact trace ceiling for every permitted generalized energy. No mean
restriction is introduced. Lemma 2 gives the velocity energy bound at every
nonnegative time. The all-natural-dimension generalization and expanded
construction are recorded under E42–E77 and conventions R1–R9.

The completed construction uses symmetric frequency boxes, actual finite
ODEs, energy-preserving Galerkin fields, one common extracted subsequence,
weighted directional measure tightness, disintegration, symmetric
polarization, full-test approximation, defect order and the full limiting
equation. All corresponding analytical hypotheses are discharged for the
same witnesses. The alternative one-sided/manifold test convention in R6
is not claimed equivalent; the established smooth-lift/extension convention
is the one used throughout.

The actual localized torus waves also have checked linear equations,
zero integrated stress trace, remainder bounds, one-cutoff energy gain and
eventual positive stress after the source leading quarter-margin. Their
constants are fixed before frequency. Finite assembly remains open.

## Immediate compilation checkpoint

The translation and actual space-time coordinate bridges are now checked.
They preserve the original solenoidal Hilbert space, arbitrary mean, Euclidean
norm, and exact volume normalization, with all geometric conclusions for the
same finite partition. Source correspondence E84/G30 records their scope.

The next gate requests **905 reports**, adding 42 DRAFT targets:
SmoothingKernelMoments (8), VariableScaleVelocity (9),
PeriodizedWaveCrossTerm (8), FiniteWaveAssembly (10),
FiniteWaveEquations (2) and FiniteWaveGain (5).
These define the actual solenoidal Bochner average and prove its source
formula, energy ceiling and activation trace; construct the kernel's exact
moments; derive the source-cylinder cross-term limit; and combine actual
finite waves with their equations, additive energy and simultaneous gain and
cross bound at one common frequency. The finite family is still supplied:
its spectral/cutoff selection and background-deficit lower bound remain open.
All 42 are outside the verified count until the complete gate passes.
Weak continuity of the average and finite-wave positivity/support are being
developed separately and are not imported or included in this count.

Read exact diagnostics before changing a pending proof. Keep the statements,
source constants and witnesses fixed during elaboration repairs. After the
full gate passes, verify and save its artifact and audit before adding more
targets. Partial module compilation does not increase the complete count.

## Lemma 3: actual variable-scale smoothing

The checked restart/blend construction implements the first source construction. A
positive deficit supplies one a>0, the positive gap E−E[v(a)] and the D/4
prefix bound. Lemma 1 supplies an actual continuation from v(a), whose initial
trace cancels in the proved finite-prefix equation. One continuation is
chosen before every blend coefficient θ∈(0,1). The resulting subsolution
retains the original prefix, has tail trace slack θ(E−E[v(a)]), and lies
within 2θ√(2E) in the actual weighted L² norm.

The remaining smoothing construction must use actual fields, with two linked
representations:

1. Define the velocity as a Bochner average of actual torus L² translations,
   with s=a+(1+hτ)(t−a) and spatial shift h(t−a)z. Prove that translations
   preserve the gradient-kernel solenoidal subspace by translating smooth
   scalar tests. Pinned mathlib's continuity of Lp composition by
   measure-preserving maps supplies the translation continuity.
2. For continuity and singular moments, periodize the scaled compact
   spatial bump and pair each actual signed moment coefficient against its
   continuous kernel. Use the existing moment-pairing measurability and
   variation bounds. Do not Bochner-integrate arbitrary signed measures in
   their variation norm or silently choose jointly measurable L² representatives.
3. Prove that the kernel-pairing velocity agrees with the Bochner average.
   The general periodization integral is needed because h(t−a) is unbounded
   on the infinite tail. A fixed-chart formula is insufficient.
4. Pull the original weak test back by the inverse affine time map and moving
   torus translation. Its exact Jacobian and chain rule give the symmetric
   corrected moment (1+hτ)V−h(z⊗v+v⊗z); the extra symmetric part cancels by
   the original divergence condition. Establish integrability before Fubini.
5. Prove continuity away from a using the source-time kernel representation,
   a common compact time support on each parameter neighborhood, the existing
   variation bound and dominated convergence of the scalar moment pairings.
   Source Lemma 3(b) requires C continuity, and Lemma 4 consumes only that;
   full C∞ parameter regularity is unnecessary. Derive the weak equation by
   transformed tests, not by differentiating the singular moment family.
   Weak continuity and translation continuity preserve the trace at a; then
   use the exact splice argument. For a pointwise Borel-family convention,
   expose the inherited Borel prefix and continuous-density tail explicitly.
6. Establish the averaged covariance inequality without evaluating an arbitrary
   L² class at a point. One route tests the matrix-measure inequality against
   nonnegative continuous torus weights, then uses the continuous density to
   obtain pointwise positivity. Spatial kernel reflection eliminates its first
   moment. Prove the trace slack, add the isotropic trace correction and choose
   h to make the stress strictly positive.
7. Prove weighted L² approximation by local L² convergence and uniformly
   bounded-energy tails, or faithfully expand the source differentiation
   argument. Positive time dilation is not a bounded operator on all of the
   exponentially weighted L² space, so that assertion cannot be used.

Finally choose θ and h in source order so the same fields satisfy all seven
conclusions, including distance at most √D, deficit error at most D/(256d),
and one compact tail interval carrying at least D/2. Existing
WeightedStability and ActivationTime support the final scalar estimates.
The full Lemma 3 remains OPEN until these actual witnesses are constructed.

## Lemma 4: finite assembly of actual waves

FrozenStressMargin chooses one neighborhood for every permitted scalar wave
amplitude and direction, together with the half-trace comparison. CutoffMass
constructs the actual smooth cutoff carrying at least half the cell weight.
AdaptiveCuboids uses the pinned Henstock gauge partition to choose finitely
many cells subordinate to relative neighborhoods of the closed coordinate box.
Tags are in their closed cells; cutoff supports lie in disjoint open interiors.
The interiors cover the closed box a.e.; boundaries receive zero perturbation.

The next assembly steps are:

1. Transport the native Fin(d+1) coordinate box to actual time × Euclidean
   spatial space, then to the torus. The pinned
   `volume_preserving_piFinSuccAbove` and the checked
   `ChartVolume.coordinateToSpaceTime_measurePreserving` give the measure
   bridge. Coordinate norms select neighborhoods only; keep Euclidean vector
   length and the elementwise matrix norm distinct.
2. At every tag choose the checked spectral direction and amplitude
   ρ=√(λ/2), choose the local frozen margin, then fix one half-mass cutoff in
   each open interior. All choices precede frequency. Compactly supported
   cutoffs and the canonical torus representative give nonoverlap of the
   actual translated supports.
3. Sum the actual waves and stresses over the same finite family. Smoothness,
   support, linear equations and zero integrated trace follow by finite sums.
   At each point at most one wave is active, so positivity and energy reduce
   to the checked one-cell statements. Original strict positivity handles
   the remaining points.
4. Prove the one-cutoff background cross pairing tends to zero: cosine
   averaging applies to the actual integrable scalar weight, and the remainder
   is bounded by the fixed cutoff mass and a constant divided by frequency.
   A continuous time-clamped extension handles a background given only on
   the source closed cylinder. Do not add a global continuity assumption
   without constructing this extension.
5. Choose one common sufficiently large frequency for the finite family.
   Retain the exact 1/(32d) gain and 1/8 cross-term ratio. The gain factors
   are the checked energy quarter, cutoff half, ρ²=λ/2, half-trace comparison
   and eigenvalue/trace bound. The positive total lower bound lets the cross
   limit yield the required ratio.

Native partition source: pinned
`Mathlib/Analysis/BoxIntegral/Partition/SubboxInduction.lean`.
Null boundaries: `Partition/Measure.lean`, specifically
`Box.coe_ae_eq_Icc` and `Box.Ioo_ae_eq_Icc`.
The full Lemma 4 remains OPEN until this same finite family satisfies all
source conclusions.

## Lemma 5 and the final Euler solution

Once Lemmas 3 and 4 provide their actual witnesses, construct the successor
subsolution and prove the exact rate 1−1/(128d), increment at most 3√D and
all fields of IsSubsolution with the same initial datum. Include the D=0
branch by keeping the original subsolution. Iterate the genuine successor,
then feed that sequence into the checked final-limit implication.

The existing final-limit proof already contains smooth solenoidal density,
time-separated tests, scalar temporal primitives, a weakly continuous
representative on a dense Hilbert domain, the exact initial trace and
all-time energy bound. It uses a countable dense subset to obtain a common
a.e. exceptional set. These conditional results do not construct the missing
sequence. The main theorem stays OPEN until Lemma 5 supplies it.

## Final fidelity and Palomar checks

Review the complete manuscript inventory and exact definitions independently
of compilation. Keep the same quantifiers, means, singular measures, source
tests, all-time energy and constants. Record every replacement proof and
representation convention in the same mathematical commit.

Keep the PR draft. Comparator, independent kernel/preflight checks, author
review, licensing and release metadata remain later work. Public release and
Palomar registration require their separately authorized final steps.

# Formalization status — review v27

**Full-paper formalization remains in progress.** The published starting point
is v26 `46f12263aea5b203070d46713b7dc37ad6553559` on
`formalize/unified-manuscript`. Its exact-head hosted run #36 succeeded.
That success is baseline evidence, not evidence for the new revision.
External review v17 concerns an older v24 worktree; its accepted results are
preserved, not rebuilt from a stale snapshot. The v26 status and all 1648
previous audit targets are archived in `paper/history/`.

## 1. Finite energy gives actual quadrature domains

For a positive bounded operator on the actual two-mode Fock Hilbert space
`l2(N x N)`, finite oscillator energy is the explicit summability condition

    sum_(m,n) (m+n+1) <m,n|rho|m,n> < infinity.

`FockEnergy.lean` keeps this domain separate from trace-class membership.
The same manuscript source TMSV has weighted energy `2n+1`. This is the
number-operator convention, not a newly proved general h_S energy transform.

`HilbertSchmidtRows.lean` constructs a bounded Hilbert-Schmidt map from actual
square-summable Hilbert rows, proves its literal coordinates and adjoint basis
images, and derives the exact Hilbert-Schmidt norm. The construction works for
arbitrary row/column index types; the oscillator application has two modes.

`FockLadderIndices.lean` preserves the vacuum boundary and both oscillator
indices. `FiniteEnergyQuadratures.lean` uses the CFC square-root columns and
weighted energy to construct actual `a sqrt(rho)` and `a† sqrt(rho)`, and hence
`R_i sqrt(rho)`, as Hilbert-Schmidt maps. Their coefficient graphs hold on the
ENTIRE range of sqrt(rho), not only on basis kets or finite photon cutoffs.
The quadratures themselves are not declared bounded, and no new unbounded
self-adjoint functional calculus or Weyl representation is assumed.

## 2. Intrinsic mixed covariance is constructed, not postulated

`QuadratureSymmetry.lean` proves the annihilation/creation graph pairing by
convergent l2 inner-product series, an injective index shift and the vacuum
boundary. It derives real quadrature means on the actual square-root domain.
`FiniteEnergyCovariance.lean` then constructs

    d_i = Re <sqrt(rho), R_i sqrt(rho)>_HS,
    F_i = (R_i-d_i) sqrt(rho),
    V_ij = Re <F_i,F_j>_HS.

The means are proved real, the centered means vanish, and the same maps satisfy
the UNCHANGED `HasFockCovariance` predicate. Symmetry and nonnegative diagonal
variances are proved. This applies to every finite-energy two-mode density,
with no purity or Gaussianity assumption. The pure predicate and its previous
inclusion and uniqueness theorems are unchanged.

## 3. Actual loss output energy and centered mixed covariance

`PureLossEnergy.lean` proves the nonincrease of the vacuum-offset number energy
for the actual infinite Kraus channel on positive trace-class two-mode inputs.
Binomial normalization is first used on nonnegative extended sums. A weighted
summability bound precedes regrouping into output diagonals. Trace-norm
convergence is never asserted to control an unbounded observable by itself.
Thus every finite-energy input has an output in the constructed moment domain.
`HilbertSchmidtGram.lean` proves absolute summability of matrix-entry products
and the actual row/column Gram identity. `CenteredNoisyCovariance.lean` uses
that identity to derive vanishing means from missing adjacent Fock coherences,
proves this coefficient condition for the source TMSV, and preserves it using
the actual pure-loss Kraus series.

For the SAME source n>0 and every 0<eta<1, one connected contract now contains
actual centered mixed covariance, failure of the unchanged pure-covariance
predicate, and the preserved trace-class NPT/log-trace-norm witness. It is not
a different unitary output, a supplied Gaussian matrix, or a cutoff-only state.
Covariance existence also holds at both endpoints.

**Not yet proved:** the explicit numerical covariance transformation
`X=sqrt(eta) I`, `Y=(1-eta) I/2`, all its source covariance entries, and the Weyl
characteristic identity. Intrinsic covariance existence is not that formula.

## 4. Positive existing PT receives actual moment domains

The coefficient PT relation preserves every diagonal entry, and hence the
two number moments and weighted finite-energy condition. If the existing PT
is positive, the new construction supplies its actual square-root quadrature
images. If it is also trace-class, the preserved trace relation supplies a
density and an intrinsic covariance. No continuous global PT map is introduced.
The PT covariance transformation `V -> Lambda V Lambda` and its quantum
uncertainty/Schur-complement connection are still separate obligations.

## 5. Original-paper obligations still open

General Gaussian Weyl/unitary realization and actual MS/QSI channels, Gaussian
measure-and-prepare with the singular rank-one response, and the general
finite-energy EB equivalence and `T_G=N_EB` remain open implementation work.
Quantitative Williamson/spectral negativity, general positive h_S coordinates,
integer-order Hankel continuation through 1/0, full finite-turn covariant
action/geometry/jets, and all original ODE/numerical/figure certifications also
remain. The original finite-turn parameters, preparations and quoted roots
are not replaced with easier examples. The accepted sharp actual MS matrix
remainder is preserved; the finite-frequency prose identity is tracked separately.

## 6. Verification, provenance and Actions budget

This release adds **93 named audit targets in 11 modules**, including eight
independent source-facing contracts. All **1648** earlier targets remain in
the **1741-target** audit. The project has **239 rooted modules**, **241 Lean
sources** in escape checks, **175 guard-test executions**, **179 canonical equation
labels**, and **206 registered claims**. These are scope counts, not a paper
completion percentage. Twenty-nine new scope mutation tests protect energy, actual
sqrt graphs, same noisy source, PT domains and non-promotion of pending claims.

The authoritative local evidence is `verification/review-v27-release/RESULT.json`
and adjacent logs. Publication requires passed=true, source_unchanged=true,
full incremental library compilation and the entire kernel axiom audit, with
only propext, Classical.choice and Quot.sound. The final Git blobs must match
all verified input bytes. Cache reuse is explicit; this is not a cold rebuild.

The unchanged workflow has one Ubuntu job, a 30-minute cap, exact-head checkout,
project-only caching and no ordinary push/synchronize trigger. One consolidated
push and at most one new hosted integration request are used. The actual new
head/run is recorded on PR #3; baseline run #36 is not reused. Billing is not
accessed, main is not merged, and no unrelated worktree is reset.

## 7. Resumed candidate: stronger moments and release recovery

`CovariancePositivity.lean` additionally proves full positive semidefiniteness
of the real covariance and actual complex centered Hilbert-Schmidt Gram,
nonnegative variance for every real linear combination, and uniqueness of BOTH
the mean and covariance at the same density. Equality of the means is proved,
not assumed. This applies to the unchanged intrinsic mixed covariance predicate.
The complex Gram is not yet identified with V+i Omega/2; the canonical CCR and
PT covariance law are still required before the uncertainty/EB bridge.

The existing candidate had compiled, but its saved release result was FAILED:
84 new print-axiom commands occurred after the audit end marker. All saved
source hashes matched before editing. Complete original failure evidence is
retained in `verification/review-v27-initial-failed-audit/`. The marker now comes
after ALL targets; a new source preflight and eleven regression tests detect
misplaced or inactive markers before the costly build. The kernel-output
validator still rejects missing targets, extra records and unapproved axioms.

The original Drive TeX was fetched again and its 102080 bytes match SHA256
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
The current 175 guard-test executions include repeated provenance checks across
release stages. They are not 175 independently proved mathematical statements.
The fresh final release RESULT, unchanged-input hashes and exact Git blobs are
the publication evidence; neither the old failed run nor v26's hosted success
is treated as proof of this revision.

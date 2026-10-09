# Review v41 — original positive-Hamiltonian finite-energy probes

## Source and preserved scope

This additive unit starts at `7ab919627ecc906faa348ef5ea5414408bbd5869` (v40),
not at the older v39 revision discussed by the reattached review v30. The freshly
retrieved Drive manuscript has SHA-256
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
The attached review archive has SHA-256
`d544037f14902ec624f18e2c5ece0cfce232ad781a15e4bdfd335c257777b477`.
Both match the v40 source records. The original manuscript is unchanged.

The v40 sharp real-line PVM, rank-one same-channel/all-reference integral,
literal Theorem 1 including det X = 0, and all-rank actual operator zero test
remain closed. Earlier QSI, Hankel, and numerical certificates are preserved.
All 2,822 protected parent files are byte-preserved. Only the library import
root, README, status page, and two additive audit-integration scripts change
among tracked parent files. Dependency pins and all workflows are unchanged.

## New mathematical construction

For every real symmetric positive-definite 2 by 2 input matrix h_S, set
omega = sqrt(det h_S), L = h_S^(1/2) / sqrt(omega), and S = L^(-1).
The actual positive matrix square root is used. The code derives det S = 1,
symplecticity, and S^T h_S S = omega I. No diagonal-Hamiltonian or given
canonicalization premise is introduced.

The previously constructed one-mode Bogoliubov implementer supplies an actual
unitary on the original number-basis Fock Hilbert space for this S. Its Weyl law
and both inverse channel compositions hold on the full complex trace class;
the inverse identities also hold for every reference type. All-reference
invertibility, rather than covariance-label equivalence, preserves EB.

The original quadratic energy is evaluated as the finite contraction of the
actual CFC-square-root quadrature Hilbert--Schmidt pairings, including QP cross
terms. The finite-energy mixed-state moment law derives output-domain
membership before energy transport is applied. It gives

    energy_h(preparation(rho)) = omega * energy_I(rho).

Spectral nonnegativity of the original number expectation proves the lower
bound omega/2. The actually prepared normalized vacuum attains that value.
These statements use the existing finite total two-mode Fock-energy domain.
They do not assert a newly constructed maximal self-adjoint Hamiltonian domain.

For the original TMSV source with every finite n > 0, the same actual preparation
has finite energy, transported intrinsic covariance, and excitation

    energy_h(prepared_TMSV(n)) - omega/2 = n * omega.

For every real E > 0, n = E/omega is positive and the constructed state attains E
exactly. The energy condition is proved for the actual prepared input, not added
as a hypothesis. The separate prepared vacuum handles attainment at zero
excitation; the entangled-probe equivalence retains n > 0 and E > 0.

## Same actual output, every rank

For any actual physical one-mode Gaussian channel C, preparation produces the
actual channel C composed with the constructed unitary preparation. Its Gaussian
response is X S and its original noise is Y. Complete positivity is retained as
the genuine complex PSD condition. The code proves literal equality between the
prepared-channel source output and C acting on the prepared input density.

Using the preserved v40 all-rank theorem and actual unitary inverse, the same
output satisfies

    log || actual_output_PT ||_1 = 0  iff  C is entanglement breaking.

The positive-PT equivalence and strictly positive logarithmic PT norm outside EB
are also proved. No det X > 0, det Y > 0, singular-output moment, or output-domain
hypothesis is added. Every strictly positive finite input-energy budget contains
a constructed NPT witness whenever the original C is not EB.

Equality of nonnegative-time event sets is proved before taking extended
infima. Thus the exact-zero clock equals the original EB clock, including empty
event sets and revivals. The exact clock is independent of positive h_S and
finite positive probe size. A numerical-tolerance hitting time, a uniform
positive detection margin, and a quantitative Williamson/logarithmic-negativity
formula are separate claims and are not inferred from this exact-zero result.

The exact regression h_S = [[2,1],[1,2]] has a nonzero cross term and frequency
sqrt(3). A constructed unit-excitation-budget probe retains actual output NPT
through the identity channel. This regression is not a diagonal approximation.

## Source-facing specifications and verification

Eight new Lean modules contain 18 independently stated source-facing
propositions and their proofs. The additive audit generation has 102 new named
declarations, including definitions and specifications; all 3,518 parent targets
remain, for 3,620 fixed audit targets. These counts are not paper-completion
percentages. Every new module is reachable from `Mukanov.lean`.

The v41 verifier freshly compiles all eight new modules, performs a full
`lake build`, runs every one of the 41 previous suites plus the three new suites,
loads all 13 fixed audit generations, and checks all dependencies against the
standard allowlist. Guard mutations cover missing/duplicated/truncated audits,
proof escapes, source changes, zero-energy promotion, diagonal restriction,
reference restriction, assumed output moments, and replacement of the original
channel output. Existing guard suites are unchanged.

Successful release evidence consists of a completed immutable exact-source local
receipt and hosted CI at the identical published head. Per-module development
logs alone are not release evidence. The axiom dependency audit is not an
independent alternative kernel replay. Publication uses one non-force push and
one requested matching-head Lean CI, with no pin/cache-policy changes.

## Remaining paper scope

`full_paper_complete` remains false. This unit closes the original general
positive-h_S input preparation, original energy budget, and its all-rank exact
operator-zero/clock connection. It does not close the original singular-output
full covariance/energy identification; the quantitative Williamson trace-norm
formula; the general MS two-mode Fock implementer and same two-time dynamics;
the original BD/finite-surface densities and retained entropy marginal; remaining
maximal quadrature-generator domains; integer Hankel continuation; the complete
finite-turn action/geometry/jets; or the remaining whole-interval original ODE,
root, purity-value, and figure certificates.

# v45 response to review v33

The parent is `b49296c9161088518c9af00c8c6d3face1cb29be`. All earlier mathematical
sources, fixed statements, dependency pins, original workflows and verification
receipts are preserved. The uploaded review archive has SHA-256
`8a6c53ee7ac9cd281f787fbf21f9b172c5aeaf145d373e1598d8461c8326c019`.
The original manuscript SHA-256 is
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.

## Preserved finite-turn construction

The v44 finite-surface Hamiltonian IVP, the exact x/N time transformation,
reference vacuum at x_i=250, retained entropy marginal at x_Lambda=20,
actual replacement channel, full-input Weyl law, actual moments, logarithmic
negativity and one-mode reference purity remain in their original files.
The finite turn has zero ultraviolet resonance. The nonzero-resonance UV
hypotheses of Theorem 2 retain their original scope.

## N1. Time-integrated residual estimates

`norm_le_integrated_envelope` proves a norm comparison using an accumulated
scalar envelope. The norm itself need not be differentiable. Its proof uses
right-slope comparison with a strict positive perturbation, followed by the
zero-perturbation limit. Zero errors and repeated matrix singular values remain
in scope.

`norm_le_integral_envelope` identifies the accumulated envelope with the exact
interval integral of a continuous q. `original_relative_residual_integral_bound`
uses the existing exact residual identity for E=A^{-1}F and R=A'-KA. It proves

    ||A(x)^{-1} F(x)-I|| <= (1+delta) exp(integral_a^x q)-1
    ||F(x)-A(x)|| <= ||A(x)|| [(1+delta) exp(integral_a^x q)-1].

Invertibility of A and the inequality ||A^{-1}R|| <= q are explicit certificate
premises about the original K. The original F is kept throughout. A norm bound
for the original covariance and its input uncertainty follows in
`original_integral_residual_covariance_bound`.

`residual_budget_compose` and `residual_budget_list_compose` prove exact scalar
budget accumulation over successive cells. The cells still need their actual
residual, invertibility and joining proofs. `integrated_budget_le_constant`
compares the integrated bound with a valid constant residual upper envelope for
the same approximation. It makes no universal comparison with a separate raw
exp(integral ||K||) estimate.

## Original finite-turn application

`finite_turn_integral_residual_enclosure` specializes the estimate to the actual
constructed `finiteTurnNFundamental`, its proved original generator and its
identity initial value at x_i=250. The certificate does not receive an unknown
physical fundamental matrix.

`finite_turn_integral_covariance_enclosure` transfers the same bound to the
uninterrupted original reference covariance. With

    epsilon(t)=||A(t)|| [(1+delta) exp(integral_Ni^t q)-1],

its covariance error is at most epsilon(t) [||A(t)||+epsilon(t)/2]. The original
vacuum covariance is retained. `original_finite_turn_initial_before_final`
proves the benchmark preparation lies before N_f=6, and
`original_finite_turn_endpoint_integral_enclosure` includes that exact endpoint.
No new beginning-time inequality is supplied by the caller for this benchmark.

The new envelope theorem assumes continuity of the certificate envelope.
The original locally-L1 physical existence theorem is unchanged. A general
merely-L1 residual envelope is a possible extension, not a newly imposed
requirement for Theorem 2 or its covariance convergence assertion.

## CI resource repair with preserved workflows

The predecessor's Lean verification #53, run 37683868304, failed with
`resource exhausted (error code: 28, no space left on device)` while building
`Mukanov.Bosonic.FiniteTurnCertificates`. The hosted log also recorded only
93 MB free. The old full local verification passed. The failure remains part
of the evidence history.

`.github/workflows/lean.yml` is byte-preserved. The additive workflow
`lean-disk-safe.yml` reproduces all original proof, source, build and audit
steps. It activates only on the explicit `lean-disk-safe` pull-request label.
A normal push does not activate this additional workflow. Its token permission
is read-only contents, and it runs only on a head from this same repository.

Before dependency setup it removes a fixed list of unused preinstalled Android,
.NET, GHC, CodeQL and Swift tooling from the disposable GitHub-hosted Linux
runner. The script refuses developer machines and self-hosted runners. It
preserves the repository, Lean, mathlib and proof artifacts, records free disk
before and after preparation, and requires a 28 GiB floor before the full build.
The activation label is removed after recording the result.

`ci_workflow_equivalence.py` requires exact agreement with the mechanically
extended original workflow. Its tests reject missing audit commands, altered
original workflow bytes, developer-host cleanup and protected cleanup paths.
The repair changes no existing workflow, no dependency pin and no proof premise.

## Validation scope

There are four newly rooted Lean modules, ten separately stated complete
source propositions and 36 new named audit declarations. The 4,526 earlier
audit targets remain, giving 4,562 total targets in 17 mandatory generations.
All 53 earlier guard suites remain, with four additive suites for a total of 57.
These counts describe verification scope and do not measure paper completion.

The final source must pass the preserved complete guards, a full project build
with all four new modules freshly compiled, the combined named axiom audit,
source fingerprints and dependency-source checks. The immutable local result
is recorded under `verification/review-v45-final-local-r1/`. Matching-head
hosted completion and downloaded-artifact validation are recorded in PR #3.
Ordinary Lean compilation and named axiom-dependency checking are distinguished
from replay by a separate kernel implementation.

## Remaining original obligations

Full paper completion remains false. Remaining original work includes the
regular local metaplectic section and Schwartz/common-operator domain,
the symmetric quadratic generator and its global strong or locally-AC lift,
integer Hankel continuation at orders zero and one, and the complete covariant
geometry, action, bump function and jets.

For the figures, the actual numerical residual and inverse bounds, original
root brackets with uniqueness and exclusion, full-interval purity sign, and
rounded late-time values still need certified enclosures. The added theorem
provides a sharper analytic certificate rule for that same task. It does not
convert sampled signs, floating-point agreement, or a proposed enclosure into
a verified numerical assertion.

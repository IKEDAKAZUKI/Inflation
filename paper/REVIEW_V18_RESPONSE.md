# Response to the fixed-time QSI formalization review

## Source and release boundary

The starting branch commit is `bebe725cd5685f6ef3aea11ce912779338593637`,
not the older `bec1a983a61fea200d3eab0de1410cea7337c116` inspected by the
attached review. Both registered manuscript versions and the established
MS/BD and QSI response/noise/threshold results are preserved unchanged.

This update implements the missing probability bridge for the **slow** protocol.
It does not represent full-paper completion, a proof of the benchmark interval
values, or the operator identification of the Gaussian threshold with EB.
The machine-readable current scopes are `REVIEW_V18_ACCEPTANCE.json`.

## Actual joint laws, not covariance proxies

The exact and slow one-time outputs are coordinates of one Gaussian probability
measure. Their common covariance is an initial-input covariance transported by
the actual response plus a shared-noise Gram integral. Matrix positivity is
proved before applying the Gaussian covariance realization theorem.

The two-time construction contains four coordinates: exact and slow outputs at
u and v. Its covariance includes both the shared history before u and the later
noise contribution. The actual exact noise off-diagonal entry is

    mu * (Y(u) * transpose(X(v-u)))[0,0].

The slow noise off-diagonal is its variance at u multiplied by
exp(lambda_s*(v-u)). These are the manuscript cross covariances, not independent
observation replacements. Coordinate marginalization is proved as equality of
probability measures, and u=v and singular PSD covariances are retained.

Main targets:
`qsiTwoTimeCovariance_posSemidef`, `qsiTwoTimeJointLaw_protocol_marginal`,
`qsiTwoTimeFieldLaw_source_exact`, `qsiTwoTimeFieldLaw_source_slow`.

## Genuine transport and the source supremum

The squared transport distance remains the infimum of quadratic cost over all
probability couplings. No Bures expression defines it. Product couplings and
finite Gaussian second moments prove finiteness before conversion from ENNReal.
The explicitly constructed synchronous coupling gives the source one-time and
bivariate upper estimates.

The input optimization covers every pair in the manuscript Gaussian energy set.
The observation optimization covers all real N <= u <= v <= M. No finite input
list, sampled temporal grid or assumed optimizer substitutes for either set.
`qsi_true_discrepancy_le_source_sup` proves the genuine discrepancy is at most
the original continuous upper supremum. `qsiSlowUpper_sup_eq_endpoint` proves
that upper supremum equals the endpoint expression exactly.

Microscopic quantum positivity implies real diffusion PSD. Finite-time CP,
actual stationary relaxation and stationary uncertainty imply strictly positive
V_infinity = mu * Sigma_infinity[0,0]. The source-facing accuracy theorem uses
this normalization; it is not replaced by a freely chosen positive number.
The normalized complex-shell Wronskian bridge also supplies microscopic CP to
the same probability theorem.

## Original certified clock and actual coherent failure

The source onset is still the ENNReal infimum of suffixes on which the upper
function is below tolerance. An empty admissible set has onset infinity. This
is not changed to the optimal true-error onset.

`qsi_stationary_accuracy_from_endpoints` bounds both genuine discrepancy and the
original certified clock. `qsi_source_accuracy_lower_from_coherent` uses the
actual source-admissible coherent probe and the true Wasserstein mean lower
bound. A strict failure at t excludes every earlier certified suffix because
those suffixes all contain t. Failure of an upper estimate is never used as a
surrogate for failure of the true distance.

## What the fixed-time composition does, and does not, prove

`QSIReviewFixedTimeBounds` records microscopic CP, decreasing slow coefficients,
and the four proposed rational enclosure obligations. Under those premises,
`qsi_review_fixed_time_orderings` proves

    N_acc(n=1) <= 1/10 < T_G < 3/10 <= N_acc(n=10)

with mu=1/5, M=15 and tolerance=1/1000, where both accuracy clocks have the source
stationary normalization. No unknown threshold root is evaluated numerically.
The terminal upper estimate follows from coefficient monotonicity rather than
an extra numerical evaluation at M=15.

**No instance of QSIReviewFixedTimeBounds for the actual Hankel benchmark is
constructed.** The four inequalities are explicit input obligations, not new
axioms, trusted decimal computations or inhabited typeclass instances. Both
numerical certificate acceptance items remain NOT_INTERVAL_CERTIFIED.
In particular, T_G is not identified with all-reference normal-channel EB.

## Verification and remaining work

All new modules are in the library-root import closure. Every new public lemma
and theorem is added to the fixed axiom target manifest, together with independent
source-facing specifications in `Paper/ReviewV18Spec.lean`. The release verifier
checks source fingerprints before and after build and audits every listed target
against propext, Classical.choice and Quot.sound only. Its machine-readable
local preflight record and command logs are under `verification/review-v18-release/`.
That record distinguishes the combined local new-target kernel check from the
full-library build and full-manifest audit performed by the exact-head hosted CI.

The following remain distinct obligations: actual Hankel function construction,
signed Wronskian normalization and validated parameter enclosures; the four
numerical certificates; full Bures equality and quoted distance values; nonempty
physical parameter neighborhoods; normal bosonic channels, POVMs, all-reference
EB and TMSV trace-norm semantics; the original locally-L1/absolutely-continuous
UV generality and uniform/sharp tail claims; retained-environment noise periodicity;
and the remaining finite-turn action, smooth-jet and validated numerical claims.
The general leading/matched protocol and process path-space constructions are
not asserted by the slow-protocol finite-dimensional probability bridge.

The hosted workflow is not weakened or modified. Changes are batched into one
push after local verification, avoiding iterative paid CI debugging.

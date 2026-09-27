# Review v30 — actual Weyl operators and the original pure-loss channel

Mathematical base: `5cbef6ae61209396f69f9f2268769b09916494ec` (v29).
External feedback: review v20, attached September 27, 2026.
**Full-paper formalization is not complete.** This response closes a specific
operator-level connection requested in review v20; it does not substitute
pure loss for the general Mukhanov–Sasaki or QSI channel.

## 1. Concrete exponential vectors, not an assumed coherent-state interface

`ExponentialVectors.lean` constructs the vector in the SAME existing Fock
space with coefficients `z^m / sqrt(m!)`. It proves square summability,
Hilbert-norm convergence of the number-basis series, the exponential inner
product and the squared norm. `ExponentialTotality.lean` proves totality
using scalar power-series uniqueness. Neither existence nor totality is
received as a structure field.

`Displacement.lean` proves Gram preservation for the literal transformed
vectors, extends their finite linear combinations to a bounded operator,
and proves its action on every exponential vector. `DisplacementLaws.lean`
constructs its inverse and linear isometric equivalence and proves the
projective composition law. `DisplacementContinuity.lean` proves continuity
on EACH Fock vector by equicontinuity and density, with no finite-support
or finite-energy restriction. Operator-norm continuity is not asserted.

`Weyl.lean` uses Euclidean two-dimensional real coordinates, not the
function-space supremum norm. With alpha=(-xi_p+i xi_q)/sqrt(2), it proves

    W(xi) W(zeta) = exp(-i (xi_q*zeta_p-xi_p*zeta_q)/2) W(xi+zeta),
    <0|W(xi)|0> = exp(-||xi||^2/4).

The relation between these strongly continuous Weyl operators and the
previous unbounded quadrature graphs as generators is a SEPARATE pending
obligation. Weak CCR was not silently exponentiated.

## 2. SAME old Kraus operators and off-diagonal dyads

`PureLossExponentialCoefficients.lean` proves the factorial/binomial identity
from the existing Kraus weights. `PureLossExponential.lean` then proves,
including arbitrary reference factors, the actual old Kraus action

    K_l e(z) = ((sqrt(1-eta)*z)^l/sqrt(l!)) e(sqrt(eta)*z).

The transmissivity domain is the CLOSED interval 0<=eta<=1 throughout;
there is no division by sqrt(eta). The trace-norm absolute sum of the
original Kraus dyads is proved for arbitrary infinite-support vectors
before applying the exponential scalar series. Both z and w are arbitrary,
not merely equal coherent amplitudes. The resulting equality is

    pureLossLocal_eta(|e(z)><e(w)|)
      = exp((1-eta)*z*conj(w)) |e(sqrt(eta)*z)><e(sqrt(eta)*w)|.

The left side is the unchanged original trace-class map. Its construction,
unit-reference bridge, arbitrary-reference channel, and old moment results
are not replaced or redefined by this new formula.

## 3. All trace-class inputs, without state hypotheses

`ExponentialTraceDensity.lean` proves trace-norm density of the span of
ALL off-diagonal exponential dyads using rank-one continuity and the old
nuclear/finite-matrix-unit density. `PureLossWeyl.lean` extends the derived
equality using continuous trace pairing and obtains the literal trace order

    Tr[pureLossLocal_eta(T) W(xi)]
      = exp(-(1-eta)||xi||^2/4) Tr[T W(sqrt(eta)*xi)],  T in S1.

There is no positivity, trace-one, Gaussianity, centering, or finite-energy
premise on T. This is not merely a moment transformation law or an equation
used to define a different channel. Characteristic-function uniqueness for
arbitrary states and construction of general MS/QSI Gaussian maps remain
pending; neither is assumed to obtain this pure-loss equality.

## 4. Physical time domains

`PhysicalTimeDivisibility.lean` defines actual CP divisibility on an arbitrary
set I of real times. It proves restriction and agreement with the previous
whole-real definition, EB persistence/revival obstruction, and AntitoneOn
for the SAME source TMSV logarithmic PT norm. Strict increase at a<=b INSIDE
I disproves divisibility on I without an earlier EB assumption.

The preparation-domain corollary uses I=[N_Lambda,infinity). The nonnegative
semigroup corollary uses I=[0,infinity) and requires equality of the ACTUAL
channels C(a+h)=C(h).comp(C(a)), not just a matrix X,Y identity. It is not a
claim that the general actual QSI semigroup has been constructed. The
numerical finite-turn revival is not newly certified by this abstract result.

## 5. Independent contracts, preservation, and audit

`ReviewV30Spec.lean` contains eleven independent propositions whose actual
outputs, vector constructions and unitaries are conclusions. Their literal
bodies are frozen by scope guards. All twelve new modules are imported from
the library root through this specification. Every named new declaration
is in the fixed additional manifest: 106 targets, including definitions,
lemmas and contracts. These are NOT 106 independently proved paper theorems.

The old 1,971-target manifest and old AxiomAudit.lean remain byte-identical.
An additive fixed 106-target audit is mandatory in the SAME combined Lean
load: 2,077 total targets. Both complete output blocks are required; an
old-only success cannot pass. The original source/output validator function
bodies are frozen and unchanged. No target is generated from a reduced
runtime subset. The new audit source must equal its exact fixed print-axioms
program. Twenty-three additive-audit mutation tests and twenty-one scope/
preservation tests supplement all old guard tests.

A hash-frozen copy of the old release receipt protects 373 old source inputs,
including every old mathematical module, the manuscript/version sources,
preparations, all pins, the production workflow and old guard implementations.
Only the explicitly listed import/integration/documentation entry points may
change. The production workflow remains one exact-head Ubuntu job with a
30-minute limit, project-only cache and no ordinary push/synchronize trigger.

## 6. Verification boundaries and cost accounting

Local evidence is recorded in `verification/review-v30-local/`: targeted
new-module compilation with its complete old dependency closure, all static
and mutation guards, the new fixed-target kernel audit, dependency revisions,
and before/after source hashes. Direct Lean module compilation is NOT
misreported as a fresh full `lake build`. Exact-head full hosted integration
is recorded separately in PR #3. Old v29 CI success is not new-head evidence.

The previous maintenance PR #5 was closed without merge. Its one run
36292369466 was CANCELLED: static guards/cache succeeded, but full build,
full audit and export did not complete. It was not rerun. The earlier PR #4
compiler transport used three bounded runs (one failure, two successes),
which are infrastructure rather than mathematical verification. Those
already available artifacts were reused locally; no new transport was run.
No monetary billing information was accessed.

## 7. Original full-paper obligations retained

Still pending: unbounded-quadrature generator identification; characteristic
uniqueness; general Gaussian states/unitaries and SAME retained-environment
MS/QSI maps; output moment-domain and covariance identification as conclusions;
normalized Gaussian measurement-and-preparation including nonzero rank-one
response at det X=0; equality to the SAME actual channel and all-reference
EB sufficiency; general exact-zero/EB/time-set/extended-infimum equivalence;
quantitative Williamson negativity; general positive h_S energy coordinates;
integer Hankel continuation/normalization; full finite-turn action, geometry,
Hessian and jets; original ODE enclosures, root existence/uniqueness/counts,
whole-interval purity, quoted values and figure certifications.

The old general covariance-identification premise has NOT disappeared from
the general MS/QSI witness. The original preparation surfaces, retained
entropy marginal, initializations and energy conventions are unchanged.

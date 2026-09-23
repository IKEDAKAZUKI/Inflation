# Inflation — Lean 4 formalization

**Review v28. Full-paper formalization remains in progress.**
Current scope: `FORMALIZATION_STATUS.md`.
External review v18 response: `paper/REVIEW_V28_RESPONSE.md`.
Acceptance matrix: `paper/REVIEW_V28_ACCEPTANCE.json`.

## Same CFC trace norm, now a Banach space

The actual Fock trace-class subtype now has the norm triangle, complex linear
structure, ideal estimates, trace pairing/cyclicity, finite-rank nuclear density
and completeness. Polar contraction and Hilbert-Schmidt factorization connect
these results to the existing CFC absolute-value trace norm. No disconnected
completion and no false operator-order absolute-value triangle are used.

The intrinsic mixed covariance predicate uses Hilbert-Schmidt images of
`(R_i-d_i)sqrt(rho)`. It includes the unchanged pure predicate and gives uniqueness
for the same density and mean. Review v27 additionally proves uniqueness
of BOTH mean and covariance, full covariance matrix positivity and
nonnegative variance of every real linear combination. It constructs these images and real
centered means for every finite-energy two-mode density, then proves finite
energy and centered intrinsic mixed covariance for the actual noisy TMSV output.
Review v28 derives weak CCR, actual quantum uncertainty, bounded positive-PT
momentum reversal and the all-finite-energy pure-loss moment law with its
explicit same-source TMSV entries. All-input Weyl action and general MS/QSI
Gaussian realization remain separate pending obligations.

## Actual noisy pure loss, not another unitary example

For every `eta in [0,1]` and arbitrary reference basis index type, the literal
binomial Fock isometry is constructed and its environment is reduced by an
actual trace-norm convergent partial trace. The Schrödinger map acts on ALL
trace-class inputs, is positive, trace preserving and contractive. Its bounded
Heisenberg observable map has exact trace duality, unitality, operator-norm
contraction, complete positivity on every Hermitian positive finite operator
block, and normality for every trace-pairing ultraweak net. Hermitian symmetry
is part of the positivity criterion; accretivity alone is not called positivity.

The SAME source TMSV at n>0 is passed through this map. Its actual trace-class
partial transpose is self-adjoint and trace one. The finite vector

```
v = sqrt(eta)|0,1> - lambda|1,0>, lambda=sqrt(n/(n+1))
```

has exact expectation

```
<v, outputPT v> = -(1-lambda^2) eta lambda^2 (1+eta) < 0  (eta>0).
```

The preserved Jordan criterion gives positive ACTUAL logarithmic trace norm.
For `0<eta<1`, the actual density has no rank-one representation: the output is
genuinely mixed. The normal channel was not merely inferred from Gaussian
matrices or a unitary endpoint.

## Separate cutoffs and exact endpoints

The original finite Schmidt cutoffs are unnormalized, with trace
`1-lambda^(2K)`. The actual density and PT output errors are separately bounded
by `2lambda^K` and `2(1+lambda)/(1-lambda)lambda^K`, and both limits are proved
in the same Banach trace norm. PT remains a coefficient relation on its proved
domain, never a globally trace-norm continuous map.

`eta=1` is identity on every trace-class input/reference. `eta=0` satisfies the
actual vacuum-reset/reference-marginal coefficient formula. For this TMSV output
family, `log norm_1(outputPT)=0 iff eta=0` is proved. This is not relabeled the
general all-reference Gaussian EB theorem or `T_G=N_EB`.

## Closed separability, actual EB and local post-processing

Review v26 constructs full trace-norm-closed separability, proves that a
separable state has positive **existing bounded** partial transpose using
finite bounded witnesses, and connects the same source TMSV's actual noisy
output to nonseparability. A CFC-square-root positive-density expansion permits
arbitrary mixed reference marginals. The constructed pure-loss channel is
all-input/all-reference EB exactly at zero transmission, and its source TMSV
logarithmic negativity vanishes exactly in that case.

Actual local tensor extensions and composition preserve closed separability
and EB. This is a derived theorem, not a channel-record field. The record is
realized by the concrete noisy loss channel; its product action is proved
for all trace-class inputs. A reset-to-positive-transmission revival excludes
an intermediate local channel factorization. General Gaussian MS/QSI
realization and the paper's numerical revival are still separate obligations.

## Scope and verification

Six new independent contracts are in `Mukanov/Paper/ReviewV28Spec.lean`.
There are **130 new named audit targets in 14 new modules**, and **1871 fixed
axiom targets**, retaining all **1741** v27 targets. All **253 project modules**
are rooted; **255 Lean sources** enter escape checks, with **221 guard-test executions**,
**179 canonical equation labels**, and **212 registered claims**.
Counts describe verification scope, not paper-completion percentages.

```
python3 scripts/verify_release.py --output verification/review-v28-release
```

A successful release records immutable source fingerprints, full incremental
library compilation, all guards/source checks and every fixed axiom target.
Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. The source
bytes must be unchanged during verification and match the committed Git blobs.
The separate exact-head hosted result is recorded on PR #3. Cache reuse is
explicit; no clean/cold rebuild is claimed, and v27 Actions #37 is not reused
as evidence for v28. One consolidated push and at most one hosted request are
used with the unchanged 30-minute single-job workflow. Billing is not accessed.

Full-paper gaps are listed in `FORMALIZATION_STATUS.md` and the acceptance
matrix: general Gaussian covariance/Weyl laws and general MS/QSI channel
realization; general Gaussian measure-and-prepare, including singular rank-one
response; the general finite-energy EB/clock theorem; quantitative spectral
negativity and general energy coordinates; integer Hankel continuation;
finite-turn geometry/jets; and the actual ODE/numerical/figure certifications.
The paper, source versions, bibliography and dependency pins are preserved.

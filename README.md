# Inflation — Lean 4 formalization

**Review v25. Full-paper formalization remains in progress.**
Current scope: `FORMALIZATION_STATUS.md`.
External review v17 response: `paper/REVIEW_V25_RESPONSE.md`.
Acceptance matrix: `paper/REVIEW_V25_ACCEPTANCE.json`.

## Same CFC trace norm, now a Banach space

The actual Fock trace-class subtype now has the norm triangle, complex linear
structure, ideal estimates, trace pairing/cyclicity, finite-rank nuclear density
and completeness. Polar contraction and Hilbert-Schmidt factorization connect
these results to the existing CFC absolute-value trace norm. No disconnected
completion and no false operator-order absolute-value triangle are used.

The intrinsic mixed covariance predicate uses Hilbert-Schmidt images of
`(R_i-d_i)sqrt(rho)`. It includes the unchanged pure predicate and gives uniqueness
for the same density and mean. Constructing these images and the explicit X,Y
for the noisy output below remains a separate moment/Weyl target.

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

## Scope and verification

Six independent contracts are in `Mukanov/Paper/ReviewV25Spec.lean`. There are
**171 new named results**, **20 new modules**, **1528 fixed axiom targets**
including every one of the **1357** v24 targets, **219 rooted project modules**,
**221 Lean source files** in proof-escape checks, **115 guard tests**,
**179 canonical equation labels**, and **190 registered claims**.
Counts describe verification scope, not completion percentages.

Run:

```
python3 scripts/verify_release.py --output verification/review-v25-release
```

The full release result records immutable source fingerprints, the complete
incremental library build, all guards/source checks and the fixed axiom audit.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Successful local
results must have unchanged source inputs; their bytes are checked against the
published Git blobs. The separate exact-head hosted outcome is recorded on PR #3.
Neither cached dependencies nor an incremental build are called a clean/cold
rebuild. Prior v23 run #34 is not reused as a result for v24/v25.

Remaining work includes actual mixed-output Gaussian covariance/Weyl identities,
general noisy MS/QSI channel realization, closed-convex all-reference separability
and EB, singular rank-one Gaussian measurements, general output spectral
negativity and clock equality, general h_S energy coordinates, integer Hankel,
finite-turn geometry/jets and actual ODE/numerical/figure certificates. Accepted
sharp MS estimates and earlier physical/probability certificates remain protected.

## Bounded Actions cost

The public base is v24 `3b3ca5ed6acf4e7fb344f0cddbb80640479e8d6a`.
The workflow and all manuscript/bibliography/toolchain pins are unchanged:
no ordinary-push/synchronize trigger, one Ubuntu job, exact-head checkout,
project-only cache, concurrency cancellation, full guards and a 30-minute cap.
Changes are batched into one proof/evidence push and at most one new hosted
integration request after local verification. Actual runtime/status is reported
from that run; no currency cost is inferred. Main remains unmerged.

# Inflation — Lean 4 formalization

**Review v23. Full-paper formalization remains in progress.**
Current scope: `FORMALIZATION_STATUS.md`.
External review v15 response: `paper/REVIEW_V23_RESPONSE.md`.
Acceptance matrix: `paper/REVIEW_V23_ACCEPTANCE.json`.

## Concrete MS uniformity and the same retained BD family

The actual bounded physical MS parameters now discharge the generic uniform
hypotheses. The source mass stays `m2=bare^2+r^2`. Finite matrix norms give a
common UV majorant `Abar/t`, common `cK` and finite raw coefficient L1 bounds.
The sharper proposed logarithmic mass is proved separately, including finite
integrability and set/interval conversion; the family construction uses the
also-proved coarse bound. Neither bound is an assumed norm of the unknown W.

One normalized global W family is identified with independently specified raw
positive-frequency BD modes N. The state/fixed-environment estimates, exact
preparation-surface covariance transport, retained covariance-level CP and
actual time-varying retained-noise bounds use that same W and N. Common tails
are `nu_E-1/2 <= K^2/t^2` and `Delta nu_E <= 2K^2/t^2`; both retained noise
invariants keep their mixed `1/t` and `1/t^2` errors. No freezing of VE(t) or
uniform positive lower bound on the nonzero turn coupling is assumed.

## Actual infinite-dimensional TMSV input

The bosonic files construct a norm-one infinite Schmidt series in the actual
Fock Hilbert space, its positive trace-one rank-one density operator, both local
spectral number expectations n, and its domain-specific reference partial
transpose. The trace-class criterion and trace norm use the diagonal of the
ACTUAL CFC absolute value `sqrt(T* T)`, not a coefficient formula assigned to a
finite matrix proxy. Weighted-swap absolute values are proved by positive-square
root uniqueness.

For `lambda=sqrt(n/(n+1))`, the actual input PT is self-adjoint, trace one,
nonpositive, trace-class and has trace norm `(1+lambda)/(1-lambda)`. The literal
unnormalized finite-rank cutoffs have trace `1-lambda^(2K)` and exact PT error

```
[(1+lambda)/(1-lambda)] [2 lambda^K-lambda^(2K)]
  <= 2 [(1+lambda)/(1-lambda)] lambda^K.
```

Weighted absolute-PT moment summability is proved explicitly. Finite-rank
maximally entangled states embedded in the infinite Fock space also prove that
no globally uniform trace-norm bound for partial transpose exists. PT is a
matrix-coefficient relation with a proved domain, not an everywhere bounded map.

This is an **input operator theorem**, not a construction of arbitrary normal
Gaussian output channels. General trace-class Banach/basis-independent structure,
Weyl and POVM realization, normal CPTP tensor extensions, output moments and
all-reference EB remain separate. Matrix `T_G` is not called operator `N_EB`.

## Verification and preserved scope

The fixed manifest contains **1200 targets**, preserving all **1090** v22 targets
and adding **110** named lemmas/theorems. There are **185 project modules**,
**187 Lean source files** in the escape audit, **67 integrity/regression tests**,
**179 canonical equation labels**, and **166 registered claims**. Counts are
verification scope, not a completion percentage. Four independent source
contracts in `Mukanov/Paper/ReviewV23Spec.lean` state the concrete same-BD family,
explicit raw logarithmic mass, actual TMSV input and the global PT obstruction.

Run:

```
python3 scripts/verify_release.py --output verification/review-v23-release
```

The release result records exact source fingerprints, the whole library build,
all guard/source checks and the full **1200-target** axiom audit. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. Publication requires successful
checks with unchanged source inputs. The separate exact-commit hosted result
is recorded on PR #3, not inferred from successful baseline run #33.

All earlier actual Hankel normalization/benchmark/open-region proofs, original
cross-noise resolvent, Bures/probability theory, general local-L1 construction and
sharp scalar integral are preserved. Remaining source applications include the
sharp entrywise MS-kernel correspondence, integer-order Hankel continuation,
finite-turn geometry/jets and actual ODE/numerical/figure certificates.

## Actions cost control

The existing workflow is unchanged: no ordinary-push/synchronize trigger, one
Ubuntu job, exact-head checkout, project-only build cache, concurrency
cancellation, full verification gates and a 30-minute cap. Work is batched for
one source/evidence push and at most one new hosted integration request.
Billing records are not accessed; no currency amount is inferred from runtime.
Canonical manuscript, requested Drive snapshot, bibliography and Lean/mathlib
pins are unchanged. This branch update does not merge main.

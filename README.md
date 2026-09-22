# Inflation — Lean 4 formalization

**Review v24. Full-paper formalization remains in progress.**
Current scope: `FORMALIZATION_STATUS.md`.
Response to external review v16: `paper/REVIEW_V24_RESPONSE.md`.
Acceptance matrix: `paper/REVIEW_V24_ACCEPTANCE.json`.

## Actual trace class, TMSV covariance and channel outputs

The new trace-class subtype carries an actual summability certificate. An
extended nonnegative trace norm retains infinity outside the domain; the raw
real-valued selector is NOT a norm on every bounded operator. The infinite
identity is an explicit regression: it is not trace class, its raw selector is
zero, and its extended norm is infinity.

Actual CFC square roots, Hilbert Parseval and nonnegative double sums prove
basis independence of the domain and finite norm. Faithfulness, scalar
compatibility, positive-cone additivity/monotonicity, operator-norm domination
and CFC Jordan decomposition are proved. For a self-adjoint trace-one trace-class
operator, trace norm one is equivalent to positivity, and positive natural-log
norm is equivalent to nonpositivity. General triangle/ideal/density/completeness
and a full Banach trace-class structure remain separate.

The SAME infinite v23 TMSV density now has explicit l2 images under the canonical
unbounded ladder/quadrature coordinate graphs. Zero means, the cross moment
`sqrt(n(n+1))`, and all sixteen quadratic-form covariance entries are connected
to the existing `tmsvCovariance n`. The isotropic oscillator reference excitation
is evaluated from those actual forms as `n omega`; a general positive h_S
implementing Gaussian unitary is not assumed.

The unnormalized density cutoffs satisfy `norm_1(rho-rho_K)<=2 lambda^K`, proved
with an actual CFC rank-two absolute value. This is separate from the preserved
PT cutoff error `[(1+lambda)/(1-lambda)] [2lambda^K-lambda^(2K)]`. A domain-safe
closed-graph theorem transports a PT relation through TWO independently proved
trace-norm limits, never through a globally bounded partial-transpose map.

Actual unitary conjugation is completely positive at every finite matrix
amplification, preserves suprema/normality, and maps all density inputs to
trace-one density outputs. Concrete local phase unitaries are constructed for
EVERY reference index type. For `U_z|k,l>=z^k|k,l>`, `norm(z)=1`, the actual TMSV
output has its canonical quadrature domains, literal source covariance with
`X=[[Re z,-Im z],[Im z,Re z]], Y=0`, actual NPT/trace-class PT, exact trace norm and
both cutoff limits. The output PT is also proved by explicitly applying the
two-limit closed-graph theorem to those finite cutoffs.

**This is a real unitary/phase output theorem, not the arbitrary noisy Gaussian
channel theorem.** Physical MS symplectic implementability/partial trace,
Gaussian Weyl and POVM realization, generic noisy output moments and
all-reference EB remain. Matrix `T_G` is not relabeled operator `N_EB`.

## Signed spectral operators and the original sharp MS kernel

Signed summable diagonal operators have ACTUAL CFC absolute value
`diag(abs(weights))`. For `nu>0`, the operator with weights
`2/(2nu+1) [(2nu-1)/(2nu+1)]^k` has trace one, trace norm
`max(1,1/(2nu))`, and is positive iff `nu>=1/2`. Below half it is not packaged as a
density operator. Natural-log norm and the two-mode product formulas are proved.
Their characteristic functions and identification with generic physical output
PTs by Williamson unitaries are still separate.

A second integration by parts on the ACTUAL ordered MS matrix kernel proves

```
norm(improperIntegralAtTop(msDressedOscillation r xStar, X)
     + msBoundaryTerm(r,xStar,X))
  <= (1+R/2)(R+1)(R+4)/(4X^2),
```

for `abs(r)<=R`, `R>=0`, `X,xStar>0`. The original conditional integral and OLD
boundary term are preserved. This direct matrix proof is an alternative to the
review's proposed six-frequency expansion, with a stronger constant than its
safe factor `1/2`. The literal six-frequency identity is not assumed or added.

## Verification and cost policy

Seven independent source contracts are in `Mukanov/Paper/ReviewV24Spec.lean`.
The fixed audit manifest contains **1357 targets**, preserving all **1200** v23
targets and adding **157 named theorem/lemma targets** in fourteen modules.
There are **199 project modules**, **201 audited Lean source files**, **90 guard
tests**, **179 canonical equation labels**, and **179 registered claims**.
These are verification scope, not completion percentages.

```
python3 scripts/verify_release.py --output verification/review-v24-release
```

The full release result requires all 12 stages, an unchanged source fingerprint
inventory and the complete fixed axiom audit, allowing only `propext`,
`Classical.choice` and `Quot.sound`. Evidence and raw logs are stored in the
release directory. Editor checks and earlier green commits are not substitute
release evidence. The exact published-head hosted outcome is recorded on PR #3.

No ordinary-push/synchronize CI trigger is added. The unchanged workflow keeps
one Ubuntu job, exact-head checkout, project/mathlib cache reuse, cancellation
of duplicate runs, full verification gates and a 30-minute cap. Work is batched
into one source/evidence push and at most one new exact-head integration run.
No billing amount is inferred. Main is not merged by this update.

All earlier actual Hankel/physical-region, uniform physical MS/BD, retained
noise, original local-L1 dynamics, scalar oscillatory, source resolvent,
Bures and finite-observation results remain. Integer-order Hankel, finite-turn
geometry/jets, actual ODE enclosures and all quoted numerical/figure claims
still have separate acceptance conditions. Source snapshots, bibliography,
Lean/mathlib pins and workflow bytes are unchanged.

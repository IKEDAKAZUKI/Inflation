# Formalization status — Review v25

**Full-paper formalization is not complete.** Current scope is recorded in
`paper/REVIEW_V25_ACCEPTANCE.json`; the response to external review v17 is
`paper/REVIEW_V25_RESPONSE.md`. The v24 status and exact 1357-target baseline
are archived in `paper/history/` and remain protected.

## Verified base and source preservation

The actual public starting HEAD is v24
`3b3ca5ed6acf4e7fb344f0cddbb80640479e8d6a` on
`formalize/unified-manuscript`. The review predates its publication. At task
start the latest hosted success was still v23 run #34, not a v24 run. A fresh
exact-head hosted verification is required for this new release; a baseline
green badge is not reused as evidence for changed code.

The previously accepted trace-domain/basis-independent norm/Jordan results,
actual pure TMSV covariance, actual unitary output, both cutoff limits, sharp
scalar integral and direct sharp actual MS matrix tail are preserved. The
concrete uniform MS/BD/retained-environment families, canonical noninteger
Hankel certificates/open region, source resolvent and probability theory are
also unchanged. Only the AllResults import aggregator changes among existing
mathematical modules. Original manuscripts, bibliography and pins are unchanged.

Unpublished trace-class/mixed/isometry work from the interrupted attempt was
copied into an isolated release workspace, completed, and connected to actual
partial trace and noisy outputs. The original working directory was not reset.

## 1. The same CFC trace class is now a Banach space

`PolarFactor.lean` constructs the polar contraction from the actual range and
absolute-value norm identity. `HilbertSchmidt.lean` constructs the square-sum
column space, proves adjoint and left/right ideal bounds, and factors every
actual CFC trace-class operator as P*Q with its HS norm budget controlled by
the original trace norm.

`TraceIdeal.lean` and `TraceNorm.lean` derive trace-class closure under addition,
star, multiplication by bounded operators, and the norm triangle from this
factorization, polar contraction and scalar trace pairing. The false noncommuting
Loewner inequality |A+B|<=|A|+|B| is NEVER used. The real-valued totalized selector
outside its domain is not given a Norm instance on all bounded operators.

`TraceBanach.lean` equips the SAME subtype FockTraceClass with complex vector
space, actual CFC norm and CompleteSpace. Completeness uses operator-norm limits
and lower semicontinuity of finite absolute-value diagonal sums. It is not an
unconnected abstract completion. `NuclearSeries.lean` proves actual rank-one
absolute values and trace norms, and trace-norm convergent nuclear expansions
whose finite sums give finite-rank density. `TraceMaps.lean` supplies rectangular
sandwich maps and isometry pushforward, with ideal bounds and trace preservation.
`TracePairing.lean` proves bounded-observable pairing, cyclicity and continuity
on arbitrary trace-class inputs, including nonpositive ones.

## 2. Intrinsic mixed covariance, without weakening the pure predicate

`MixedCovariance.lean` defines HasFockCovariance using positivity, trace one,
actual Hilbert-Schmidt images of (R_i-d_i)sqrt(rho), their domains, zero centered
first moments and the real Hilbert-Schmidt Gram matrix. It proves the old pure
predicate implies this mixed predicate and that fixed rho and mean determine
a unique covariance. The old pure predicate, which requires rho=rankOne psi psi,
is not changed or reused as a noisy-output assumption.

**Remaining here:** the intrinsic HS quadrature images and explicit Gaussian
covariance transformation have NOT yet been constructed for the noisy pure-loss
output below. In particular, X=sqrt(eta)I and Y=(1-eta)I/2 are still a moment/Weyl
bridge to prove, not a matrix assignment that counts as an operator theorem.

## 3. Actual partial trace and the full pure-loss channel

`FockSlices.lean` constructs actual environment extraction contractions on
l2(I x E), their adjoints and double Parseval identities. `PartialTrace.lean`
uses the same HS factorization to prove that the reduced Kraus terms are
absolutely summable in TRACE NORM for EVERY trace-class input, with total norm
at most the input norm. Their sum defines an actual bounded linear partial trace.
Trace preservation, positivity and literal matrix coefficients are proved.
No operator-norm convergence of an infinite completeness sum is asserted.

For every reference basis index type kappa and every eta in [0,1],
`PureLossIsometry.lean` constructs the actual infinite Hilbert isometry

    V_eta |m,r> = sum_(ell<=m) sqrt(choose(m,ell))
                  sqrt(eta)^(m-ell) sqrt(1-eta)^ell |m-ell,r,ell>.

The coefficient version uses sqrt(choose(m,ell) eta^(m-ell)(1-eta)^ell), including
both endpoints. Hilbert summability and norm preservation follow from the
binomial theorem and nonnegative summation. The environment is the last index;
the reference index is untouched. `PureLossChannel.lean` extracts the actual
Kraus operators and composes isometry pushforward with the constructed partial
trace. The resulting Schrödinger map is a trace-preserving positive contraction
on all trace-class inputs and every reference index type, not only Gaussian
states or finite photon cutoffs.

`FockAmplification.lean` constructs the genuine bounded-observable A tensor I
star homomorphism and proves its trace pairing with partial trace. The
Schrödinger and Heisenberg directions are distinct. `PureLossDual.lean` proves

    Tr[A Phi_*(T)] = Tr[Phi^*(A) T],

unitality, operator-norm contraction, a bounded Heisenberg interface, complete
positivity on every finite Hermitian positive block tested against all Hilbert
vectors, and normality for every net in the explicit trace-class-pairing
ultraweak topology. Hermitian symmetry is included in the block-positivity
predicate; accretivity alone is not mislabeled positivity. The observable
amplification also exports mathlib's native completely-positive star homomorphism.

## 4. Same source TMSV, actual noisy output and actual PT

The source n>0 input and lambda=sqrt(n/(n+1)) are unchanged. The output is the
application of the constructed pure-loss map to that same rank-one density.
Its partial transpose is the application of the SAME map to the existing
trace-class input PT. `PartialTransposeDomain.lean` supplies adjoint/self-adjoint
and trace relations; `PureLossChannel.lean` proves the coefficient PT relation
by the actual summable Kraus series. This is valid on a proved domain, not a
continuous partial-transpose map on the whole trace class.

`PureLossTMSV.lean` computes the actual output PT compression on |0,1>,|1,0>:

    (1-lambda^2) [[lambda^2(1-eta), lambda sqrt(eta)],
                  [lambda sqrt(eta), 0]].

For the literal finite Hilbert vector
v=sqrt(eta)|0,1>-lambda|1,0>, the actual expectation is

    <v,Tv> = -(1-lambda^2) eta lambda^2(1+eta) < 0  (eta>0).

The output PT is trace-class, self-adjoint and trace one. The preserved Jordan
criterion therefore gives positive ACTUAL log trace norm for all eta>0, including
the genuinely noisy interval 0<eta<1. No Williamson theorem, symplectic-spectrum
negativity formula, presumed covariance matrix, or EB implication is used.

`PureLossMixedOutput.lean` proves that for 0<eta<1 the actual output has no
rank-one representation, and hence cannot satisfy the pure covariance predicate.
It is not just another phase rotation or the eta=1 case.

## 5. Both cutoffs, both endpoints and a qualitative zero test

`PureLossLimits.lean` keeps the original UNNORMALIZED finite Schmidt truncations.
Their trace remains 1-lambda^(2K), and the density and PT output differences are
separately bounded by

    2 lambda^K,
    2 [(1+lambda)/(1-lambda)] lambda^K,

respectively. Both converge in the actual Banach trace norm, and the cutoff
outputs satisfy the literal PT relation. No global PT continuity is introduced.

Eta=1 is proved to be identity on EVERY trace-class input/reference. Eta=0 has
the actual vacuum reset/reference-marginal coefficient formula. The reset TMSV
PT is identified with a positive diagonal operator, and the actual zero test is

    log norm_1(TMSV_output_PT) = 0  iff  eta=0.

This is the pure-loss log-negativity sign/zero theorem. It is NOT the general
Gaussian all-reference entanglement-breaking theorem and does not identify T_G
with N_EB. The rank-one singular response case det X=0, rank X=1 is not replaced
by the rank-zero reset example.

## 6. Remaining manuscript obligations

- Intrinsic mixed-output quadrature domains and actual Gaussian X,Y/Weyl
  characteristic identities, for pure loss and then general physical channels;
  actual noisy MS/QSI realization and general h_S energy-coordinate unitary.
- Trace-norm-closed convex separability, its finite bounded-witness/PT bridge,
  actual measure-and-prepare including singular rank-one Gaussian observables,
  all-reference EB and the threshold-set/clock identity T_G=N_EB. The present
  pure-loss NPT result does not substitute for these general operator statements.
- Williamson/unitary/characteristic-function uniqueness connecting existing
  signed spectral operators to arbitrary Gaussian output PT and quantitative
  negativity values. The sign criterion here is not that spectral formula.
- The fixed-source finite-frequency coordinate identity remains separate from
  the accepted actual MS matrix remainder theorem. The two-IBP prose correction
  is documented, not silently applied to the fingerprinted manuscript.
- Integer-order Hankel continuation through orders1/0; finite-turn action,
  connection/Hessian, entropy mass, smooth completion and jets; actual ODE
  residual enclosures and all quoted roots/counts/purity/onset/negativity/figures;
  actual CPTP post-processing preservation of all-reference EB/CP-indivisibility.

## 7. Independent contracts, verification and Actions budget

`Paper/ReviewV25Spec.lean` contains six independent source-facing contracts:
actual CFC Banach/ideal/pairing/nuclear core, mixed-covariance inclusion and
uniqueness, literal binomial noisy channel with both bounded directions,
source TMSV output/PT/witness/mixedness, both unnormalized cutoffs, and endpoints
with the actual log-zero criterion. There are 171 new named audit targets in
20 new modules, retaining all 1357 baseline targets for 1528 total. All 219
project modules are rooted, 221 Lean sources enter escape checks, and 115 tests
(13 audit,99 claim/source,3 version) run through the unchanged gates. The source
mapping has 179 canonical equation labels and 190 registered claims. Counts
are verification scope, never a paper-completion percentage.

Publication requires the whole release verifier's `passed=true` and
`source_unchanged=true`, full library compilation, all fixed kernel axiom targets
and only propext, Classical.choice and Quot.sound. Raw evidence is in
`verification/review-v25-release/RESULT.json` and adjacent logs. The verified
input bytes are compared with the final Git blobs before the single push.
Editor checks and previous run #34 are not new-commit integration evidence.
Incremental project/dependency cache reuse is explicit; no clean/cold dependency
rebuild is claimed.

Canonical manuscript SHA256:
`1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`.
Requested Drive snapshot SHA256:
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
Bibliography, toolchain, mathlib pins and workflow bytes are unchanged.

The workflow retains no ordinary-push/synchronize trigger, one Ubuntu job,
exact-head checkout, project-only cache, concurrency cancellation, all gates
and a 30-minute upper bound. One batched proof/evidence push and at most one new
hosted integration request are intended; the actual exact-head result is recorded
on PR #3. Billing records are not accessed, and main is not merged.

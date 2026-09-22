# Response to attached review v15 — repository release v23

The inspected starting point is release v22,
`dde6e80f5d5d181b6961c46ec7458761062b6762`, with successful exact-head Actions
run #33. The review correctly identifies the actual Hankel benchmark/open
regions, general source resolvent, original local-L1 global theorem, sharp
literal scalar integral, abstract uniform theorem and Bures/finite-observation
probability theory as established. Those results and their 1090 audit targets
are preserved, not rebuilt from external numerical diagnostics.

## A01–A03: actual bounded MS parameters and the same retained BD family

`MS/UniformParameterBounds.lean` proves the proposed actual matrix norms and
common UV constants, preserves the original primitive and raw data, and weakens
cK by a monotonicity theorem without changing the generator. The physical source
mass is bare^2+r^2. The family construction uses a fully proved coarse common
finite raw coefficient L1 bound. `MS/UniformLogMass.lean` additionally proves
the proposed logarithmic bound and its nonnegativity, including integrability
and set/interval conversion; it is not mislabeled as the bound used internally
where the coarse bound is used.

`Paper/ConcreteUniformMS.lean` discharges the actual uniform theorem inputs and
identifies any normalized raw family with independently specified BD modes by
proved global/normalized uniqueness. `Persistent/UniformRetainedEnvironment.lean`
uses the actual entropy marginal of the same pure covariance and derives common
quadratic tails and explicit mixed first/second-order noise differences. The
period comparison uses only t exp(T)>=t, not a uniform positive lower bound on r.

`Paper/ConcreteUniformRetainedMS.lean` combines these results. The independent
`originalConcreteMSFamily_checked` directly quantifies bounded physical r and
bare parameters, constructs W and N, and states the raw source equation,
normalization, modeCovariance identity, exact surface transport, retained
covariance-level CP, uniform state/fixed-environment bounds and uniform actual
retained-noise bounds. Its physical premises contain no UVHypotheses, assumed
solution norm, assumed finite-mass certificate or assumed period difference.
The two retained environments are explicitly evaluated at distinct preparation
times. This closes the proposed constant-turn family application; arbitrary
varying-profile compact families are not silently added.

## A05/A07/A08: actual TMSV input rather than another covariance proxy

The three bosonic modules use infinite-dimensional lp/Fock Hilbert vectors and
actual continuous linear operators. The source density is rankOne psi psi,
with psi the infinite geometric Schmidt series. Rank-one and weighted-swap
absolute values are computed with the actual CFC square root of T* T. The
trace-class criterion is summability of the canonical-basis diagonal of this
absolute value; exact trace norms are proved for the operators in use, not
assigned to a list of coefficients.

The source n>0 gives a norm-one vector, positive trace-one density operator and
both number expectations n as convergent spectral diagonal sums of that same
operator. The PT relation holds for the constructed weighted swap. Its trace
norm is (1+lambda)/(1-lambda), it is self-adjoint and trace one, and an actual
antisymmetric two-ket vector witnesses nonpositivity. Natural logarithms are
preserved. Polynomially weighted actual absolute-PT diagonals are summable;
ordinary trace-class convergence was not used as a substitute for moment-domain
estimates.

The literal unnormalized rank-one truncations have trace 1-lambda^(2K) and exact
PT trace-norm error A^2(2lambda^K-lambda^(2K))<=2A^2 lambda^K. Matrix-coefficient
partial transpose is unique on its domain. Actual maximally entangled finite-
rank states embedded in the infinite Fock space have input norm 1 and PT norm d,
which disproves a dimension-independent bound. A globally bounded PT map is not
introduced anywhere.

`originalTMSVInput_checked` independently spells out the infinite Hilbert sum,
actual rank-one operators, spectral number moments, self-adjoint trace-one NPT
operator, exact trace norm, weighted domain and finite unnormalized cutoffs.
`noGlobalBoundedPT_checked` independently states the norm obstruction.

## What remains, without relabeling

A05 is partially addressed by actual input operators and concrete trace-class
criteria, not completed as a general trace-class Banach/basis-independent API.
Weyl operators, the Hilbert tensor-product/normal-channel machinery, actual
Gaussian POVMs and CP/TP maps and tensor extensions remain. A08 is completed for
the input and its specific PT domain; the Gaussian channel OUTPUT PT and its
characteristic-function/moment/covariance bridge remain. Thus A06 and A09 are
not closed: arbitrary-reference trace-norm-closed convex separability, actual
measure-and-prepare EB and T_G=N_EB are not inferred from the matrix criterion.
The input log-negativity result is not a certification of output values.

A04's actual sharp finite-frequency entrywise MS expansion, A10's integer-order
Hankel extension, A11's finite-turn geometry/jets and A12's actual ODE/numerical/
figure certificates also remain. The canonical noninteger Hankel benchmark and
previous source theorems remain valid and unchanged. Full-paper completion is
explicitly false in the acceptance matrix and status.

## Verification and Actions contract

The release contains 110 new named lemmas/theorems and four independent source
contracts. All 1090 old targets remain, for 1200 total. All 185 project modules
are rooted, 187 Lean sources enter the escape audit, and 67 tests run through
the unchanged guard commands. The source mapping still covers all 179 canonical
equation labels; 166 claims now distinguish the new operator-input and concrete
family scopes. Neither counts nor a green build are a completion percentage.

The full verifier writes immutable input fingerprints, all results and raw logs
to `verification/review-v23-release/`. Publication requires its success, unchanged
source inputs, a complete fixed axiom audit and the same standard allowlist.
Hosted verification is requested only after batching the proof and evidence;
one new exact-head run is the cost target. The workflow, pins and manuscript
snapshots are unchanged, and no billing amount is inferred from elapsed time.

# Formalization status — Review v20

**Full-paper formalization remains in progress.** This file is the current
scope record; superseded scope lists are archived under `paper/history/`.
`paper/REVIEW_V20_ACCEPTANCE.json` tracks the twelve current review conditions.
The fixed audit now contains 979 targets: all previous 841 plus 138 new public
results. Counts of modules, equations and targets are not completion percentages.

## Source preservation

The canonical manuscript, the requested Drive manuscript snapshot and the
bibliography are unchanged. `paper/SOURCE_VERSIONS.json` and the stored SHA256
files identify both snapshots; label correspondence is not asserted to be a
mathematical equivalence theorem. All 179 canonical equation labels remain.
Lean `v4.33.1` and the pinned mathlib revision are unchanged.

## Preserved completed layers

The concrete continuous-coefficient MS/BD construction, positive-frequency
identification, global fundamental matrix and covariance/response results remain
proved. The original broader locally-L1/AC statement is still distinguished below.

The actual QSI matrix exponential, finite noise, matrix CP, stationary limit,
unique positive Gaussian witness zero T_G and its persistence remain proved.
The v18 actual slow one/two-time probability laws, genuine all-coupling
Wasserstein bounds, physical stationary normalization and original ENNReal
upper-certified clock are unchanged, including infinity for an empty set.

The v19 scalar Gaussian transport equality, arbitrary finite Gaussian coupling
replacement, source 2x2 Bures identity for all PSD covariance ranks, coincident
normalization D2(u,u)=D1(u), all-three-protocol finite-J shared Gaussian laws,
spectral-norm bounds, separate Frobenius relaxation, coordinate consistency and
source sqrt(J V_infinity) supremum bound remain proved. No general-dimension
Bures trace optimization or path-space convergence is required or asserted here.
The normalized chart-box six-field certificate is preserved and reused.

## Newly completed actual canonical Hankel input

`RegularizedBessel` constructs the actual canonical 0F1 from mathlib's
regularized hypergeometric function, with its convergent Gamma coefficient
series, derivative and contiguous identities. `BesselWronskian` derives the
cross-order invariant and the real Bessel Wronskian from those identities and
the canonical Gamma reflection identity. No Bessel Wronskian is added as an axiom.

`HankelInput` defines exactly the manuscript phase, field amplitude and canonical
momentum. The phase-free s,q identities and signed Im(conj(phi)*p)=-1/2 are
proved analytically. The first-kind Hankel function is explicitly on the
noninteger-order chart; this is not a global extension through integer order.
The benchmark and the physical open region below lie in that chart.

`GammaTruncation` proves bounds for the actual Real.Gamma integral using a finite
exp(-t) polynomial on [0,32] and an explicit tail on [32,infinity). At the two
required positive arguments, 128 terms have certified total error at most 1e-11.
This avoids importing an unformalized Stirling remainder. `BesselTruncation`
controls the actual 0F1 tail by a common geometric ratio after the signed initial
terms. Pi and elementary functions use existing or explicitly derived analytic
bounds. No floating-point special-function output is an interval endpoint oracle.

The eight generated proof modules evaluate exact rational enclosures of nu,
Gamma(nu), Gamma(2-nu), four Bessel values, and the original s,q. Lean proves
that the ACTUAL input at (mu,sigma_c)=(1/5,1/10) belongs to

    46579622/100000 <= s <= 46579623/100000,
    -10956191/1000000 <= q <= -10956190/1000000.

`qsi_actual_hankel_fixed_time` inhabits the existing six-field certificate for
the SAME canonical Hankel diffusion. Neither signed normalization nor box
membership is a hypothesis. `qsi_actual_hankel_clock_orderings` proves

    N_acc(n=1) <= 1/10 < T_G < 3/10 <= N_acc(n=10)

for the original physical normalization, M=15 and eta=1/1000. The auxiliary
rational chart point from v19 is not substituted for the manuscript point.
The actual input interval flag is now true within this precise scope. This does
not certify every approximate onset, probe value or figure in the paper.

## Newly completed physical open neighborhood

`HankelContinuity` proves joint order/argument continuity using an explicit
locally uniform summable majorant for the canonical series. It does not infer
uniformity from pointwise convergence and compactness.
`HankelPhysicalParameters` maps the ORIGINAL physical (mu,sigma_c) variables to
the canonical moments, and proves that all three boundary-chart entries equal
the original field/cross/momentum quantities. The chart 0<mu<1/2, 0<sigma_c<1
avoids integer order; the benchmark is strictly inside it.

`SourceParameterContinuity` derives actual finite-noise continuity from the
proved Lyapunov identity and derives continuity of the fixed-time source witness,
upper bound and coherent lower bound. `HankelOpenRegions` constructs a nonempty
open neighborhood of the actual benchmark where both clock orders persist.
Only strict fixed-time margins are used; continuity of N_acc itself is not assumed.
The independent specification is in the original physical variables and uses
canonical field and momentum amplitudes, not free diffusion coordinates.

## Newly completed general cross resolvent

`CrossResolvent` proves det(A+lambda I)>0 from mu>0,lambda<=0, the explicit
inverse, the oriented matrix-exponential integral and its commuting scalar shift.
`CrossProtocolResolvent` specializes to all three existing protocols and proves

    I_p(N) = mu*Y_QQ(N) + Y_p(N) - 2 J_p(N),
    J_p(N) = sqrt(mu)*e_q^T*(A+lambda_p I)^(-1)
             *(exp(N*(A+lambda_p I))-I)*D*c_p.

The left side is the EXISTING actual shared-noise error integral. D is not
assumed to commute with the drift. The scalar variance uses the same D and c_p;
the inverse sign, factor sqrt(mu) and multiplication order match the manuscript.
The deterministic oriented integral identities hold for real N; physical CP
and probabilistic applications retain N>=0.

## Current remaining manuscript obligations

1. Actual infinite-dimensional bosonic states, Gaussian POVMs and normal CPTP
   channels, including rank-zero/rank-one cases; arbitrary-reference separability
   with the correct trace-norm closure; TMSV partial transpose, trace norm and
   logarithmic negativity. Only after this bridge may T_G be identified with
   operator-level N_EB. The full proposition as written is not semantically closed.
2. The original locally-L1/locally absolutely continuous Theorem2 generality,
   almost-everywhere identities, compact-parameter uniform estimates and sharper
   independent oscillatory tails. The new local Hankel majorant does not prove
   these unrelated global UV claims.
3. Preparation-dependent retained-BD-environment noise periodicity for the same
   global propagator, without replacing varying entropy marginals by a fixed state.
4. Finite-turn action, canonical/geometric derivation, smooth completion and jets;
   validated actual ODE solutions, roots/counts, purity and numerical figure data.
5. The original quoted approximate onset values and the particular probe error
   at T_G, TMSV/negativity values and all figure assertions. The fixed-time Hankel
   ordering witness is certified, but is not a substitute for these values.
6. A canonical integer-order Hankel extension for the full physical mass range,
   and the source general all-points persistence statement beyond the proved
   nonempty neighborhood. The noninteger local chart is explicitly not global.

The completed actual Hankel input, its physical open neighborhood, general
cross resolvent, Bures and finite-J probability layers are NOT on this pending list.
The operator-qualified source proposition/corollary remain scoped as algebraic
cores rather than promoted to full semantic closure.

## Verification and Actions cost

`Paper/ReviewV20Spec` independently checks the literal original amplitude,
actual input intervals, same-diffusion fixed-time certificate, source clocks,
physical open neighborhood and original three-protocol resolvent. Every new
public result is in the fixed axiom manifest and all modules reach the root.
Only propext, Classical.choice and Quot.sound are allowed. The generator checker
reproduces all eight Hankel proof sources; six negative integrity guards join
the existing claim guards. Integrity tests do not replace the Lean proof.

The QSI threshold definitions/proofs have moved out of `Paper.ConcreteCompletion`;
the boundary-source bridge has moved out of the Bures-dependent source wrapper.
Both moves preserve old names and proof statements. Rational scalar bounds are
separated and finite Gamma sums are split into 32-term lemmas. Large arithmetic
searches use only their needed premises. No verification gate or old target is removed.

The pre-push source fingerprints and local new-target evidence are under
`verification/review-v20-release/`. The exact-head hosted CI on PR#3 independently
checks the whole library and all 979 targets. An old successful run is not evidence
for a new commit; actual runtime must be read from the new run rather than inferred
from the refactor. The hosted workflow retains one Ubuntu job, its distribution
cache, concurrency cancellation and the original20-minute timeout. A proposed
30-minute ceiling was rejected by the GitHub OAuth workflow-scope restriction;
that change was reverted before publication. The published workflow is unchanged.
The rejected push launched no Actions run. Billing is not accessed.

# Formalization status — Review v22

**Full-paper formalization is not complete.** This file is the current scope
record. Historical v21 text is archived in `paper/history/`. The acceptance
matrix is `paper/REVIEW_V22_ACCEPTANCE.json` and the detailed response is
`paper/REVIEW_V22_RESPONSE.md`.

## Verified starting revision and preserved results

The actual starting revision is `875aaa1f3f9fe060c9d65dc1bd6d56a7de330c40`
on `formalize/unified-manuscript`, with successful exact-head hosted run #32,
1054 fixed axiom targets and 173 reachable project modules. The attached review
addresses the older v19 revision; its Hankel/resolvent requests are already
implemented by v20/v21 and are preserved rather than recreated.

Preserved results include the actual canonical noninteger Hankel amplitudes,
signed Wronskian -1/2, phase-free moments, actual benchmark box membership,
same-diffusion clock inequalities and physical open region; the all-protocol
cross-noise resolvent with the correct sign, sqrt(mu) and matrix order; actual
PSD/singular Bures transport and all finite-observation protocols; original
local-L1/AC global dynamics and uniqueness; and the same-global-W retained,
preparation-dependent BD entropy environment and its noise-periodicity bound.

## New literal sharp oscillatory tail

`Analysis/SharpOscillatory.lean` proves a conditional improper-integral theorem
for a complete normed target, then two integrations by parts for the literal
source complex kernel. For X>0, |omega|=2 and |beta|<=B, the integral exists and

    | integral_X^infinity exp(i omega u) u^(i beta-1) du
        + exp(i omega X) X^(i beta-1)/(i omega) |
      <= (B+1)(B+4)/(8 X^2).

This proves the negative leading boundary sign and a single explicit
inverse-square remainder constant for both signs and all bounded orders.
The complex-power expression is proved equal to its phase/rational-factor
representation only on the positive domain. Its integral is NOT defined to
equal the desired answer. The oscillatory 1/u kernel is not assumed absolutely
integrable at infinity. The integrable remainder and endpoint limit are proved.
`PaperSpecV22.OriginalSharpOscillatoryTail` independently spells out the source
integrand and the finite-interval-integral limit, not a proxy covariance/model.

## New uniform local-L1 state/channel theorem

`Persistent/UniformUV.lean` proves the common cutoff before choosing a family
member. Inputs are common UV and initialization envelopes tending to zero,
a common cK, local-L1 raw coefficients, an a.e. Hamiltonian identity, and a
common finite-interval integral bound on the RAW coefficient norm. For the
fixed-per-parameter one-mode environment, its determinant has a common bound.
These uniform analytic inputs are explicit; pointwise convergence plus
compactness is never used to manufacture uniform convergence.

The canonical dressed Volterra family is locally AC, normalized, symplectic
and quantitatively close to the identity, with one cutoff for the whole family.
The same tail is continued to the entire positive half-line. A separate finite
L1 propagation proof cuts off the raw coefficient, constructs its actual
Volterra solution and uses AC initial-value uniqueness to derive

    norm(W(x)) <= exp(M) norm(W(b))

from integral_[l,b] norm(rawGenerator) <= M. The propagator norm bound is a
CONCLUSION, not an independently assumed bound on W. In particular a common
2 exp(M) bound propagates the normalized tail to any positive compact interval.

The state theorem derives the original raw-frame covariance bound. The channel
theorem derives the original response and noise-determinant periodic bounds.
It applies to ANY given globally normalized solution and identifies it with
the canonical auxiliary solution by the proved L1 normalization uniqueness.
Thus the state and channel theorems are not merely about separately chosen W's.
`PaperSpecV22.originalUniformStateChannel_checked` constructs one W family,
then proves both inequalities with a common preparation cutoff and common
constants for every parameter and final time in a positive compact interval.
It additionally supplies the epsilon/common-cutoff uniform convergence statement.

This closes the abstract common-envelope uniformity and independent sharp-tail
obligations. It does NOT automatically construct common analytic envelopes for
every concrete physical parameter family, assert uniform retained-environment
variation from its pointwise proof, or identify every MS matrix entry with a
finite sum of the displayed complex kernels. Those instantiations remain
separate from the proved uniform analytic theorem.

## Current remaining manuscript obligations

1. Actual infinite-dimensional bosonic states, Gaussian POVMs, normal CPTP
   maps, arbitrary-reference trace-norm-closed separability, and the actual
   TMSV partial transpose/trace norm/negativity semantics. Only after that
   bridge can the Gaussian matrix threshold T_G be identified with N_EB.
2. Concrete compact-family discharge of the common analytic envelopes and
   finite raw L1 bounds where claimed, explicit entrywise source reduction to
   the sharp oscillatory kernels, and a uniform upgrade for the actual varying
   retained BD environment. The abstract uniform theorem is no longer pending.
3. Integer-order Hankel continuation across the entire original mass range;
   the already verified local noninteger physical benchmark is retained.
4. Finite-turn covariant action, metric/connection/Hessian, turn/entropy mass,
   smooth completion preserving jets, and their full dynamical identities.
5. Validated actual ODE trajectories and every source numerical/figure claim,
   including root counts and uniqueness, full-interval purity, quoted onset,
   probe and negativity values. Existing benchmark inequalities do not certify
   all plotted or quoted numbers.

## Verification and cost boundary

There are two new production modules and one independent specification module,
with 36 new named theorems/lemmas. All 1054 baseline audit targets are retained;
the fixed manifest now has 1090. The graph contains 176 project modules. Nine
new regression guards join the 42 existing tests, preserving source, baseline,
coefficient regularity, signed remainder and common-quantifier-order checks.
These guards supplement, rather than replace, the Lean kernel and specifications.

Exact local release results, input fingerprints and raw logs are recorded in
`verification/review-v22-release/RESULT.json` and its adjacent logs. A result is
valid only when all checks succeeded and the source-input fingerprints did not
change. Editor checks and inherited successful CI are not final-release evidence.
All proofs retain the allowlist propext, Classical.choice and Quot.sound only.

The canonical manuscript remains
`1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`;
the requested Drive snapshot remains
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
Bibliography, Lean and mathlib pins are unchanged. Build counts are not paper
completion percentages, and cache reuse is not a source rebuild of mathlib.

The v21 workflow is unchanged: ordinary pushes do not run CI; one Ubuntu job,
project-only build cache, exact-head checkout, all verification gates,
concurrency cancellation and a 30-minute upper bound. The release is batched
into one proof/evidence push after local checks, with at most one new hosted
integration request. Actual run outcome and billing are not inferred from
configuration; exact-head hosted status is recorded separately on the PR.

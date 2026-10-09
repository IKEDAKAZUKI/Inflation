# Formalization status — Review v19

This is an in-progress formalization of the whole manuscript, not a claim that
all its theorems, operator interpretations and numerical results are proved.
This file is the **current** scope record. Superseded remaining-work lists are
preserved only in `paper/history/FORMALIZATION_STATUS_through_v18.md`.
The 16 current review conditions are tracked in `paper/REVIEW_V19_ACCEPTANCE.json`.

## Exact source identity

Both manuscript snapshots and the bibliography remain unchanged. The canonical
source is `paper/manuscript/main.tex`, SHA256 1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521.
The requested Drive source is `paper/versions/drive-20260910-manuscript.tex`,
SHA256 9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd. `paper/SOURCE_VERSIONS.json` records editorial label
correspondence, not a theorem asserting mathematical equivalence of versions.
The equation registry retains all 179 canonical equation labels. Registry and
axiom-target counts are not completion percentages.

## Established MS/BD and Gaussian matrix foundation

Existing results are preserved: the concrete constant-turn MS interaction
kernel and conditional oscillatory primitive; independently specified
positive-frequency boundary modes; existence/uniqueness and gluing of the same
Hamiltonian fundamental matrix on the positive half-line; actual covariance
transport and the retained mixed-environment physicality; and different
preparation-subsequence response determinants with the same BD covariance limit.
The source mass convention remains massRatio^2+r^2. The singular endpoint x=0
is not silently assigned an analytic continuation.

The QSI response is the actual matrix exponential. Its integrated noise,
Lyapunov identity, stationary limit and finite-time matrix CP are derived. The
Gaussian witness has a unique positive zero T_G and is nonpositive exactly at
and after T_G. These matrix criteria are not yet operator-level all-reference
EB statements.

## Previously completed slow-protocol probability bridge

Review v18 already constructed the exact and slow one/two-time Gaussian laws
with their source cross covariance, a genuine shared-noise coupling, energy-set
bounds and the continuous-window supremum. It proved the source upper-certified
ENNReal infimum clock, retaining infinity for an empty admissible set. It did
not replace that clock by the optimal true-error onset. Those results remain
proved and are not listed again as missing.

## New exact transport identities

`GaussianMoments`, `GaussianReplacement` and `CrossCovariance` prove that every
coupling of PSD Gaussian marginals in arbitrary nonempty finite dimension can
be replaced by an actual Gaussian coupling with the same full covariance and
quadratic transport cost. Both directions of the feasible block-covariance
construction are proved, yielding an equality of genuine all-coupling infima.
Gaussian optimality is not assumed.

`GaussianRealWasserstein` proves the exact scalar formula, including zero
variances. `BuresMatrix2` proves the source 2x2 trace optimization, its attained
supremum, and the PSD square-root trace identity. A finite Gram-factor and polar
rotation proof handles rank zero and rank one directly, without invertibility
or fictitious equality of regularized marginals. `GaussianBures` proves the
source Bures identity for the genuine infimum over all probability couplings.
The square root is applied to sqrt(D)*C*sqrt(D), never to a generally
nonsymmetric product C*D. General-dimension trace optimization is not claimed;
the Gaussian replacement and covariance reduction are general finite-dimensional.
`SourceBridgesV19` applies the exact 2x2 Bures formula to the original QSI laws.

`DiagonalTransport` proves W2Sq(diag#mu,diag#nu)=2*W2Sq(mu,nu) for all scalar
measures, including infinite costs. `CoincidentSource` identifies the actual
source measures at u=v and proves the normalized D2(u,u)=D1(u) equality.

## New all-finite-time and three-protocol results

`ObservationEnergy` proves the literal Euclidean operator-norm input bound.
The Frobenius/row-sum bound is a subsequent inequality, not its definition.
`CausalKernel` handles observation cutoffs through measurable indicators and
finite-interval Bochner integrability. It does not assume the truncated kernels
are continuous across their cutoff. Every cross covariance integrates the same
noise history up to the earlier observation time.

`FiniteObservation` and `FiniteProtocols` construct the shared 2J-dimensional
Gaussian and exact/reduced marginal laws for the source leading, matched and
slow parameters for every finite J>=1. Coordinate selection may delete, reorder
or repeat observations. Extending the noise horizon past all observations does
not change their joint law. The genuine spectral-norm transport certificate is
proved before its separate row-norm relaxation. Norm equality is derived only
for the actual slow rank-one response.

`FiniteSourceCompatibility` proves that the slow two-time member is exactly the
previously verified original source law, including zero separation.
`FiniteAccuracy` derives the continuous-window sqrt(J*V_infinity) supremum bound
with the physical stationary normalization. No path-space convergence is claimed
or added as a manuscript completion requirement.

## New boundary-preserving finite certificates — exact remaining boundary

`BoundaryDiffusion` proves the normalized two-parameter chart, determinant 9/4,
rank-one microscopic CP factorization, and exact identification with the given
shell amplitudes **under their signed Wronskian**. It also proves why lowering
one independently boxed diffusion entry crosses outside the CP boundary.

`RationalCertificates` and generated `BoundaryBenchmark` prove analytic
exponential/rational enclosures by finite rational calculations and an explicit
Taylor remainder. On

    46579622/100000 <= s <= 46579623/100000,
    -10956191/1000000 <= q <= -10956190/1000000,

all six fields of the existing `QSIReviewFixedTimeBounds` are constructed:
microscopic CP, decreasing coefficients and the four fixed-time inequalities.
The old ordering theorem then gives Nacc(1)<=0.1<T_G<0.3<=Nacc(10) for this
normalized chart box. A named **auxiliary rational chart point** proves that
the box certificate is non-vacuous. It is not named or used as the actual
Hankel point of the manuscript.

**The signed Wronskian and membership of the actual Hankel amplitudes at
(mu,sigma_c)=(1/5,1/10) in this box are still unproved.** Therefore the actual
source benchmark remains uncertified. The downstream four inequalities are
proved for the box; this does not certify the missing special-function inputs.
No decimal diagnostic is used as a Lean proof or an imported numerical axiom.

## Current remaining manuscript obligations — single authoritative list

1. Construct/identify the actual Hankel amplitudes, prove the signed Wronskian,
   and rigorously enclose their s,q values. Connect that point and continuity on
   the original physical (mu,sigma_c) parameter domain to nonempty open regions.
2. Complete the actual bosonic-state, POVM, normal-channel, all-reference
   separability and TMSV partial-transpose/trace-norm/negativity interpretations.
   Only then identify T_G with the operator-level N_EB.
3. Recover the original locally-L1/absolutely-continuous UV scope, uniform
   compact-parameter estimates, the sharper independent oscillatory tail and
   the actual retained-environment variable-noise periodicity.
4. Complete the finite-turn action/metric/smooth-jet derivations and validated
   actual ODE, purity, root, negativity and figure certificates.
5. Certify the original quoted numerical values and figure assertions. The
   source resolvent closed form for the general coupling cross term remains
   distinct from the now-proved shared-noise integral and finite-law bounds.

The existing matrix results do not substitute for missing operator existence
or separability theorems. The exact Bures identity does not by itself certify
its numerical input covariances. None of the obligations above is deleted.

## Verification and cost policy

Every production module must be reachable from `Mukanov`. New public results
and the two new Gaussian-instance proofs join the fixed axiom manifest, together
with independent source-facing specifications in `Paper/ReviewV19Spec.lean`.
Only propext, Classical.choice and Quot.sound are allowed. Proof-escape rejection,
source provenance, deterministic certificate regeneration and negative guard
tests remain separate gates.

Local new-target kernel checks and immutable fingerprints are recorded in
`verification/review-v19-release/LOCAL_PREFLIGHT.json`. That record is not a
substitute for a full-library build or the full-manifest audit. The exact-head
hosted run on PR #3 provides the independent integration result. The hosted
workflow is unchanged: no ordinary push/synchronize jobs, a single Ubuntu job,
pinned mathlib distribution cache, concurrency cancellation and a 20-minute cap.
Account billing has not been accessed.

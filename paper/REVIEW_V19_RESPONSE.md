# Response to review v13 — release v19

## Preserved baseline and completion boundary

The base is `3ff0d9256653e38bd59fb39e7f81cf26ee513b09`, whose successful
exact-head run #29 verified the v18 library and 686 audit targets. The completed
slow actual-dynamics/probability/accuracy bridge is retained, not reclassified as
unfinished. Both manuscript snapshots, references, Lean/mathlib pins and hosted
workflow are unchanged.

The present update has 18 new QSI modules, one independent specification module,
153 new theorems/lemmas and two named Gaussian-instance proofs. The fixed audit
now contains 841 targets. This is not a percentage of paper completion.
Full-paper completion and actual Hankel benchmark certification remain false.

## Genuine Gaussian replacement and exact Bures identity

The scalar identity is proved for zero as well as positive variances by an
arbitrary-coupling Cauchy--Schwarz lower bound and a shared Gaussian upper bound.
The transport object stays the ENNReal infimum over every actual probability
coupling. Finite second moments justify passage to its real value.

For arbitrary nonempty finite dimension, `GaussianReplacement` computes the
full first two moments of an arbitrary coupling, proves covariance PSD, builds
an actual joint Gaussian with those moments, proves the requested marginal
maps and proves identical quadratic cost. `CrossCovariance` proves the converse
construction for every feasible block covariance. Thus the genuine infimum is
exactly the finite covariance optimization; Gaussian optimality is not assumed.

The source 2x2 optimization is solved completely in `BuresMatrix2`. A four-row
Gram factor of the feasible block gives determinant and trace bounds by finite
sum-of-squares identities. A two-dimensional polar rotation attains the upper
value. Rank zero and rank one are handled directly. No invertibility premise
is added to the final statement, and no regularized distribution is equated
with an original marginal.

The attained optimum is

    sqrt(trace(C D) + 2 sqrt(det C det D))
      = trace(sqrt(sqrt(D) C sqrt(D))).

`GaussianBures` returns the original Bures formula as an equality theorem for
the genuine transport infimum and supplies an actual optimal Gaussian coupling.
The square root is never applied to the generally nonsymmetric product C D.
`SourceBridgesV19` applies it to the previously verified source bivariate laws.
The general-dimension replacement and reduction are proved; the matrix trace
optimization outside the source bivariate dimension is not claimed.

## Coincident observations and finite families

`DiagonalTransport` proves the factor-two identity for all scalar laws with
possibly infinite costs. `CoincidentSource` proves equality of the actual QSI
measures at u=v with diagonal pushforwards, then proves D2(u,u)=D1(u) using the
original sqrt(2 V) and sqrt(V) normalizations.

`ObservationEnergy` establishes the literal Euclidean operator-norm input bound
using a PSD Gram factor. Its row/Frobenius relaxation is a separate theorem.
`CausalKernel` includes the observation indicators and proves measurability and
finite-interval Bochner integrability despite their cutoff discontinuities.
Its cross covariance integrates the shared history up to the earlier observation.
No false continuity hypothesis on a truncated kernel is used.

`FiniteProtocols` instantiates all three source rates, initial responses and
noise projections. For every finite J>=1 it constructs one shared 2J-dimensional
Gaussian and its exact/reduced marginals, and proves

    W2^2 <= (2 n+1) ||Delta M^(J)||_op^2 + sum_j I_p(t_j).

Coordinate selectors may delete, permute or repeat times. The horizon can be
extended beyond all observations without changing the law. The slow two-time
specialization is proved equal to the previously verified original source law.
The operator norm equals the row-square sum only after proving the actual slow
rank-one specialization; that equality is not generalized to leading/matched.

`FiniteAccuracy` completes the finite-J continuous-window sqrt(J V_infinity)
supremum estimate, including the physical stationary normalization supplied by
microscopic CP. Path-space convergence is neither claimed nor added as a new
completion requirement. The source's general resolvent expression for the
cross term J_p remains distinct from the now-proved shared-noise integral.

## Boundary-preserving certification and the actual Hankel gap

`BoundaryDiffusion` proves the exact normalized D(s,q) chart, determinant 9/4,
rank-one microscopic CP factorization and equality with the supplied original
amplitudes under their signed Wronskian. It also proves the independent-box CP
obstruction by lowering one diagonal entry. This is not merely a numerical
observation or a replacement of the physical diffusion by a nearby matrix.

`BoundaryBenchmark` is generated with exact rational endpoints and explicit
analytic Taylor remainders. Lean checks every interval operation. On

    46579622/100000 <= s <= 46579623/100000,
    -10956191/1000000 <= q <= -10956190/1000000,

it proves positive stationary variance, decreasing slow coefficients and all
four requested fixed-time bounds. `qsiBoundaryFixedTimeBounds` constructs the
old structure, and the existing clock theorem gives

    N_acc(1) <= 1/10 < T_G < 3/10 <= N_acc(10)

throughout that chart box. An explicitly auxiliary rational chart point proves
the certificate is non-vacuous. It is not labeled as the original Hankel point.

The remaining actual-benchmark hypotheses are precisely: the signed Wronskian
for the original Hankel amplitudes, and rigorous membership of their two
moments s,q in the displayed box at (mu,sigma_c)=(1/5,1/10). Those special-function
claims are not proved in this release. Therefore the actual manuscript numerical
witness remains uncertified, even though its entire downstream analytic/rational
certificate is now proved. The Gaussian zero T_G is also not yet identified with
all-reference operator entanglement breaking.

## Audit and document changes

All new results are reachable from the library root and included in the fixed
axiom manifest. Independent `Paper/ReviewV19Spec` contracts check the source
scope, including singular covariances, actual laws and explicitly conditional
Hankel inputs. Local kernel checks and hashes are distinct from the exact-head
hosted full-library check. No new axiom or trusted numerical oracle is added.

A deterministic generator-source equality check and five negative integrity
tests are integrated into the existing claim checks without editing the workflow.
The current remaining-work list is consolidated in `FORMALIZATION_STATUS.md`;
the old mixed historical lists are preserved in `paper/history/`.

The remaining operator/TMSV, original L1/AC and uniform/sharp UV, retained-noise
periodicity, finite-turn geometry/jets and validated source numerical/figure
claims remain recorded. Existing MS/BD and v18 probability theorems are preserved.
The work is batched before push; the hosted verification is one exact-head run
rather than repeated paid CI debugging. Actual account billing is not accessed.

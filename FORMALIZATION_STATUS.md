# Formalization status

## Canonical source and completion boundary

The original aligned manuscript remains unchanged at `paper/manuscript/main.tex`,
SHA-256 `1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`.
The aligned-179 and submission-164 snapshots are retained separately.
This repository is an **in-progress formalization**, not a proof of every paper
claim. A green build and the smoke marker do not establish mathematical completeness.

## Gaussian matrix results

The CP matrix reduction, full TMSV output/PPT/determinant chain, correlated versus
product-replacement covariance formulas, and mixed-environment polynomial
certificates from the previous release are preserved.

Review v7 adds the two actual positive-semidefinite matrix inequalities for the
measure-and-prepare noise split. `MeasurePrepareMatrices` proves them from the
actual CP matrix and Gaussian EB scalar threshold, including singular X. No
inverse of X is used. Independent specifications and fixed axiom targets cover
both final inequalities.

The exact-purity environmental bound is now proved in the Euclidean operator
norm: the excess symplectic eigenvalue above 1/2 is bounded by the square of the
joint covariance's deviation from vacuum. The proof includes the determinant
identity, one-mode uncertainty lower bound, determinant norm bound and block
compression estimate. Its inverse-square corollary explicitly requires exact
purity and a supplied inverse-linear covariance bound; it does not construct BD.

**Still open:** actual bosonic states, Gaussian POVMs, normal channels, arbitrary
reference systems, trace-norm-closed separability and the state-level
partial-transpose/log-negativity bridge. Rank-one zero measurement noise must
be realized by a sharp quadrature measurement, not a zero-covariance bosonic
state. Theorem 1 is not marked complete by its matrix criterion.

## Constructed Volterra solution and fundamental matrix

`VolterraScalar` derives the exact variable-tail power integral by absolute
continuity and almost-everywhere differentiation of an L1 primitive.
`VolterraSeries` uses it to bound ordered, noncommutative iterates by
`Lambda(x)^n/n!` and constructs their convergent sum in the complete space of
bounded continuous matrix functions. No small-total-mass assumption is used.

`VolterraConstruction` proves existence, uniqueness in that function space,
normalization at infinity and the sharp `exp(Lambda(x))-1` bound. Zero extension
constructs the solution on any requested integrable half-line. The ODE is derived
on its interior when the coefficient is continuous there.
`VolterraHalfLineUnique` compares solutions that satisfy the equation only on
the physical half-line; their values below its endpoint are irrelevant.

`NearIdentityDressing` derives the ordered transformed generator, its inverse
bound, norm domination and integrated manuscript estimate. `DressedFundamental`
constructs F=(I-P)Z, proves its ODE and normalization, then derives symplecticity
from the Hamiltonian identity. `DressedEstimates` derives F's quantitative tail
from the constructed series. The identity `||F^-1-I||_2=||F-I||_2` and both
nonlinear and manuscript-linear covariance error estimates are proved separately.

`UVConstruction` connects these results to the existing UVKernelData.P, the actual
conditional oscillatory primitive. It derives integrability of the rotated
remainder and transformed generator and constructs a normalized symplectic F on
a sufficiently far physical half-line. Its inputs include measurable/continuous
kernel conditions and the Hamiltonian identity, but no free F, propagator,
limiting covariance or desired conclusion. The small-primitive condition is
shown to hold eventually from UVHypotheses.

`FundamentalEvolution` identifies any classical solution of the same Hamiltonian
initial-value problem with F(x)F(y)^(-1), on the domain where F is constructed.
Initial-value normalization and uniqueness are conclusions, not flow fields.
`ConstructedCovariance` defines the candidate (1/2) W W^T and derives its real
positivity, complex uncertainty condition and exact purity from symplecticity.
It also proves exact covariance transport by the constructed flow. This is a
covariance theorem, not an independently characterized BD or bosonic-state theorem.

`UVPhysicalConstruction` combines the kernel-to-F construction, initial-value
uniqueness, covariance uncertainty and purity, and exact surface transport in one
existence theorem. Its hypotheses contain no supplied F or covariance.

**Still open for Theorem 2:** continuation to earlier fixed final times;
verification that the manuscript's concrete coefficients and rotations match
all construction hypotheses; uniformity in compact parameter sets; assembly of
the final state/channel-invariant estimates for the physical family. The classical derivative
and symplectic proofs currently require continuous kernels; the general
locally-integrable, absolutely-continuous version is not claimed. The improper
Volterra equation for the undressed oscillatory coefficient is not confused
with the integrable transformed equation proved here.

The full `UVStateChannelConclusion` remains a target, not a completed theorem.
The general construction does not prove the concrete MS kernel conditions,
independent positive-frequency BD identification, exact preparation consistency
or actual distinct response-subsequence limits for Theorem 3.

## QSI and finite turn

`qsiXMatrix_det` now derives det(qsiXMatrix mu N)=exp(-3N) from the actual matrix
exponential, for all real mu and N, including repeated-eigenvalue cases. It does
not appeal to the separately defined scalar qsiResponseDet.

**Still open in QSI:** the actual noise-semigroup law and CP integral; positivity
and attraction of the stationary covariance; Hankel/Wronskian-derived diffusion;
genuine joint Gaussian laws and Wasserstein couplings; admissible lower-bound
witnesses for opposite orderings. Failure of a discrepancy upper bound is not a
lower bound on the true discrepancy.

**Still open in finite turn:** geometric/action derivations, preservation of
jets under global completion, validated ODE interval certificates, and the
paper's numerical values and revival statements. Mixed environment determinant
enclosures remain required; a retained marginal is not replaced by pure vacuum.

## Release verification and Actions budget

All project modules must be reachable from the root. The independent v7 specs
cover both PSD inequalities, the exact inverse-error identity, constructed
Volterra theorem, pure-environment bound, covariance estimate and actual QSI
determinant. The fixed axiom audit includes every public theorem and lemma in
the new modules, with the existing targets preserved. ConstructionSpec independently
fixes initial-value identification, covariance uncertainty and surface consistency. Allowed axioms remain
only propext, Classical.choice and Quot.sound.

The fail-closed source, import, manuscript, claim and axiom guards are retained.
The canonical manuscript bytes are unchanged. Verification records fingerprint
the exact tested source inputs and distinguish build success from completion.
Expensive Actions remain manual/ready-for-review only, with exact-head checkout,
cache reuse, cancellation of superseded jobs and a 20-minute timeout. No push or
synchronize build loop is introduced. Local proof repair precedes remote CI.

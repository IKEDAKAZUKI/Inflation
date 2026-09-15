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

## Review-v8 physical-frame and positive-scale state assembly

`UVCompletion` binds normalization, ODE, symplecticity and the linear forward
and inverse error bounds to the same explicit `dressedFundamental`. The constant
is `1 + (3/2) exp(1) (2 cK + 3)`, independent of preparation scale. The two
admissible-cutoff constructions agree on their common half-line.

`RawGauge` constructs the moving-frame propagator and the rotated initialization
error, proves the exact covariance identity, and substitutes into the existing
linear covariance estimate. Orthogonality is used for norms and the vacuum;
symplecticity is separately required for the uncertainty condition.

The actual free rotation with generator `-omega4` and the actual beam-splitter
rotation are differentiated in `UVCompletion`. The phase derivative and UV
coefficient decomposition then give `U' = Graw U - U Krot`. The physical-frame
fundamental matrix is `W = U F`, and its covariance is `(1/2) W W^T`, not the
fully dressed `(1/2) F F^T`. The reconstructed raw coefficient equals an original
coefficient once the manuscript interaction-picture identity is supplied.
This last identity is not yet discharged for the concrete MS coefficients.

Finite propagation is constructed by extending a continuous coefficient from
a compact interval using a clamp and a continuous compact-support plateau,
then applying the existing Volterra construction. The proof glues this evolution
to the tail using uniqueness on an open overlap. Differentiability at the join
is proved by local equality; it is not assumed. No global invertibility or
smallness of `I-P` is imposed outside the admissible tail.

`UVPositiveScale` combines this continuation with the canonical tail and the
physical-frame state estimate. For EVERY positive fixed final scale, it
constructs a symplectic raw solution, a covariance satisfying the uncertainty
condition, and the quantitative state convergence bound for the actual
propagator built from that solution. Raw extensions with the same tail agree
throughout their common physical domain.

**Scope of this result:** continuous/Hamiltonian raw coefficients on the positive
half-line and the stated UV kernel hypotheses remain explicit inputs. They are
coefficient conditions, not supplied solutions, propagators, limit covariances
or desired error conclusions. This is the state side of the general theorem,
not the complete paper theorem. The locally-integrable/absolutely-continuous
version, concrete MS hypothesis discharge, uniformity in parameter sets,
independent positive-frequency BD identification, and actual distinct response
subsequence limits in Theorem 3 remain open.

`OneEnvironmentContinuity` derives error bounds for the actual noise determinants
and amplitudes of two symplectic dilation matrices with the SAME fixed PSD
one-mode environment. The amplitude estimate includes rank-change strata.
The preceding v8 noise-continuity lemma is now used by the actual phase-periodic
construction described below, without changing the fixed environment.

## Review-v9 continuous state/channel theorem

`ChannelPeriodicity` derives the one-period phase difference from the actual
`theta` integral and the turn-tail bound. Its inverse beam-splitter rotation
estimate has constant 1/2. The sharp 2-by-2 determinant estimate follows from
the symplectic determinant identity and includes singular matrices.
The local free preparation rotation preserves the system determinant; no
antiperiodicity of the raw propagator or invariance of anisotropic noise
matrices is assumed.

`UVStateChannelCompletion` compares Q = S U0, preserving every product order.
The response bound has Ctau = 8 C0 ||W(x)||^2, and the combined response/noise
bound has Cchannel = Ctau [1 + 2 det(VE) (1 + 4 ||W(x)||^2)].
`uv_continuous_state_channel` constructs the SAME canonical F and raw extension
W for the state and channel estimates, then returns the original
`UVStateChannelConclusion` for explicitly constructed propagator data.
General initialization errors, a common sufficiently large threshold,
covariance convergence, arbitrary-input uncertainty transport and the
rank-uniform one-environment noise-amplitude bound are included.

This completes the stated continuous/Hamiltonian-coefficient covariance and
invariant variant, NOT the original locally-integrable generality or the
entire manuscript. Concrete MS kernel hypotheses, parameter-uniform bounds,
independent BD identification, actual distinct response subsequence limits,
and operator-level quantum-state/channel semantics remain separate.

## QSI and finite turn

`qsiXMatrix_det` now derives det(qsiXMatrix mu N)=exp(-3N) from the actual matrix
exponential, for all real mu and N, including repeated-eigenvalue cases. It does
not appeal to the separately defined scalar qsiResponseDet.

`NoiseComposition` proves the exact composition law for the existing entrywise
noise integral by finite-interval splitting and a change of variables. It also
identifies that entrywise expression with the matrix-valued Bochner integral.
The oriented-integral composition law is valid at all real times; this does not
assert CP for negative time.

`NoiseCP` proves that the actual finite-time Gaussian CP matrix equals the
Bochner integral of X(s) [D + (3i/2) Omega] X(s)^*. Complexification is a
continuous real-linear map, and positivity is transported through the integral.
For N >= 0, microscopic diffusion-defect PSD therefore gives actual matrix CP.
This is not a finite-time CP assumption packaged as a theorem. No Hamiltonian
finite-propagation lemma is used for the dissipative drift. The microscopic
Hankel/Wronskian diffusion construction is still not supplied by this result.

**Still open in QSI:** the microscopic-diffusion application and operator-level
channel semantics; positivity and attraction of the stationary covariance; Hankel/Wronskian-derived diffusion;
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
mathlib cache retrieval, cancellation of superseded jobs and a 20-minute timeout.
The oversized whole-.lake GitHub cache is disabled after the observed disk-full
save failure. No cache-only rerun is requested. No push or
synchronize build loop is introduced. Local proof repair precedes remote CI.
`ReviewV8Spec` independently fixes cutoff independence, the actual frame
identity, finite continuation, positive-scale vacuum convergence and actual
one-environment noise continuity. Every new public proof is in the fixed audit.

The v9 independent specifications cover the sharp determinant estimate, actual
phase integral, local free-rotation invariant, same-solution/common-threshold
state-channel theorem with general initialization, uncertainty transport,
actual QSI noise composition and nonnegative-time microscopic-to-finite CP.

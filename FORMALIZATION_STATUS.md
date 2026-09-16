# Formalization status

## Source identity and completion boundary

This is an in-progress formalization, not a proof of every manuscript claim.
A successful build, a registered label, and a theorem count are not completion percentages.

The canonical aligned manuscript remains byte-for-byte unchanged at
`paper/manuscript/main.tex`, SHA-256
`1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`.
The source requested on September 15 is preserved independently at
`paper/versions/drive-20260910-manuscript.tex`, SHA-256
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
`paper/SOURCE_VERSIONS.json` tracks all 182 requested-source labels against the
219 canonical labels, including six renamed or reorganized labels.
This correspondence is an editorial audit, not a claim of proof equivalence.
The canonical source still has 179 equation labels.

## Concrete Mukhanov-Sasaki construction

`MS/InteractionKernel`, `OscillatoryPrimitive`, `OscillatoryTail`, `UVInstance`,
`UVHypotheses`, and `KernelRegularity` derive the actual constant-turn kernel,
its conditional improper primitive, and every UV hypothesis from model parameters.
The oscillatory coefficient is not assumed absolutely integrable at infinity.
The primitive has the sign `P(X) = -Q(X) - integral_X^infinity E`.
The explicit majorants are `Cp/x`, `Cr/x`, and `Cp*Ck/x^2`; they are not redefinitions
of the manuscript's supremum tails. The physical mass uses `m2 = massRatio^2 + r^2`.

`MS/ModelConstruction` constructs the same canonical F and restored W from these
parameters. It derives normalization, the dressed and raw differential equations,
symplecticity, inverse bounds, and exact covariance transport on the constructed tail.

## Independent boundary modes and the nonconvergence theorem

`MS/PositiveFrequency` defines a boundary problem without F or a covariance in its
specification. Realification uses mode-first columns `sqrt(2) Re(M)` and
`-sqrt(2) Im(M)`. Reconstruction and real fundamental-matrix uniqueness identify
any boundary solution, while a separate existence theorem prevents vacuity.
`PositiveFrequencyCovariance` derives normalization and the covariance identity.
`ModelBoundary` proves the raw complex mode equation for the same concrete MS flow.
`BDTail` derives the fixed-parameter inverse-scale raw covariance error.

`ms_two_subsequences_independent_bd` constructs a finite final scale for every
nonzero constant turn and finite real mass coefficient. Two explicit preparation
sequences have different response determinants and the same covariance limit,
identified against any independent boundary solution. Only determinant limits
are asserted: the raw response matrix need not converge because of alternating signs.

This closes the concrete covariance/determinant formulation of Theorem 3 on the
constructed tail. It does not construct normal bosonic channels or separability
with arbitrary reference systems. The full BD proposition and Theorem 2 remain
partially open: the original locally
integrable/absolutely continuous generality and compact-parameter uniformity
are not relabeled as complete by the tail-domain result.

## Concrete positive-scale completion and raw boundary specification

`Paper/ConcreteCompletion` connects the concrete MS parameters to the existing
finite continuation theorem at every positive final scale. It constructs one W
for state convergence, quantitative channel invariants, and the Gaussian CP
matrix condition with the same fixed physical mixed environment.

`RawPositiveFrequencyBoundary` contains only the raw MS mode equation and its
positive-frequency limit in the actual free/beam-splitter frame. It contains no
canonical F, W, or prescribed covariance. Existence is constructed separately.
Realification proves uniqueness on the common positive domain, without assuming
equality to the canonical tail. Continuation choices agree on overlaps.

The same module derives a positive finite zero of the actual QSI Gaussian
threshold witness and eventual satisfaction of the Gaussian EB criterion from
the stationary determinant margin. Uniqueness of the zero and all-reference
bosonic-channel EB are not consequences claimed by these theorems.

## QSI dynamics

`StationaryDynamics` identifies the actual integrated noise with
`Sigma - X(N) Sigma X(N)^T` and proves the stationary determinant formula.
`Relaxation` proves decay of the actual matrix exponential and convergence of
that noise for `0 < mu < 3/2`. `StationaryPhysical` derives stationary quantum
uncertainty by taking the finite-time CP limit, rather than assuming positivity
of the algebraic Lyapunov solution. The diffusion-defect PSD assumption remains
microscopic input; no Hankel/Wronskian diffusion instance is supplied.
The paper's stationary field normalization `V_infinity = mu * Sigma_QQ` is unchanged.

Still pending are EB crossing uniqueness, microscopic diffusion,
normal-channel semantics, actual joint Gaussian laws, genuine Wasserstein
couplings and admissible reverse-ordering witnesses. Failure of an upper bound
never implies failure of the true stochastic approximation.

## Preserved constructions and remaining paper-wide obligations

The earlier Volterra-series construction, half-line uniqueness, finite-scale
continuation, common-flow state/channel estimates, fixed mixed-environment CP,
Gaussian matrix/PPT reductions, measure-and-prepare matrix inequalities, and
actual QSI noise composition/CP integral are retained without weakening.

The remaining layers are tracked in `paper/CLAIMS.yaml` and `COVERAGE.md`:
actual bosonic states, POVMs, normal channels and all-reference EB semantics;
trace-norm and log-negativity bridges; finite-turn action/metric derivations and
preservation of jets under global completion; validated ODE interval certificates
and the numerical/figure assertions; the separate leading oscillatory term with
an inverse-square remainder; and the generality/uniformity obligations above.
No numerical integration, figure certification or bosonic-state construction is
claimed by this release.

# Feedback-to-proof map, review v9

Basis: the feedback dated 20260915-024123.
SHA-256: `1cabad2b9b2791dfc1604c0b08b963ebbf8580d8bd3f6f425e9005b9ab45fc84`.
Baseline: `195d69113d916a7c9d4e66eb0b57d31c46dc140e`.

The source manuscript and bibliography remain byte-for-byte unchanged.
This map identifies statements to be checked by the release audit; verification
is recorded separately in RESULT.json and complete command logs.

| Feedback obligation | Implemented statement |
| --- | --- |
| Derive phase error from actual theta and turn tail | theta_onePeriod_error |
| Bound actual inverse beam-splitter rotations | bsRotation4_inverse_onePeriod |
| Remove local free rotation without assuming raw antiperiodicity | preparationReducedFlow_identity, preparationReducedFlow_systemDet |
| Sharp 2-by-2 determinant estimate including singular matrices | det2_difference_opNorm |
| Preserve ordered matrix products and obtain the stated constants | raw_channel_periodic_of_tail |
| Use the same fixed one-mode environment | paper_dilation_noise_difference_bounds, applied to the constructed flow |
| Combine state and channel results for the same canonical F and raw W | uv_continuous_state_channel |
| General initialization error and common threshold | PaperSpecV9.continuousStateChannel_checked |
| Transport arbitrary input uncertainty | covariance4_uncertainty_transport |
| Actual QSI noise composition | qsiNoise_semigroup |
| Actual QSI finite-time CP integral and nonnegative-time PSD | qsi_gaussianCP_integral, qsiPatchGaussianData_cp |

The covariance and invariant theorems are not operator-level state/channel existence results.

## Scope retained

The continuous-coefficient variant uses explicit coefficient continuity,
Hamiltonian identities, and UV kernel hypotheses. The actual phase integral,
canonical normalized solution, raw flow and limiting covariance are derived.
The constants are C0 = 1 + (3/2) exp(1) (2 cK + 3),
Ctau = 8 C0 ||W(x)||^2, and
Cchannel = Ctau [1 + 2 det(VE) (1 + 4 ||W(x)||^2)].
The amplitude estimate is valid through rank changes for one fixed environment.
It is not generalized to arbitrary multi-mode environments or to invariance
of an anisotropic noise matrix.

The QSI composition identity is an oriented-integral identity for all real
times. Complete positivity is asserted only for nonnegative time and requires
the microscopic diffusion-defect matrix to be positive semidefinite.
No Hamiltonian finite-propagation lemma is applied to the dissipative QSI drift.

The original locally-integrable/absolutely-continuous generality, concrete MS
kernel-tail verification, compact-parameter uniformity, independent BD
identification, actual distinct subsequence limits, normal bosonic channel
semantics, arbitrary-reference EB, genuine Wasserstein couplings, Hankel-derived
diffusion, finite-turn geometry and validated numerical certificates remain
separate obligations. No count of modules, equations or audit targets is a
percentage of full-paper completion.

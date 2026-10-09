# Review v14 implementation and verification scope

The requested September 15 feedback is addressed by retaining the previous
Volterra and physical-environment constructions, repairing the archived draft
families, and connecting their concrete MS application. The historical files in
`research/review-v10-drafts/` are still historical snapshots, not newly verified
copies. Their repaired descendants are in the imported `Mukanov` library.

## Concrete MS and independent BD modes

The concrete MS interaction kernel, conditionally convergent primitive and
explicit inverse-scale majorants construct every UV hypothesis from parameters.
The physical mass mapping is `m2 = massRatio^2 + r^2`.
The primitive sign is `P(X) = -Q(X) - integral_X^infinity E`.
The realification has mode-first columns `sqrt(2) Re(M)` and `-sqrt(2) Im(M)`.
Independent positive-frequency existence and uniqueness identify the modes and
covariance of the same real fundamental matrix, rather than defining BD by its
claimed limiting covariance. Actual preparation subsequences have different
response determinants and the same independently identified covariance limit.

`Paper/ConcreteCompletion.lean` further constructs the same physical state and
channel at every positive final scale, with raw MS evolution, symplecticity,
quantitative invariant bounds and the Gaussian CP matrix condition for the same
fixed physical mixed environment. `RawPositiveFrequencyBoundary` contains only
the raw MS mode equation and the positive-frequency limit in the actual frame.
It does not contain a supplied F, W, covariance, or equality to a canonical tail.
The independent raw modes exist and are unique on their common positive domain.

## Actual QSI dynamics and threshold times

The repaired QSI modules derive the stationary noise formula, response decay,
noise convergence and stationary uncertainty from the finite-time CP limit.
The new module proves finite positive crossing and eventual Gaussian EB.
It also contains compiled proofs that the actual noise determinant is monotone,
the Gaussian witness is strictly decreasing, the positive crossing is unique,
and the Gaussian EB time set is exactly a closed half-line whose infimum is
its positive endpoint. These are Gaussian matrix criteria, not a construction
of a normal bosonic channel or a theorem about all reference systems.

## Verification evidence and a remaining audit-registration limitation

The new module was compiled successfully with Lean 4.33.1 against the pinned
cached dependencies. The source was unchanged during that compilation:

- Source SHA256: `abe373450e8c38df082fe9d4638d04d8a6f95e5e4fbf8673627a2f593614c670`.
- Compiler exit code: 0; completed at 2026-09-16 00:53:52 UTC.
- This is individual-module evidence, not a completed local whole-project build.

Static checks passed for all 104 reachable project modules, source provenance,
179 equation labels, 104 registered claims, proof escapes, and all 18 negative
guard tests. Counts are verification/registration scopes, not completion rates.
The fixed axiom audit has 499 targets and remains enabled without weakening.
Integration evidence must come from the exact published-head CI, including the
full library build and the existing combined name/claim/axiom audit.

Eight later QSI declarations are compiled but were not added as individual
fixed-audit targets: `real_psd_trace_mul_nonneg`, `real_fin2_det_add_mono`,
`qsiNoise_det_monotone`, `qsiEBWitness_strictAntiOn`,
`qsi_gaussian_threshold_unique`, `PaperSpecV14.actualQSIUniqueOnset_checked`,
`qsi_gaussianEB_iff_after_zero`, and `qsi_gaussianEB_times` (all in `Mukanov`).
Tool-side safety checks rejected the additional audit registration and the
supplementary axiom queries. Those operations were not completed. The unchanged
499-target audit is not described as a 507-target audit. Earlier scope documents
that retain unique onset as pending refer to the still-incomplete registration
and supplementary audit; this response distinguishes that from successful
compilation of the new proofs.

## Source preservation and paper-wide work still open

Both the requested Drive manuscript and the canonical aligned manuscript are
preserved byte-for-byte; `SOURCE_VERSIONS.json` records their hashes and editorial
label correspondence. No claim is removed or weakened to obtain compilation.

The full manuscript is not completely formalized. Remaining obligations include
locally integrable coefficients and absolutely continuous solutions in their
original generality, compact-parameter uniformity, the separate leading
oscillatory term with inverse-square remainder, operator-level bosonic states,
POVMs and normal channels, all-reference EB and trace-norm bridges, microscopic
Hankel/Wronskian diffusion, actual joint Gaussian laws and Wasserstein couplings,
reverse-ordering lower witnesses, finite-turn geometry/global jets, and validated
ODE/numerical/figure claims. Ordinary pushes do not launch the expensive workflow;
one explicit exact-head validation is the intended integration gate.

## Publication permission boundary

The first push was rejected because the available OAuth connection cannot
modify workflow files. The workflow is therefore retained byte-for-byte from
the previous remote revision, rather than seeking broader permissions. The
new source-version check was run locally and remains available as a script;
it is not represented as an added step in the unchanged hosted workflow.
The existing explicit ready-for-review trigger, exact-head checkout, full build,
fixed axiom audit and cost limits remain the integration path.

# Response to external review v17 — implementation v27

The external review's accepted v24 work is retained. The current published
baseline was already v26, commit `46f12263aea5b203070d46713b7dc37ad6553559`, with
exact-head Actions #36 successful. The initial 323 source inputs were checked
against the baseline Git blobs before creating the isolated v27 workspace.
No old development worktree was reset or used as a replacement for that head.

## Review 3.1: move from the pure predicate to actual mixed quadrature images

The old `HasPureFockCovariance` and `HasFockCovariance` definitions are unchanged.
The new construction first proves weighted oscillator-energy summability for
sqrt(rho) columns. Square-summable rows construct genuine bounded HS maps;
the sparse ladder coefficients, including the vacuum boundary, identify their
images on the entire range of sqrt(rho). This gives actual R_i sqrt(rho) without
making R_i a bounded operator or assuming Gaussianity or a pure output.

The creation/annihilation form pairing follows from l2 summability and index
rearrangement. It proves that the actual first moments are real. The means
and centered maps are then constructed, their centered HS pairings vanish,
and their real Gram matrix satisfies the existing mixed covariance predicate.
This is a theorem for all finite-energy TWO-MODE density operators.

Key results are `finite_energy_quadrature_images`,
`quadrature_on_sqrt_mean_real`, and `finite_energy_density_covariance`.
The original pure inclusion and uniqueness results remain available.

## Review 4: actual noisy output rather than another unitary example
`pure_loss_energy_bound` proves nonincrease of the offset number energy for
the actual infinite Kraus channel. Nonnegative extended sums establish the
binomial normalization; a summable weighted bound is proved before regrouping
output diagonals. This is not an appeal to trace-norm continuity of moments.
The original TMSV has total offset energy 2n+1, so its actual output belongs
to the constructed domain for all eta in [0,1].

`source_tmsv_loss_centered_covariance` proves zero mean using actual adjacent
Fock coefficients and their Kraus propagation. On 0<eta<1,
`source_tmsv_loss_mixed_centered_covariance` proves an intrinsic centered mixed
covariance and failure of the unchanged pure predicate for the SAME operator.
The new independent source contract also retains its actual trace-class NPT
witness and positive logarithmic trace norm. Endpoint-only proofs do not pass.

The energy restriction applies to moment-domain statements, not to the domain
of the channel or the preserved all-input/all-reference EB results.

**Remaining:** deriving all explicit covariance entries and the Gaussian
X=sqrt(eta)I, Y=(1-eta)I/2 law from this operator. Covariance existence, even with
proved zero mean and mixedness, is not the Gaussian covariance formula.

## Review 5: positive-PT moment route

`reference_pt_finite_energy` and `reference_pt_number_moment` transfer the
actual weighted diagonal data. Positivity of an existing PT then supplies
its actual quadrature HS images. If it is trace-class, the original trace
relation yields an intrinsic mixed covariance via `positive_pt_intrinsic_covariance`.
No global PT map or PT trace-norm continuity is assumed.
The next operator bridge is the explicit PT covariance transformation and
uncertainty relation, followed by the already-proved matrix Schur complement.
The present result closes the finite-energy DOMAIN obstruction, not that
entire chain or the general Gaussian entanglement-breaking equivalence.

## Protected results and remaining original scope

The same CFC Banach trace-class norm, positive/Jordan criterion, genuine noisy
loss channel, two unnormalized cutoffs, closed separability, all-reference
pure-loss EB, actual local post-processing and sharp MS remainder are retained.
Only the root import aggregator changes among existing mathematical modules.
The original manuscripts, bibliography, toolchain, mathlib pin and workflow
remain unchanged. The Drive manuscript metadata still identifies the requested
folder and the September 10, 2026 version already preserved in the repository.

General Gaussian measure-and-prepare including rank-one singular response,
actual MS/QSI realization, quantitative negativity, general h_S unitary energy
coordinates, Hankel orders 1/0, finite-turn action/geometry/jets and all original
ODE/numerical/figure certificates remain tracked, without replacement inputs
or parameter substitutions. The full-paper-complete flag remains false.

## Release evidence and cost control

All 1648 old targets are kept; 93 targets, 11 modules, eight independent
contracts and 29 scope mutation tests plus 11 audit-preflight tests are added. Total scope is 1741 audited targets,
239 modules, 241 Lean sources, 175 guard-test executions and 206 registered claims.
`verification/review-v27-release/RESULT.json` records the full release check,
not only editor checks. It must show passed and unchanged source inputs.
Final Git blobs are compared before the single push, and the new exact head
receives at most one hosted integration request. Earlier green runs are not
reused. Billing data is not accessed and main is not merged.

## Resumption and repaired release audit

The existing v27 worktree still matched all saved source hashes before editing.
Its release had FAILED at the final axiom-output check: 84 new print commands
were after AXIOM_AUDIT_END. Original failed evidence is retained under
`verification/review-v27-initial-failed-audit/`. The marker now follows every
target. A source preflight checks active markers, exact targets and placement
before the expensive build; eleven regression tests include this actual error.
The existing fail-closed kernel-output validator is not weakened.

Eight additional Lean theorems prove full real covariance positivity, positivity
of the actual complex centered Hilbert-Schmidt Gram, nonnegative variance for
every real linear combination, and uniqueness of BOTH first and second moments
at the same state. The eighth independent contract does not assume equal means
and does not replace matrix positivity with nonnegative diagonal entries.
Four further scope tests protect these distinctions. The complex Gram is not
yet identified with V+i Omega/2, and the canonical uncertainty relation, explicit
Gaussian X,Y law and PT covariance transformation remain separate obligations.

The Drive raw manuscript was retrieved again: its 102080 bytes match SHA256
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`, exactly the
preserved September 10 source. The final release requires a fresh successful
RESULT and exact Git-blob comparison, not the initial failed result or v26 run.
Guard counts are executions across test suites, including repeated provenance
checks. No old development worktree or original manuscript was reset.

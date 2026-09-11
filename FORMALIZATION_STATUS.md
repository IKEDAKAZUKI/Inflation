# Formalization status

This branch is the unified, auditable Lean formalization of the aligned manuscript input (`SHA256 1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`). A result is called closed only when Lean derives the manuscript statement without `sorry`, `admit`, project-local `axiom`, or a definition that merely restates the desired conclusion.

## Repository invariants

- Stable Lean pin inherited from the previously green `formalize/full-manuscript` branch.
- Mathlib-native `Matrix (Fin 2)` / `Matrix (Mode × Quad)` phase-space representation.
- Paper ordering is exactly `(q_S,p_S,q_E,p_E)`.
- 179 equation labels are tracked in a registry generated directly from the supplied manuscript, with the manuscript SHA-256 recorded separately.
- CI has no push trigger; PR/manual runs only, with concurrency cancellation and dependency caching.
- `AxiomAudit.lean` prints axioms of genuinely proved core results.

## Section II — Gaussian channels

Closed/derived now: exact `X Ω Xᵀ = (det X) Ω`; determinant reduction of the CP and EB antisymmetric defects; scalar phase-conjugating implication; pure-environment scalar consequence; scalar/PPT threshold algebra. The actual complex CP matrix is represented by `IsGaussianCP` instead of identifying CP with its scalar inequality by definition.

Remaining semantic closure: prove matrix PSD iff the scalar CP threshold; construct Gaussian measure-and-prepare in the Weyl/characteristic-function formalism; connect it to all-reference-state entanglement breaking; derive finite-energy TMSV PPT by block Schur complement and connect PPT to separability. Until then Theorem 1 and Proposition 3 are not marked semantically closed.

## Section III — persistent coupling / Theorems 2 and 3

The previous circular `UVHypotheses`/`uv_state_channel` scaffold has been removed. `UVHypotheses` now contains the actual resonant decomposition and independent tail/integrability hypotheses; the conclusion is a separate target with matrix-valued covariance. `uvError_tends_zero` is genuinely derived from the three UV tails. Beam-splitter algebra, regular-stratum control, and the generic two-subsequence theorem remain proved.

Remaining closure: interaction-picture derivation; dressed oscillatory primitive and uniform `O(1/x)` tail; near-identity transform; generic Volterra-at-infinity existence/uniqueness and quantitative tail theorem; normalized fundamental-matrix factorization; covariance convergence; independent limit covariance; Bunch–Davies identification; one-period response/noise estimates; explicit physical subsequence limits; marginal-environment periodicity. Theorem 2 is deliberately not exported as proved before this chain is closed.

## Section IV — finite turn

Closed: abstract theorem that EB revival excludes CP divisibility. Remaining: tubular metric/background/potential/Hamiltonian construction, smooth global completion/jet preservation, propagator/channel construction, and interval-certified ODE statements for roots, negativity, purity and figure classifications.

## Section V — QSI

Closed/derived: drift algebra including `A Ω + Ω Aᵀ = -3 Ω`; response matrix as an actual matrix exponential and its semigroup law; analytic slow-protocol endpoint/crossing algebra; ordering continuity/open-set helper; response-memory identity.

Remaining: derive `det X(N)=exp(-3N)` from the actual matrix exponential rather than a separately defined scalar law; diffusion covariance integral and semigroup law; CP integral; Hankel/Wronskian diffusion certificate; Gaussian probability/Wasserstein layer; synchronous-coupling bound; concrete certified witnesses; certified numerical figure data.

## Completion criterion

Final completion requires every paper-facing theorem/corollary to be kernel-traceable from manuscript hypotheses, every one of the 179 equation labels to reach its appropriate closure status, every numerical statement to be promoted only with an interval/certificate proof, and the axiom audit to contain no project-local assumptions.

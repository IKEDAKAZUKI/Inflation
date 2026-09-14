# Formalization status

## Fixed source and interpretation

The canonical manuscript is the original formalization-aligned `main.tex`, SHA-256
`1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`.
Its 115,278 bytes contain 179 equation labels and three theorem labels.
The actual aligned-179 and submission-164 snapshots are retained separately in
`paper/versions/`; the older snapshot is not substituted for the aligned source.

This is an **in-progress formalization**, not a proof of every manuscript claim.
The distinction between a derived matrix/scalar statement and a quantum-state
semantic theorem is maintained in `COVERAGE.md` and `paper/CLAIMS.yaml`.
`AllModulesCompile` is a smoke marker, not a mathematical completeness certificate.
The release evidence records the results for the exact tested source-input hashes.

## Gaussian matrix results

The implemented matrix chain includes:

- Real 2x2/4x4 matrices in the paper's `(q_S,p_S,q_E,p_E)` order.
- `X Ω Xᵀ = det(X) Ω`, including singular X.
- Actual complex CP-matrix positivity, equivalent to `Y ⪰ 0` plus
  `4 det(Y) ≥ (1-det(X))²`.
- Rejection of the determinant-only false positive `X=0, Y=-I`.
- Full symplectic block extraction, CP factorization through the environment's
  uncertainty matrix, and the one-environment determinant/noise identities.
- Distinct full correlated-trajectory and product-replacement covariance formulas.
- The root-free invariant `W=(1+det X)²-4 det Y`, equivalent on the actual CP
  cone to the Gaussian EB scalar threshold, not defined to be semantic EB.
- The actual TMSV output and partial-transpose uncertainty matrix, the positive
  reference block for n>0, its inverse, Schur reduction, full determinant identity
  `det H_PT = -n(n+1) W/4`, NPT detection, and full matrix PPT/threshold equivalence.
- Conditional rational mixed-environment bounds. These do not certify an ODE run.

`PolynomialWitness` and `TMSVOutput` are in the root import closure and in the
strict axiom and independent specification audits. The misleading scalar alias
`FiniteEnergyTMSVZeroLogNeg` has been renamed `FiniteEnergyTMSVPPTThreshold`.

**Remaining quantum-state semantics:** actual bosonic Gaussian channels and POVMs,
measure-and-prepare for arbitrary reference systems (including rank-zero/rank-one
X), quantum separability, and the partial-transpose trace-norm/log-negativity
bridge. Theorem 1 and the full state-level finite-energy theorem are not complete.

## Persistent coupling and ultraviolet analysis

`P` is constructed from the conditional tail integral of the rotated oscillatory
kernel, not supplied as a free function. The model-facing hypotheses now also
require finite-interval integrability on the positive half-line, a base point
`xStar ≥ xMin > 0`, local integrability of `r(u)/u`, absolute integrability of the
turn tail, and domain-restricted `AntitoneOn` error bounds.

The half-line analysis layer proves the exact difference of two tail primitives
and their local derivative `P'=-K` in the interior. The UV bridge proves the safe
half-line contract and the derivative of the actual dressing phase
`theta'=r(x)/(2x)` with explicit continuity assumptions on the physical domain.
No global regularity below xMin, nor absolute integrability of the oscillatory
kernel on the infinite interval, is assumed for these results.

**Remaining Theorem 2:** the generic Volterra-at-infinity existence, uniqueness,
inverse and exponential tail estimates; the noncommutative near-identity
transformation; actual generator/ODE/flow construction and symplecticity;
construction of the limiting covariance; and the quantitative channel estimates.
The `UVStateChannelConclusion` and its shape check remain a target and an interface
check, not the proof of Theorem 2. `PersistentPropagatorData.S` is still input data.

**Remaining model application:** explicit MS oscillatory bounds, independent
Bunch-Davies identification, exact preparation consistency, and actual distinct
response-subsequence limits for Theorem 3. These are separate obligations.

## Finite turn

Implemented: explicit model formulas, the algebraic covariant-mass combination,
constant-turn/de Sitter generator agreement, correlated/replacement separation,
and conditional mixed-environment polynomial certificates.

Remaining: metric/connection/Hessian/quadratic-action derivations and preservation
of the required jets under global completion; actual finite-turn interval ODE
certificates, entanglement revival and purity statements, and numerical values.
In particular, positive tau alone is not a mixed-environment non-EB certificate.
The input determinant enclosures in the rational certificate have not been proved
for the manuscript ODE.

## QSI

Implemented: drift and infinitesimal symplectic-defect algebra, actual response
matrix exponential and its semigroup identity, the actual entrywise noise
integral with symmetry, the stationary Lyapunov algebraic solution, and scalar
slow-bound/ordering helpers.

Remaining: determinant of the actual exponential, full noise-semigroup and CP
integral proofs, positivity and attraction of the stationary covariance,
Hankel/Wronskian-derived diffusion, genuine joint Gaussian laws and Wasserstein
couplings, and certified witnesses for both orderings. Failure of an upper bound
is not treated as a lower bound on the true Wasserstein discrepancy.

## Release checks and CI budget

- Every project module must be reachable from `Mukanov.lean`; orphan modules fail.
- Theorem, proposition, corollary, lemma and figure labels are checked against the
  actual hashed source. Unknown categories/statuses and missing targets fail.
- Independent `PaperSpec` statements are in the default library build.
- All fixed axiom targets must appear exactly once between completion markers;
  missing, duplicate, truncated, erroneous and unapproved records fail.
- Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.
- A single combined Lean load checks smoke names, claim targets and all axioms.
- The expensive Actions job is limited to `ready_for_review` or manual dispatch,
  with explicit Bash/pipefail, exact-head checkout, cache reuse, cancellation of
  superseded runs, and a 20-minute timeout. It is not a push/synchronize loop.

Full completion requires the remaining semantic, analytic, model and numerical
obligations above; a green build or complete label registry alone is insufficient.

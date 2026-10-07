# v44 response to external review v33

Parent commit `addecbebaa13fd21abcde5e249ba36a22f383890` is the published v43
revision with successful exact-head CI 52, attempt 1. All its proof sources,
4,247 audit declarations, 50 guard suites, dependency pins and immutable
receipts are preserved. The main branch and private visibility are unchanged.

The new scope contains 14 rooted Lean modules, 83 independently stated
propositions and 279 additional selected declarations. The complete named
audit has 4526 declarations in sixteen fixed generations. The 53 guard
suites preserve all 50 preceding suites. Counts describe validation scope.

## F1. Original finite-turn ultraviolet limit

`finite_turn_original_uv_zero` proves that the original difference of tanh
profiles tends to zero as x tends to infinity. Positive width gives the past
limits of the two tanh terms. The original inverse e-fold map sends the UV
limit to the past. `finite_turn_no_nonzero_uv_limit` excludes a nonzero limit
for that same profile. The nonzero-resonance UV hypotheses of Theorem 2 remain
byte-preserved.

## F2. Finite-surface Hamiltonian initial value

`hamiltonian_L1_initial_value` takes the original matrix coefficient K, its
local L1 integrability, the a.e. Hamiltonian identity, and a positive finite
initial surface. It constructs F with F(a)=I, local absolute continuity,
a.e. F'=KF, symplecticity at every positive scale, and uniqueness in that
same locally AC solution class. It assumes no unknown fundamental matrix,
UV normalization, output covariance, or implementing Hilbert unitary.

The construction uses the existing integrable Volterra solution on a
countable family of compact coefficient cutoffs. Each local solution is
normalized at the same finite initial surface. The existing Hamiltonian
initial-value uniqueness theorem identifies every overlap. This constructs
one original solution throughout the positive half-line.

The separately proved `ac_matrix_classical_of_continuous_rhs` upgrades an
already constructed locally AC solution when its actual right-hand side is
continuous. The finite tanh coefficient has that continuity. The general
locally-L1 theorem keeps its original hypotheses.

## F3. Original reference and replacement channel

`finiteTurnFundamental` uses the original finite-turn Hamiltonian and the
exact initial scale 250. The original model parameters are retained as exact
rationals, including epsilon=1/10000, r0=6/5, mass ratio=1/2, turn edges -5/2
and 3/2, and width=3/10. The original replacement scale is 20.

The actual Fock frame is constructed from this same F. Its two-time
propagator has exact identity and composition and implements the same
fundamental matrix. The original reference at 250 is exactly the joint
number vacuum. Its actual density is transported without interruption.
Finite energy, all covariance entries, and actual curvature and retained
entropy squared-trace purities follow for that same reference.

The environment retained at 20 is the actual partial trace of that reference.
`finiteTurnReplacementChannel` inserts a fresh arbitrary system input in
product with this same entropy state. Its full complex trace-class Weyl law
has X=A and Y=B Sigma_E B^T. Actual output energy and moments, quantitative
same-PT logarithmic negativity, finite-energy EB equivalence, and the
nonpositive-response EB theorem are derived. At the replacement surface the
actual channel is exactly the identity. General positive input-Hamiltonian
preparation remains available.

`finite_turn_original_N_ode` derives the same solution's e-fold equation.
With alpha=(1-epsilon)x, dx/dN=-alpha and H_N=-alpha H_x. The explicit matrix
identity and inverse coordinate maps fix this sign. The same reference
covariance obeys its derived Lyapunov equation.

## Residual certificates and original observables

`original_relative_residual_ode` proves E'=-A^(-1) R E for E=A^(-1)F and
R=A'-KA. The matrix inverse derivative is proved through the actual inversion
map on invertible matrices. A constant upper enclosure q of the relative residual
on an ordered finite interval gives

    ||F(x)-A(x)|| <= ||A(x)|| ((1+delta) exp(q(x-a))-1).

The initial mismatch delta is explicit. The zero-residual case is retained.
`finite_turn_reference_residual_enclosure` applies this rule to the original
finite-turn e-fold generator and the original initial scale 250. Its
approximation, derivative, invertibility and residual bounds are certificate
inputs. No numerical enclosure is manufactured by a definition.

`original_covariance_error_bound` transfers a propagator enclosure epsilon
into the bound ||Sigma|| epsilon (2||A||+epsilon). A separate input-covariance
error has its own term. The original curvature determinant derivative and
actual trace-purity derivative are derived from the same Lyapunov equation.
A numerical sign certificate over a whole interval remains necessary for a
monotonicity claim.

The cancellation-free smaller symplectic frequency is identified with the
original invariant formula. Its denominator is strictly positive on the
actual positive covariance domain. Coincident roots remain included.
`finite_turn_stable_log_negativity` applies this equivalent expression to
the same original partial transpose.

## Phase and generator regression

`scalarPhaseUnitary` is an actual strongly continuous Fock unitary orbit.
Every Weyl matrix and trace-class conjugation equals the identity action,
while its Schroedinger equation has the nonzero scalar generator I. This
proves the phase ambiguity relevant to the review. The original full
quadratic generator and a phase-fixed metaplectic lift on a common invariant
domain remain separate obligations.

## Exact verification and semantic scope

`ReviewV44AnalysisSpec.lean` and `ReviewV44OperationalSpec.lean` spell out
the full quantified statements before their checked theorems. The statement
manifest and adversarial tests protect the original surfaces, profile,
operator identities, positive-half-line domain, and explicit residual premises.
`REVIEW_V44_SOURCE_MAP.json` associates the affected manuscript passages with
those full types and records the remaining numerical assertions separately.
All preceding completed Sp4, same-PT, one/two-mode purity, all-rank, QSI,
Hankel benchmark, general-h_S and Theorem 2 results remain available.

The immutable final receipt belongs under
`verification/review-v44-final-local-r1/RESULT.json`. The verifier removes only
generated objects of the new modules and then performs a full pinned build.
It checks fresh module build records, all 53 suites, all 4526 named audit
declarations, unchanged source fingerprints, and unchanged pinned dependency
sources. Older dependency artifacts may be reused. Independent alternative
kernel replay is explicitly distinguished from this procedure.

## Remaining original work

Full paper completion remains false. The remaining work includes the regular
local metaplectic section, Schwartz invariance and maximal generator domains,
the phase-fixed symmetric quadratic Schroedinger generator and global lift,
full covariant finite-turn geometry/action/bump jets, integer Hankel order
zero and one continuation, and certified original roots, full-interval purity
signs, rounded values and figures. The sharp time-dependent integral residual
bound also remains distinct from the proved constant-cell bound.

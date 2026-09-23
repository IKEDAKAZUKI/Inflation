# Response to external review v18 — implementation v28


**Full-paper formalization remains in progress.** This release starts from
published v27 `351aefde356c35140e2ea1660aea6d66ea8ef95c`. Its exact-head hosted
run #37 succeeded; that result is not new-head verification. External review
v18 is the current input. The v27 status and all 1741 audit targets are archived.

## 1. Actual weak canonical commutators and quantum uncertainty

`WeakLadderForms.lean` derives creation/annihilation norm balance, including
its +1 vacuum term, and both cross-mode form identities from absolutely
convergent l2 inner-product series and explicit index shifts. `WeakCCR.lean`
proves all sixteen weak quadrature commutators on the actual common first-ladder
graph domain. The right-hand side is i Omega_ij ||psi||^2, not an assumed unit
normalization. No strong R_i R_j psi, fourth moment or compressed finite CCR
is used.

`QuantumUncertainty.lean` sums these identities over the actual CFC square-root
columns. Actual trace one enters only in the convergent sum of squared column
norms. Centering subtracts the real outer product of the actual means, so

    K_ij = <(R_i-d_i)sqrt(rho),(R_j-d_j)sqrt(rho)>_HS
    K = V + i Omega4/2 >= 0.

The equality includes all imaginary entries and is then connected to v27's
complex Gram PSD. It applies to every finite-energy two-mode density, not just
Gaussian or pure states. Covariance uniqueness transfers it to every witness
of the UNCHANGED HasFockCovariance predicate.

## 2. Existing bounded positive PT: actual mean and covariance transformation

`LadderMomentChart.lean` and `QuadratureMomentChart.lean` express first, normal
and anomalous second moments as absolutely convergent matrix-entry series.
Anomalous moments are HS pairings of first-ladder images, never strong products.
`PartialTransposeMoments.lean` applies the literal PT coefficient relation to
those series, preserving the ordering and conjugations. The result is

    d(T) = Lambda d(rho),   V(T) = Lambda V(rho) Lambda,
    Lambda = diag(1,1,1,-1).

`PartialTransposeCovariance.lean` assumes only an EXISTING bounded PT T>=0.
Its trace-class property follows from positivity and the same summable diagonal.
Finite energy transfers by the existing diagonal theorem. Actual covariance
and Lambda V Lambda+i Omega4/2 >=0 follow, with no globally continuous PT map.
A violated matrix criterion excludes positivity of every such existing PT.

The review's explicit rectangular-cutoff HS graph-tail estimate is NOT newly
proved. Direct absolute-series arguments close the weak-CCR and PT moment
bridges without that intermediate lemma. No nonproduct cutoff is assumed to
commute with PT, and no finite compressed matrix is assigned an impossible CCR.

## 3. Actual loss moment action for all finite-energy inputs

`PureLossMomentWeights.lean` derives iterated binomial lowering weights with
no division by sqrt(eta). `PureLossMomentTransport.lean` proves absolute
summability of complex Kraus lifts before Fubini/fiberwise regrouping.
`PureLossLadderMoments.lean` instantiates this with the actual first, normal and
anomalous moments. `PureLossCovariance.lean` consequently proves

    d_out = L_eta d_in,
    V_out = L_eta V_in L_eta^T + N_eta,
    L_eta = diag(sqrt(eta),sqrt(eta),1,1),
    N_eta = (1-eta)/2 diag(1,1,0,0).

The output is exactly the previous infinite Kraus pureLossDensity, and its
finite-energy domain is derived. Both eta=0 and eta=1 are included. Inputs
need not be Gaussian, centered or pure. The vacuum noise comes from the weak
ladder balance, not an assigned output covariance.

`PureLossSourceCovariance.lean` applies this to the SAME source TMSV and derives
all sixteen entries of [[(eta*n+1/2)I, sqrt(eta)*sqrt(n(n+1))*Z],
[sqrt(eta)*sqrt(n(n+1))*Z,(n+1/2)I]]. The actual intrinsic mean and covariance
are identified by uniqueness with this formula and the existing manuscript
`tmsvOutputCovariance` using X=sqrt(eta)I, Y=(1-eta)I/2.
This does NOT prove an all-input Weyl identity or Gaussian characteristic function.

## 4. Actual PT to the existing source Schur criterion

`ActualPPTCriterion.lean` links the actual PT uncertainty matrix to the
existing source TMSV matrix and its proven Schur complement. For GENERAL X,Y,
the SAME-DENSITY source covariance identification is an explicit hypothesis.
Then positivity of an existing PT implies the Gaussian scalar EB threshold;
a positive root-free Gaussian witness excludes positive actual PT. No inverse
or rank restriction on X is introduced. The general noisy Gaussian channel
realization and the converse measure-and-prepare implication are still pending.

## 5. Preserved results and remaining original-paper scope

The trace-class Banach/ideal/pairing theory, actual pure loss at every reference
type, two cutoff limits, full closed separability, pure-loss all-reference EB,
local composition/post-processing, actual MS sharp remainder, Theorem 2's
L1/absolutely-continuous construction, same BD/environment families and the
completed QSI probability/finite-time analysis remain unchanged.

Pending: actual Weyl action and Gaussian states/POVMs; original general MS/QSI
noisy realization; Gaussian measure-and-prepare including singular rank-one X;
general finite-energy EB equivalence and clock equality; quantitative spectral/
Williamson negativity; general positive h_S Gaussian-unitary coordinates;
integer Hankel continuation through 1/0 and normalization; original finite-turn
action/geometry/Hessian/jets; original ODE enclosures, root existence/uniqueness/
counts, interval purity and all quoted numerical/figure certificates. Original
parameters and preparations are not replaced with easier examples.

## 6. Verification and provenance

All 1741 v27 audit targets are retained; 130 new targets in 14 modules and six
independent contracts make 1871 targets. There are 253 rooted project modules,
255 Lean sources in proof-escape checks, 212 registered claims and 179 canonical
equation labels. The 221 guard-test executions include repeated provenance tests;
46 new scope mutations are separate from the kernel proofs. Counts are not a
paper-completion percentage.

The authoritative release evidence is verification/review-v28-release/RESULT.json
and its raw logs. Publication requires passed=true, source_unchanged=true, all
12 stages successful, full incremental library compilation, the complete fixed
axiom audit and exact committed-blob comparison. Allowed axioms remain only
propext, Classical.choice and Quot.sound. Existing project/dependency caches
are reused; no cold build is claimed. The original unpublished candidate is
preserved in a separate worktree; verification/review-v28-development/CANDIDATE.json
records its 11 initial source hashes and the 340-input baseline match.

Manuscripts, bibliography, dependency pins and workflow are unchanged. Current
Drive metadata still identifies the 102080-byte September 10 raw manuscript.
The retained raw TeX SHA256 is 9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd.

## 7. Actions cost

One consolidated non-force proof/evidence push and at most one new-head hosted
request. The existing exact-head, single-Ubuntu, project-only-cache workflow has
no ordinary push/synchronize trigger and retains the 30-minute cap and all gates.
Actual new head/run/outcome are recorded on PR #3. No billing amount is inferred,
no merge to main is performed, and no unrelated worktree is reset.

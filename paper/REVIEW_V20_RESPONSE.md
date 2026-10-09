# Review v14 response — release v20

## Baseline, preservation and completion boundary

The parent is `e8d64332467739b475b7103f95511ed8bc53f640` (review v19).
Both registered manuscript snapshots, bibliography, pins and all 841 earlier
axiom targets are preserved. The already proved Bures, arbitrary finite Gaussian
replacement, three-protocol finite-time laws and normalized-box certificate are
reused, not reimplemented or reclassified as incomplete.

This release closes H01-H04 and C01 in the precise local canonical-Hankel and
Gaussian-clock scope of the review. It adds 138 public results, taking the fixed
audit to 979. The 26 new Lean modules include three name-preserving dependency
refactors. The original source remains broader than these completed layers:
operator EB/TMSV semantics, original L1/AC and other UV conditions, finite-turn
geometry/validated numerics and all quoted values remain explicitly uncompleted.
The full-paper flag remains false.

## H01: actual canonical functions and signed normalization

The implementation starts with mathlib's canonical regularized hypergeometric
function and actual Gamma coefficients. `RegularizedBessel` proves the convergent
0F1 series, its derivative and contiguous identity. The reciprocal Gamma identity
is used with its correct behavior at poles, rather than assigning unsupported
Gamma values. `BesselWronskian` derives a bilinear invariant and combines it with
the canonical Gamma reflection identity to prove the cross-order Bessel Wronskian.
The Bessel Wronskian is not an added axiom.

`HankelInput` then uses the original first-kind noninteger Hankel expression and
exact original phase and momentum formulas. The phase-free s,q identities and
signed Im(conj(phi)*momentum)=-1/2 follow as analytic equalities. Decimal agreement
with -0.5 is not used. The independently checked normalization specification
writes out the actual original complex phase explicitly.

The noninteger chart is named as such. The benchmark lies inside a region where
1<nu<3/2 and sin(pi nu) is analytically nonzero. This is not represented as a
global definition through the integer order nu=1.

## H02: actual input intervals, now kernel proofs

The external review intervals were used as proof-design guidance, not imported
as true propositions. In particular the implementation does NOT assume the
review's unformalized Stirling remainder. It proves a different, sufficient
bound from the actual Real.Gamma integral: integrate a finite exp(-t) polynomial
on [0,32], bound its Taylor error analytically, and bound the remaining positive
integral by an explicit exponential tail. At both needed positive Gamma arguments,
128 terms give total error at most 1e-11. The finite sums are split into four
32-term lemmas, with their signed terms and outward rational endpoints retained.

For each of the four Bessel orders the canonical regularized0F1 recurrence is
evaluated for eight terms. Its tail is bounded by twice the first omitted term,
using a proved ratio<=1/2 after the finite signed prefix. The negative initial
Gamma factor for the negative order is not dropped. Real powers, pi, logarithms,
exponentials and shifted small-angle trigonometric values are enclosed through
explicit analytic bounds and exact rational operations.

The final finite certificate proves actual canonical s,q belong to the v19 box:

    46579622/100000 <= s <= 46579623/100000,
    -10956191/1000000 <= q <= -10956190/1000000.

The kernel-certified intermediate intervals are wider than the external review's
higher-precision intervals but strictly inside the required box. They are recorded
as exact fractions in the local certificate evidence. The tighter external decimal
intervals are not mislabeled as this implementation's kernel-certified endpoints.

`check_hankel_certificate.py` reproduces all eight generated proof sources.
Six negative integrity tests reject missing/extra modules, changed bounds,
truncated Gamma proofs and injected declarations. Integrity tests are separate
from the analytic and finite-arithmetic proof terms checked by Lean.

## H03: apply the existing certificate to the SAME source diffusion

`qsi_actual_hankel_fixed_time` has no amplitude, Wronskian or interval premise.
It supplies the existing signed-shell bridge with the proved original canonical
input and inhabits all six fields of `QSIReviewFixedTimeBounds`.
`qsi_actual_hankel_diffusion_chart` proves equality with the boundary chart for
those same amplitudes, not a nearby normalized diffusion or the old auxiliary
rational point. The source clocks retain their original ENNReal infimum definition,
including infinity for an empty admissible set, and use the original stationary
normalization. The derived result is

    N_acc(n=1) <= 1/10 < T_G < 3/10 <= N_acc(n=10),

at mu=1/5, sigma_c=1/10, M=15 and eta=1/1000.

T_G remains the Gaussian matrix threshold. No conclusion T_G=N_EB for all-reference
normal quantum channels is inferred before the operator-semantic bridge is proved.
The particular approximate onset values and 1.3e-3 probe value at the threshold
are still separate numerical claims; this fixed-time witness does not certify them.

## H04: a nonempty ORIGINAL physical parameter neighborhood

Joint order/argument continuity is proved by a locally uniform geometric majorant
of the actual canonical series. Pointwise convergence plus compactness is not
used as a uniformity argument. On an open physical chart containing the benchmark,
the canonical field/cross/momentum coefficients agree exactly with the normalized
chart entries. Their stationary variance, finite-noise witness, actual upper
bound and coherent lower bound are continuous at every point of this chart.
Finite-noise continuity comes from the proved actual Lyapunov identity.

`HankelOpenRegions` defines an open region using strict fixed-time inequalities.
The verified benchmark belongs to it, so it is nonempty. Both source orders hold
throughout, and the final independent statement is written using the canonical
field and momentum in the original (mu,sigma_c) plane. No interior ball in three
independent diffusion entries or continuity of N_acc itself is assumed.
This is a proved actual neighborhood, not the source's full all-points operator
persistence statement; that broader scope remains recorded separately.

## C01: the original general cross-resolvent formula

`CrossResolvent` proves det(A+lambda I)>0 for mu>0,lambda<=0, the explicit inverse,
the matrix-exponential integral by differentiation/FTOC and the scalar shift
identity. In particular the inverse is A+lambda_s I, not the singular A-lambda_s I.
The deterministic identity is an oriented integral for all real N.

`CrossProtocolResolvent` uses the existing leading, matched and slow definitions.
It proves their physical rates are negative, derives invertibility, and connects
exactly their shared-noise error integral to

    I_p(N) = mu Y_QQ(N) + Y_p(N) - 2 J_p(N),
    J_p(N) = sqrt(mu) e_q^T (A+lambda_p I)^(-1)
             (exp(N(A+lambda_p I))-I) D c_p.

No commutation of D and the drift is assumed. The same D,c_p give Y_p. The
independent specification expands the original formula, including sqrt(mu),
scalar variance and multiplication order, while its left side is the existing
actual integral. Probability/CP application retains nonnegative observation time.
Closed-form equality and certification of every possible numerical evaluation
remain different claims.

## V01: dependency/cost refactoring without removing proof obligations

The QSI threshold block is moved from `Paper.ConcreteCompletion` to `QSI.Threshold`;
its old theorem names, statements and proofs are retained. Scalar rational bounds
are separated from the threshold-dependent rational certificate. The boundary-source
certificate is moved from the Bures wrapper to a small dedicated module, preventing
the Hankel input certificate from importing the Bures development unnecessarily.
Gamma finite sums are chunked; large arithmetic searches restrict their premises.

The complete old841 audit set remains a subset of the new979 set. Both source hashes,
all module reachability, independent specifications and every guard remain enabled.
No runtime improvement is inferred from refactoring: local build evidence and the
new exact-head hosted run report what actually succeeded and its elapsed time.
No iterative proof debugging is delegated to paid CI. The original20-minute
single-job workflow is unchanged. A proposed30-minute timeout edit was rejected
by GitHub because the OAuth connection has no workflow-edit scope; the change
was reverted in the unpublished local commit. The rejected push triggered no CI.
The proof update is batched for publication, and elapsed time is reported from
the new exact-head run. Billing information is not accessed.

## Explicit remaining full-paper obligations

O01/O02 remain: bosonic states/POVMs/normal CPTP channels, all-reference trace-norm
separability and TMSV partial transpose/negativity, then operator T_G=N_EB.
U01/U02 remain: original locally-L1/AC Theorem2, uniform/sharp UV estimates and the
changing retained-BD-environment noise periodicity for the same global propagator.
F01/F02 remain: geometric action/connection/Hessian/turn/jet derivations, validated
actual ODE/root/purity/negativity/figure and quoted-value claims. A global integer-
order Hankel extension and broader all-points persistence are not claimed by the
local actual benchmark proof. Completed Hankel/resolvent/Bures/finite-J layers are
not duplicated in the current pending list.

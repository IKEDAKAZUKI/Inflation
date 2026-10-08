# v47 response to the independent v46 review

The fixed parent is `b4d9c967b7ec9c33d25ddd44ff5f3361438d4550`.
The original manuscript SHA-256 remains
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
Full paper completion remains false. The P0 finite-turn observation certificate
and the earlier transient regression are the completed mathematical scope here.

## P0-domain. Same physical preparation and exact observation interval

The observation interval is exactly

    Icc (finiteN originalFiniteTurn.epsilon 20) 6.

The reference density remains the original joint vacuum at xi=250, evolved
without interruption. The environment retained at xLambda=20 remains the
actual marginal of that same density. The replacement channel and external
TMSV reference are unchanged. The finite-cell computational frame at N=-6 is
converted to the original preparation by the existing exact inverse identities.
No reference surface or model parameter has been moved.

`paper/revisions/manuscript-v47-observation-domain.tex` and its exact patch
make this domain explicit in the finite-turn opening, physical preparation
paragraph and purity conclusion. The archived requested manuscript is intact.
The complete text of Theorem 2 and its assumptions is byte-preserved. The
revision records the certified early transient below. It is a derived TeX
source revision. A PDF compilation is not claimed.

## P0-Xi. Every real observation time

`original_observation_Xi_positive` proves strict positivity of the original
curvature correlation factor Xi at every real N in the observation interval.
The proof includes both interval endpoints and every boundary between cells.
`original_observation_purity_derivative_negative` then uses the original
factored derivative of the trace of the square of the actual reference density.
The original turn is strictly positive at all finite N and the covariance
determinant is positive. Consequently

    StrictAntiOn (finiteTurnOperatorPurity originalFiniteTurn) observationInterval
    AntitoneOn   (finiteTurnOperatorPurity originalFiniteTurn) observationInterval

are proved. The state is the uninterrupted curvature reference. No scalar
surrogate replaces the actual operator-square trace.

## P0-roots. Complete observation-domain sign chart

The original v46 unique brackets remain

    -575/2048 <= N1 <= -1149/4096
     4075/4096 <= N2 <= 1019/1024.

The original response now has exactly these two roots on the full observation
interval. `original_observation_root_exclusion` proves

    tau(N)=0 iff N=N1 or N=N2.

The complete signs are

    tau(N)<0 iff N1<N and N<N2
    tau(N)>0 iff N<N1 or N2<N.

Both roots belong to the observation interval. The intermediate-value and
strict derivative arguments inside the two original brackets are preserved.
The new finite interval-polynomial checks exclude additional roots everywhere
else in the observation interval, including between grid points.

`original_observation_EB_between_roots` proves EB of the same actual replacement
channel on the CLOSED interval [N1,N2], including both zero endpoints.
The fixed-energy TMSV logarithmic negativity is zero there for every n>0.
Mixed-environment EB may extend into positive response. No converse identifying
the entire EB set with the negative-response interval is claimed.

## P0-negativity. The original finite-energy rounded value

`original_final_negativity_rounding` proves, without caller-supplied numerical
premises, at exactly N=6 and n=1/5,

    13/200 < log ||original sourceTMSVOutputPT|| < 3/40.

Thus 0.065 < E_N < 0.075, supporting the paper's rounding to 0.07.
The original response X and noise Y stay in the original input coordinates.
The n=1/5 partial-transpose covariance invariants satisfy

    28496/10000 <= Delta <= 28509/10000
     5764/10000 <= det(V_PT) <= 5769/10000.

Their exact algebraic formulas are proved from the original source covariance.
The smaller symplectic root obeys its quartic polynomial and its smaller-root
inequality. These imply 4679/10000 < nu_minus < 4684/10000. Rational Taylor and
outward-rounded exponential certificates then prove the logarithm enclosure.
The preserved actual trace-class logarithmic-negativity theorem transfers the
bound to the SAME original partial-transpose operator.

The interval 0.0695 < E_N < 0.0705 is not asserted. The reader should distinguish
a two-decimal rounding window from a tighter decimal claim.

## Closed same-object main theorem

`original_finite_turn_observation_separation` has no numerical or unproved
physical premises. It combines the two original rational root brackets, exact
root exclusion and all three response sign regions on the observation interval,
EB on the closed root interval, actual operator-purity antitonicity, the original
n=1/5 negativity window, the preserved 0.3995 < purity(6) < 0.4005 enclosure,
and failure of CP divisibility on the exact physical observation domain.

## Certified initialization-transient regression

The early point N=-441/80 lies strictly between the original Ni and NLambda.
The same original ODE cells with a sharper derived absolute error of 1e-15
prove Xi(N)<0 there. Therefore the derivative of the actual operator purity is
strictly positive. `original_not_antitone_from_initial` disproves antitonicity
on [Ni,6]. `original_purity_domain_separation` combines this counterexample with
the proved antitonicity on [NLambda,6] for the SAME unchanged state trajectory.
This regression is derived from kernel-checked data and analytic error transfer.
The reviewer's floating diagnostics are not trusted as proof.

## Finite certificate and resource design

The old 618 degree-20 ODE cells with 128-bit dyadic coefficients are unchanged.
The new 149 rational windows form an exact adjacent cover of [-3,6]. A proved
logarithmic preparation enclosure places the physical observation start above
-3. Thus every real physical observation time is included. Windows cut exactly
at the original root-bracket endpoints. The normalized time variable remains
algebraically correlated across the polynomial expression for Xi and tau.

New fixed-denominator integer interval operations have proved real semantics,
including outward rounding of products, rational-to-integer interval conversion,
polynomial operations and matrix observables. Their fixed denominator is 2^128.
All final numeric predicates are checked with `decide +kernel`. No
`native_decide`, output axiom, external floating-point truth or unproved
residual assumption is introduced. The integer backend reduces repeated
rational normalization work. Exploratory slow arithmetic implementations and
failed compiler logs are preserved outside the accepted import graph.

`python3 scripts/integer_observation_data.py` checks the exact 149-window input
and reproduces all 25 accepted data modules byte for byte. Its optional
`--write` form regenerates those same literal Lean sources. Python reproduction
is distinct from Lean acceptance. Six import-dependency lanes bound local
parallelism while preserving every numeric assertion.

## Validation scope and prior evidence

This revision adds 45 rooted Lean modules, 28 independent
complete-type propositions and 670 selected audit declarations.
All 6,300 previous targets remain, giving 6,970 targets in 19 mandatory audit
generations. All 61 previous guard suites remain with four additive suites,
giving 65 mandatory suites. Counts describe validation scope.

The exact current observation data were compiled from absent artifacts with
an immutable source-dependency and artifact receipt under
`verification/review-v47-integer-window-build-r1/`. Final verification rechecks
that complete dependency closure, every newly compiled window object, the
preserved 618-cell receipt, clean pinned dependencies, the full current project
build, all 65 suites and every audit declaration. The final receipt belongs to
`verification/review-v47-final-local-r1/RESULT.json`. It distinguishes cached
proof artifacts from fresh compilation and dependency inspection from an
alternative-kernel implementation replay.

All 5,020 protected parent files remain byte-identical. The only changed
older files are the root imports, README, current status and the two additive
audit integration scripts. Lean, mathlib, source registries and workflows are
preserved. The newly derived manuscript and patch do not replace the archive.

The actual previous hosted run is 37737389161. It was cancelled before the
complete audit. The earlier reported 37739626094 identifier is corrected in
this revision's predecessor record. No hosted success is inferred from the old
local result or from partial build output. This release requests no new hosted
workflow, dispatch or rerun. Publication is restricted to one non-force push
once complete local verification passes, and PR wording explicitly identifies
that evidence as local. The existing manual workflows remain available.

## Remaining whole-paper obligations

The remaining work includes integer Hankel orders 0 and 1 with recurrence,
Wronskian and QSI diffusion identification, regular metaplectic sections with a
Schwartz/common operator domain and phase-fixed quadratic generator, a global
strong or locally-AC Hilbert lift, the full covariant action and constraints,
geometry and jet-preserving smooth completion, the other numerical figures and
parameter-region certificates, and the general merely-L1 residual envelope.
Theorem 2's physical assumptions and covariance convergence scope are unchanged.

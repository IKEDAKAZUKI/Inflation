# Formalization status — review v30

**Full-paper formalization is not complete.** This revision responds to review
v20 and starts from mathematical v29 `5cbef6ae61209396f69f9f2268769b09916494ec`.
The full new response is `paper/REVIEW_V30_RESPONSE.md`, with explicit
acceptance boundaries in `paper/REVIEW_V30_ACCEPTANCE.json`.

## New operator-level connection

Actual exponential vectors with the original Fock coefficients, Hilbert
series convergence, exponential inner product and totality are constructed.
Gram preservation gives an actual bounded displacement operator; its inverse,
unitary equivalence, composition law and strong continuity are proved. The
Weyl convention uses Euclidean coordinates, negative symplectic phase and
vacuum factor exp(-||xi||^2/4). No operator-norm continuity is asserted.
The unbounded-quadrature generator identification remains pending.

The unchanged pure-loss Kraus family acts on arbitrary off-diagonal
exponential dyads, including eta=0,1 and arbitrary reference factors.
Absolute trace-norm Kraus summability and trace-norm density of exponential
dyads are proved. For the SAME original pureLossLocal, the literal trace
formula holds for every T in S1, without any Gaussian/state/energy premise.
No replacement channel is defined by prescribing that formula.

Actual CP divisibility on an arbitrary physical time set gives AntitoneOn
of the SAME source TMSV logarithmic PT norm, zero persistence and a strict-
growth obstruction. The finite-turn corollary starts at the preparation
surface. The nonnegative semigroup corollary is conditional on the ACTUAL
map composition law; it does not construct the general QSI semigroup.

## Verification and audit boundary

Twelve new modules, 106 added named targets and eleven independent
specifications supplement the unchanged 1,971-target legacy audit. The
combined fixed-target total is 2,077. Counts include definitions and contracts
and are not percentages or counts of independent paper theorems. The
canonical equation and claim registries remain 179 and 222.

All old guards are retained. An additional 23 audit and 21 scope/preservation
mutation tests are mandatory. The legacy validator functions remain exact;
373 old source inputs are hash-protected, including old mathematics, the
original paper/versions, pins and production workflow. The new independent
propositions cannot silently add an input-state premise or exclude endpoints.

Local targeted compilation, its old dependency closure, new kernel audit,
source hashes and dependency checks are in `verification/review-v30-local/`.
They are not a fresh full lake build. Exact-head full integration status is
recorded separately in PR #3; previous v29 success is not v30 evidence.

## Pending original-paper obligations

General actual MS/QSI Gaussian realization with the SAME retained environment;
characteristic uniqueness; output finite-moment domain and covariance as
conclusions rather than premises; normalized measurement-and-preparation
including det X=0 nonzero rank-one response; equality with the SAME channel
and general all-reference EB sufficiency; exact-zero/EB/time-set/clock
equivalence including empty sets and infinity; quantitative Williamson
negativity; general positive h_S coordinates; integer Hankel continuation;
full finite-turn action/geometry/Hessian/jets; original ODE enclosures,
root counts, whole-interval purity, quoted values and figure certifications.

The general output-covariance identification hypothesis is STILL present.
Pure loss is a completed connection unit, not a replacement for the paper's
generality. Initializations, preparations, retained entropy and energy
conventions are unchanged.

## Preserved earlier mathematics

The complete historical v29 status and evidence remain in Git history and
`paper/REVIEW_V29_RESPONSE.md` and its release receipt. The v29 canonical
bounded Hilbert–Schmidt PT, local PT transport, same-TMSV PT domain, Jordan
zero test and logarithmic post-processing monotonicity are unchanged. No
global bounded S1-to-S1 PT or non-Gaussian PPT-to-EB converse is introduced.
All previous MS L1/absolute-continuity, exact BD/retained-environment, uniform
sharp-tail results and QSI probability/Wasserstein/Bures/multitime results
are retained byte for byte.

# v46 response to external review v34

Parent commit `cdc292ece18b3dd6aaba649eac96237e5d1651a3`.
The original manuscript fingerprint remains
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
Full paper completion remains false. The new proof scope is recorded exactly in
`REVIEW_V46_ACCEPTANCE.json` and the independent complete-type propositions.

## Concrete original-model results

Two disjoint rational brackets each contain a unique zero of the ORIGINAL
finite-turn response determinant. Their bounds are

    -575/2048 <= N_1 <= -1149/4096
     4075/4096 <= N_2 <= 1019/1024.

The response is positive then negative at the first bracket endpoints, and
negative then positive at the second. Its derivative is strictly negative
throughout the first bracket and strictly positive throughout the second.
`original_root_one_bracket_unique` and `original_root_two_bracket_unique` use
these full-interval derivative enclosures and the intermediate value theorem.
Uniqueness is asserted inside each bracket. Exclusion of all other roots
outside these brackets remains a separate obligation.

At the exact original final e-fold N_f=6, the same replacement response satisfies

    3/10 <= tau(6) <= 31/100.

The determinant of the entropy marginal retained at x_Lambda=20 is at most 9/25.
The original one-mode dilation identity therefore bounds the invariant channel
noise by 21/50, below the EB threshold of at least 13/20.
`original_final_replacement_not_EB` applies to the actual infinite-dimensional
replacement channel. `original_late_negativity_positive` gives

    0 < log || sourceTMSVOutputPT (original channel at N=6) (n=1/5) ||.

All original parameters, the original xi=250 vacuum preparation, uninterrupted
reference evolution and the retained entropy marginal at x_Lambda=20 are fixed
in these closed theorems. No residual bound, unknown solution, unknown unitary,
or output spectrum is an input to the final numerical propositions.

The actual curvature marginal squared-trace purity at N_f=6 obeys

    799/2000 < gamma_S(6) < 801/2000.

This is a certified rounding window for the original approximately 0.4 endpoint.
The intermediate determinant enclosure is 1564/1000 <= det Sigma_S <= 1565/1000.
The operator trace is linked by the preserved actual Gaussian purity theorem.
A whole-interval purity monotonicity result is not claimed.

The earlier member at N=-1149/4096 is EB, and the member at N=6 is not EB.
The exact preparation time precedes both. Consequently
`original_finite_turn_not_CP_divisible` proves failure of CP divisibility on
the actual physical domain N >= N_Lambda. The same n=1/5 source has zero
logarithmic negativity at the earlier member and strictly positive negativity
at the final member. No arbitrary channel family replaces the original model.

## N1-N4. Rational data and original ODE soundness

The original e-fold generator is evaluated by degree-20 local matrix
polynomials with 128-bit dyadic integer coefficients on 618 cells covering
[-6,6]. The interval endpoints match exactly. The 618 cell predicates prove
finite elementary-function bounds, polynomial residual bounds, approximate
symplectic inverse defects and a relative residual at most 1/10^17.
Every closed numeric predicate is checked with `decide +kernel`.

The exponential enclosure tolerance is 1/10^32. Tightening the recovered
1/10^28 bound closes its six previously rejected final cells. The polynomial
coefficients and original physical parameters are unchanged. Recovered and
current failed attempts are preserved separately from successful evidence.

`finite_cell_invertible` derives invertibility from the rational preconditioner
and its norm defect. `finite_cell_original_residual_bound` bounds the residual
against the exact `finiteTurnNGenerator originalFiniteTurn`, including the
proved exp/tanh remainders. Symplecticity alone is never used to identify a
numerical approximation with the original ODE solution.

`AnchoredCellChain` requires exact integer endpoint equality. Its induction
transports the relative error through every accepted cell. The explicit
allowance is 4 (N+6)/10^17, and each selected evaluation interval has absolute
matrix error at most 1/10^11. The finite cell endpoint checks are split into
small modules in three bounded lanes after all cell data, to bound compiler memory. Point-observable arithmetic begins after the complete join stage. The 20 data batches use three
dependency lanes. These scheduling dependencies change no theorem statement.

The auxiliary solution is normalized at N=-6. Its proved exact factorization
uses its inverse at the ORIGINAL preparation e-folds to reconstruct the actual
reference and replacement flow. Thus the auxiliary normalization does not move
xi=250 or x_Lambda=20. Rational exp inequalities enclose those exact logarithmic
times. No rounded logarithm is substituted into the physical model.

The same true symplectic inverse is represented entrywise by -Omega F^T Omega.
Outward-rounded interval operations then enclose the original response,
reference covariance and retained entropy determinant. Invertibility of the
true symplectic solution is distinguished from invertibility of its polynomial
approximation throughout the proof chain.

## S1-S3 and N5-N7

The factorizations of the original covariance and response derivatives are
proved in the original (qS,pS,qE,pE) order. The response factor uses the pS row.
The root derivative signs hold at every point of each bracket. Original data
and analytic soundness discharge every input to the two root certificates,
late finite-energy witness, endpoint purity window and CP-indivisibility result.

S3, the full manuscript interval purity sign, remains open in this release.
No claim is extended to [N_i,6], and no exploratory early-time behavior is
promoted to a theorem. Root exclusion outside the two brackets, the explicit
approximately 0.07 negativity rounding, and full figure certificates also
remain separate. The supplied v34 exploratory arrays are not accepted as proof.

## Reproduction and verification

`paper/certificates/v46/candidate-integers.zip` stores the exact integer
candidates. `scripts/finite_turn_certificate_data.py` reproduces all 20 literal
Lean data modules byte for byte, verifies the archive and each cell hash, and
checks the original interval ordering, degree, matrix size and precision.
This Python check is provenance and regression testing. The mathematical
acceptance is the kernel arithmetic plus the original-ODE soundness proofs.

`verification/review-v46-current-cell-build-r1/RESULT.json` records successful
fresh compilation of all 618 cells in 20 batches with unchanged transitive
source fingerprints. `scripts/verify_v46_local.py` checks that complete receipt
and its accepted object fingerprints, then runs the whole current project,
all 61 guard suites and every target in the 18-generation audit. It stores a
new immutable final-source receipt. Prior compilation is explicitly distinguished
from recompilation in the final invocation. Alternative-kernel replay remains
separate from the named axiom-dependency audit.

The release adds 67 rooted modules, 26 independent original propositions and
1738 named declarations. All 4,562 prior targets remain, for 6300 targets in all.
All 57 prior guard suites and four certificate suites are mandatory. The protected
parent files, original manuscript, Lean/mathlib pins, and original workflows
are preserved. Counts describe verification scope, not a completion percentage.

The added `lean-cell-certificate.yml` is a mechanically checked copy of the
successful disk-safe workflow. It retains every prior build and audit step,
uses the same disposable runner disk preparation, and activates only by the
`lean-cell-certificate` label. Its bounded timeout permits one complete kernel
certificate replay. Publication uses one non-force push and one explicit label
activation. Hosted success is recorded for the matching head only after checking
the downloaded audit artifact. Actual job runtime is reported separately from
any invoice cost. No cleanup script runs on the developer Mac.

## Remaining original paper obligations

Remaining work comprises root exclusion outside the two certified brackets,
the full manuscript-interval purity sign, explicit negativity rounding and
complete figures, regular local metaplectic sections and Schwartz invariance,
the phase-fixed symmetric quadratic generator and its common domain, the
global strong or locally-AC Hilbert lift, integer Hankel orders zero and one,
the full covariant action/geometry/smooth completion and jets, and a general
merely-L1 residual envelope. The original Theorem 2 hypotheses and covariance
convergence scope remain unchanged.

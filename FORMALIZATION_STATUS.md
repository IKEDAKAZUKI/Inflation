# Formalization status — review v26

**Full-paper formalization remains in progress.** This release extends the
published v25 base `cdf0c3038bd8e696d2c1da940bc09873aa45afe0`, rather than treating
the external v17 review's older v24 worktree as the current GitHub revision.
All previously audited results and manuscript versions are retained.

## 1. Completed operator connection in this release

The separable set is the **trace-norm closed real convex hull** of normalized
actual product pure states in `FockTraceClass (iota × kappa)`. Product vectors
are constructed in the actual l2 Hilbert space, with literal product
coordinates, multiplicative norms and basis conjugation. A separate source
contract writes these coordinates and the closure again before proving
agreement with the implementation. No finite-support or finite-reference
restriction is introduced. In particular, the definition does not require a
countable product decomposition of every separable state.

The CFC square root of an arbitrary positive trace-class density supplies a
trace-norm convergent rank-one expansion. The squared column norms sum to one.
Normalizing nonzero columns proves that every density belongs to the closed
convex hull of pure states. These are ordinary pure states, not an asserted
product decomposition of an entangled or non-countably-decomposable state.
Pure-factor embeddings and their trace-preserving sandwich maps then prove
separability of arbitrary mixed local/reference product factors.

## 2. Full closed separability implies positivity of an existing PT

`SeparablePPT.lean` constructs, for every finite ket v_s, the actual bounded
finite-rank witness `(rankOne v_s v_s)^{Gamma_R}`. Its trace pairing with rho
is identified with the quadratic form of any bounded S satisfying the
literal reference-PT coefficient relation. Product-state positivity extends
through convexity and trace-norm closure by the bounded trace pairing. Hilbert
finite-ket density and boundedness of S finish the positivity proof.

Thus **separable rho implies S >= 0 for any existing bounded reference PT S**.
S is not required to be trace-class for this implication. Trace-class is
required only for the separate logarithmic-norm conclusion, where the
preserved Jordan theorem gives `log norm_1(S) = 0`. No global bounded PT map,
PT-continuity axiom, or convergence of the approximants' PT is used.

This proves actual nonseparability of the v25 noisy TMSV output for every
positive transmission, not merely violation of a covariance-matrix condition.

## 3. Actual all-reference EB for pure loss

For every trace-class input, the zero-transmission channel factors as the
vacuum pure state tensor its actual mixed reference marginal. This is an
operator identity proved from the previously constructed Kraus coefficients.
Compression of a positive output gives a positive marginal; the proved
factorization and trace preservation give marginal trace one. The arbitrary
mixed-product theorem proves reset separability for **all input densities and
all reference index types**, without Gaussianity, finite rank or a PT limit.

For positive transmission, the same source TMSV gives the converse obstruction.
Consequently the actual pure-loss channel is all-reference entanglement
breaking **if and only if eta = 0**. For the source's identical finite-energy
input `n > 0`, the actual output PT exists, is self-adjoint, trace-class and
trace one, and its logarithmic norm vanishes **if and only if the constructed
channel is all-reference EB**.

The threshold sets of zero logarithmic norm and EB are proved equal for an
arbitrary time-parametrized pure-loss family before their infima are taken.
This does not assert existence of a finite first time, and does not identify
the manuscript's general Gaussian `T_G = N_EB` clocks.

## 4. Actual local composition, EB stability and revival obstruction

`FockChannel` carries an actual complex-linear bounded trace-class map, its
positive trace-preserving extension to every reference, and literal product
compatibility. Neither separability preservation nor EB preservation is a
field. These are derived from product action, the positive-density expansion,
and trace-norm continuity on the closed separable set.

Composition is literal composition of the local maps and every reference
extension. Both post-processing and pre-processing preserve EB. An actual EB
revival excludes factorization by an intermediate channel in this interface.
The interface has a constructed identity and, more importantly, a **concrete
noisy pure-loss realization**. Its single-mode map is obtained through an
actual one-dimensional-reference isometry; its arbitrary-reference extension
is exactly the existing binomial pure-loss map. Product compatibility is
proved for every trace-class input using convergent Kraus coefficients.
The v25 bounded Heisenberg CP/normality and trace-duality theorems are retained.

This is not a construction of a general Gaussian MS/QSI channel, and does not
certify the manuscript's particular numerical finite-turn revival.

## 5. Previous completed work protected

All 1528 v25 audit targets remain. This includes the same CFC trace-norm
Banach/ideal/triangle/trace-pairing core; intrinsic mixed covariance and pure
inclusion; actual TMSV quadratures; signed spectral model operators; independent
unnormalized density/PT cutoffs; concrete noisy loss, duality and normality;
and the sharp actual MS matrix oscillatory-tail estimate. None is replaced by
a weaker definition, a fresh unconnected completion, or an assumed theorem.
The v25 status and fixed audit bytes are archived in `paper/history/`.

## 6. Remaining full-paper obligations

Actual mixed-output quadrature Hilbert-Schmidt images, the Gaussian X,Y/Weyl
action (including canonical pure loss), and the actual general noisy MS/QSI
Gaussian realization remain. General measure-and-prepare must include the
singular rank-one response layer, not just vacuum reset. The general Gaussian
finite-energy EB/zero criterion and general clock equality are therefore not
marked complete. Quantitative negativity still requires identification of
the actual PT with the spectral/Williamson/Weyl construction. The Gaussian
unitary for general positive h_S energy coordinates also remains.

Further source obligations remain: integer-order Hankel continuation through
orders 1 and 0, recurrences/Wronskian/normalization; finite-turn action,
connection, Hessian, turn rate, entropy mass, smooth completion and jets; and
certified actual ODE residuals, root existence/uniqueness/counts, interval
purity, quoted negativity/onsets and figures. The manuscript parameters and
initialization are not replaced by nearby examples. The literal finite-frequency
MS identity and two-integration-by-parts prose clarification remain tracked
separately from the already completed sharp matrix-tail estimate.

## 7. Verification scope and release policy

There are **120 new named audit targets in 9 new modules**, retaining all
1528 previous targets for **1648 total**. Six independent v26 source contracts
are compiled. There are **228 rooted project modules**, **230 Lean sources**
in proof-escape checks, **135 guard tests** (13 audit,119 claim/source,3 version),
**179 canonical equation labels**, and **198 registered claims**.
These are verification-scope counts, never paper-completion percentages.

Release acceptance requires `verification/review-v26-release/RESULT.json` to
have `passed=true` and `source_unchanged=true`, a successful complete library
build and the full fixed axiom audit. Only `propext`, `Classical.choice`, and
`Quot.sound` are allowed. The verifier hashes every source input before/after;
those bytes are compared with the final committed Git blobs before publishing.
Compilation reuses existing project and dependency caches: no project-clean
or dependency-cold build is claimed. Development compile attempts are not
substituted for the final immutable release run.

The workflow is unchanged: no ordinary-push/synchronize heavy job, one Ubuntu
job, exact-head checkout, project-only cache, concurrency protection, full
audits, 30-minute maximum. Publication is one consolidated push and at most
one new hosted exact-head request; the actual hosted result belongs on PR #3.
The earlier v25 Actions #35 is not evidence for this new revision. Billing
records are not accessed and no exact monetary cost is claimed. Main remains
unmerged.

Canonical manuscript SHA256:
`1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`.
Requested Drive manuscript SHA256:
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
Both manuscript versions, bibliography, toolchain, mathlib pin and workflow
remain byte-identical to v25.

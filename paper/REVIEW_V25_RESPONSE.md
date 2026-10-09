# Response to external review v17 — repository release v25

The actual public base at task start was v24
`3b3ca5ed6acf4e7fb344f0cddbb80640479e8d6a`, not the v23 revision seen by the
external review. V24 had been committed and published after the review, but
had not received a new hosted integration run. The independent review's fresh
1357-target audit and 272-input comparison are preserved as review evidence;
they are not counted as new v25 executions. The v25 release has its own complete
verification and requires a new exact-head hosted run.

## Completed foundations are preserved, not redesigned

The domain-safe CFC trace norm, basis independence, actual Jordan positivity/log
criterion, actual pure TMSV quadratic covariance, two separate cutoff limits,
actual unitary outputs and direct sharp MS matrix remainder are retained. Earlier
physical MS/BD uniform families, retained environment, canonical noninteger
Hankel certificates/open region, source resolvent and Bures/probability results
also remain unchanged. No prior mathematical module is edited except the
AllResults import aggregator. The new work uses those results rather than
replacing them with proxy matrices or input assumptions.

## General trace-class API connected to the existing norm

The actual polar contraction and Hilbert-Schmidt factorization give the norm
triangle and two-sided ideal bound for the SAME CFC trace norm. The subtype now
has the complex normed-space structure, complete trace norm, actual finite-rank
nuclear approximants and continuous bounded trace pairing/cyclicity. Completeness
is obtained from operator-norm limits and finite-diagonal lower semicontinuity;
there is no disconnected completion. The false Loewner inequality
`abs(A+B) <= abs(A)+abs(B)` is not used. No Norm instance is assigned from the
raw totalized selector to all bounded operators.

The recovered unpublished foundation files were copied to a separate release
worktree, inspected, compiled and connected to the new channel construction.
The original interrupted worktree was not reset or overwritten.

## Mixed covariance is an extension, not a weakened pure predicate

`MixedCovariance.lean` uses actual Hilbert-Schmidt images of
`(R_i-d_i)sqrt(rho)`, with trace-class/positive/trace-one state, quadrature domains,
centered first moments and Hilbert-Schmidt Gram entries. The old pure predicate
is unchanged and implies the new predicate. The same state and mean determine
a unique covariance.

**Uncompleted connection:** the intrinsic quadrature/HS images and Gaussian
covariance formula have not yet been constructed for the pure-loss mixed output.
The familiar X=sqrt(eta)I, Y=(1-eta)I/2 data are therefore NOT assigned to the map
and then called a proved Gaussian-moment correspondence. This remaining layer
is explicit in the acceptance matrix.

## Actual pure-loss channel and both operator directions

The binomial Fock isometry acts on a system together with an arbitrary reference
basis index type, leaving that reference untouched. The environment is the final
coordinate. Its Hilbert norm is proved from the binomial theorem for every
eta in [0,1], including the two endpoints. Actual Kraus maps are coordinate slices
of that isometry.

A general partial trace is constructed by a trace-norm summable series on EVERY
trace-class input. Hilbert-Schmidt factorization and double Parseval prove the
sum of term norms is at most the input norm. The resulting bounded map is
positive and trace preserving. The pure-loss Schrödinger map is the composition
of actual isometry pushforward and this partial trace, so it is not a structure
with an unproved channel-existence field.

The Heisenberg direction is a separate bounded map on bounded observables. The
actual tensor amplification and compression give trace duality, unitality,
operator-norm contraction and complete positivity at every finite operator-block
size. Both Hermitian symmetry and nonnegative quadratic forms on all Hilbert
vector tuples are included in the block criterion; accretivity alone is not
called positivity. Normality is proved for every net in the explicitly stated
trace-pairing ultraweak topology using the actual bounded predual. The tensor
amplification also has mathlib's native CP star-homomorphism implementation.

## Same source TMSV: actual noisy output, PT and finite-ket witness

The source n>0 TMSV is passed through the constructed map, with
lambda=sqrt(n/(n+1)). Its existing trace-class PT is passed through the SAME map.
The actual summable Kraus coefficients prove the reference-PT relation between
these two output operators. Self-adjointness and trace preservation of that PT
are derived separately. No global trace-norm-continuous partial transpose is
introduced.

The actual output PT compression on |0,1>,|1,0> is

    (1-lambda^2) [[lambda^2(1-eta), lambda sqrt(eta)],
                  [lambda sqrt(eta), 0]].

The literal finite Hilbert vector v=sqrt(eta)|0,1>-lambda|1,0> has expectation

    <v,Tv> = -(1-lambda^2) eta lambda^2(1+eta).

It is negative for every eta>0 and lambda in (0,1). The actual PT is self-adjoint,
trace-class and trace one, so the completed Jordan theorem yields positive
actual logarithmic trace norm. No general Williamson/spectral negativity theorem
or covariance assignment is used. An actual density minor additionally proves
that for 0<eta<1 the output has no rank-one representation, so this update is
not restricted to the unitary endpoint and cannot reuse HasPureFockCovariance
as its noisy-output premise.

The two original UNNORMALIZED cutoffs keep trace 1-lambda^(2K). The state and PT
output differences have separate bounds 2lambda^K and
2[(1+lambda)/(1-lambda)]lambda^K, respectively, and both converge in the actual
Banach trace norm. At eta=1 the channel is identity on all trace-class/reference
inputs. At eta=0 its coefficients are vacuum reset times the actual reference
marginal; the TMSV PT is identified with a positive diagonal operator. Thus the
actual log-zero criterion for this family is `log norm_1(outputPT)=0 iff eta=0`.

This is NOT relabeled the general Gaussian all-reference EB theorem. The reset
case is also not substituted for det X=0, rank X=1 Gaussian observables.

## EB-zero route and remaining source obligations

The bounded trace pairing, complete trace norm and domain-safe PT transport now
supply more of the foundation needed for the review's zero-first EB route. The
closed convex separability predicate, finite bounded-witness closure proof,
actual measure-and-prepare construction including singular rank-one response,
positive-PT moment/uncertainty bridge and threshold-set equality T_G=N_EB remain.
They are not inferred from the particular pure-loss finite-ket witness.

General noisy Gaussian/Weyl output moments, the actual MS/QSI noisy realization,
Williamson identification of arbitrary output PT, quantitative negativity values,
general h_S energy coordinates, integer Hankel orders1/0, finite-turn geometry
and jets, actual ODE residual enclosures and every quoted numerical/figure claim,
and actual CPTP/EB post-processing and CP-indivisibility remain separate.

## Manuscript proof clarification (documented, not silently applied)

The review correctly accepts the direct second matrix integration by parts and
its 1/4 inverse-square bound. It is not reopened because it differs from the
proposed six-frequency route. The fixed manuscript still has a one-IBP prose
explanation that by itself does not justify the claimed inverse-square scalar
remainder. The following is a precise proposed clarification; the fingerprinted
canonical manuscript and its source mappings have NOT been changed here.

For positive u set F_j(u)=exp(i omega u)u^(i beta-j). Then

    F_j' = i omega F_j + (i beta-j)F_(j+1).

Use the corrected primitive

    Q = F_1/(i omega) - (i beta-1)F_2/(i omega)^2,
    Q' = F_1 - [(i beta-1)(i beta-2)/(i omega)^2]F_3.

Its endpoint at infinity vanishes. The last term is absolutely integrable,
whereas F_1 need only be conditionally integrable. Hence the actual conditional
integral is -Q(X) plus the corresponding F_3 remainder integral. For |omega|=2
and |beta|<=B, the second boundary and remainder give

    | integral_X^infinity F_1 + F_1(X)/(i omega) |
      <= (B+1)/(4X^2)+(B+1)(B+2)/(8X^2)
      = (B+1)(B+4)/(8X^2).

This explains the second integration by parts already formalized. The literal
finite-frequency coordinate identity elsewhere in the fixed source remains an
independent small source item; it is not needed to invalidate or replace the
completed direct matrix estimate.

## Verification and publication contract

Six independent v25 specifications describe the actual CFC Banach core, intrinsic
mixed covariance inclusion/uniqueness, literal binomial map with both bounded
directions and normal CP/TP, same source TMSV output/PT/NPT/mixedness, both cutoffs,
and endpoints/log-zero. All 1357 prior targets are retained and 171 named targets
are added, for 1528. The root contains 219 project modules, the escape audit sees
221 Lean sources, and 115 tests (13+99+3) run through unchanged verification gates.
The registry has 179 canonical equation labels and 190 claims. These are scope
counts, not paper-completion percentages.

The final release result is `verification/review-v25-release/RESULT.json`, with
all raw logs and exact immutable source-input fingerprints. Publication requires
all stages successful and source_unchanged=true, then comparison with the new
Git blobs and one non-force batched push. A new exact-head hosted integration
run is requested once; its actual result is recorded on PR #3. Prior v23 #34
is not used as v25 evidence. Incremental/project and mathlib cache reuse are
reported explicitly, not described as a project-clean or dependency-cold build.

The workflow remains single-Ubuntu, exact-head, project-only cache, concurrency
cancellation, all proof/provenance gates and a 30-minute limit, with no ordinary
push/synchronize trigger. No billing records are accessed and no dollar cost is
inferred. Main is not merged. Full-paper completion remains false.

# Response to external review v16 — repository release v24

Base: `0286d04afca06c0fd1b121e2f59976b5ac6fbc36`, branch
`formalize/unified-manuscript`, PR #3. The established v23 physical MS/BD family,
retained environment and actual infinite TMSV input/PT remain intact; all 1200
baseline audit targets are preserved. The requested Drive source was fetched
again and matches the registered source snapshot. The attached 13-case algebra
script was rerun separately; its successful finite algebra checks are not Lean
proofs and are not counted among the 90 repository guard tests.

## Review section 2: guard the actual trace-norm domain

Implemented in `Bosonic/TraceDomain.lean`, `TraceJordan.lean` and
`TraceControl.lean`. The typed subtype carries the actual IsFockTraceClass
certificate, while the extended ENNReal selector retains infinity. The
infinite identity regression is proved literally: not trace class, raw
fockTraceNorm zero, extendedFockTraceNorm infinity. The old domain-correct TMSV
results are not declared erroneous, and the raw selector is not made a Norm
instance on all bounded operators.

Actual CFC square roots, Parseval and nonnegative double sums establish
basis independence of the positive extended trace, the trace-class domain and
the finite norm for arbitrary complete orthonormal bases. Faithfulness, scalar
compatibility, positive-cone additivity/monotonicity and actual CFC Jordan
components are proved. A complete-basis extension containing any chosen unit
vector proves operator-norm domination by the finite trace norm. For an actual
self-adjoint trace-class trace-one operator, norm one iff positivity and the
corresponding zero/positive logarithmic-norm criterion are now proved.

The full GENERAL triangle inequality, two-sided ideal bound, finite-rank
density and Banach completeness are NOT asserted. The API item is partially,
not wholly, completed. No missing property is supplied by an instance field
without a proof.

## Review section 3.1: actual cross covariance and the energy convention

`Bosonic/TMSVQuadratures.lean` defines the canonical ladder/quadrature sparse
coordinate graphs, constructs their actual l2 images on the same infinite
Schmidt vector and proves uniqueness on the domains. The shifted Hilbert
vectors are orthogonal and have squared norm n+1. This yields the actual cross
quadratic form and its absolutely convergent series

    <a_S^* psi,a_R psi> = sum_k (k+1)c_k c_(k+1) = sqrt(n(n+1)).

Zero first moments and all sixteen real quadratic-form covariance entries are
computed. `Paper/OperatorSourceBridge.lean` identifies them with the existing
`tmsvCovariance n` and ties the result to the SAME sourceTMSV density operator.
No second moments are inferred merely from trace-class membership, and no
bounded annihilation operator is introduced.

The isotropic oscillator reference Hamiltonian is evaluated from the actual
q/p forms, giving excitation n omega. This covers the reference used in the
finite-turn example and does not identify it with the instantaneous coupled
Hamiltonian. The implementing Gaussian unitary for a general positive h_S
remains separate. The current actual covariance target uses the positive-
Schmidt n parametrization; it does not silently certify an unimplemented
hyperbolic squeezing-coordinate transformation for every signed s_T.

## Review sections 3.2–3.3: actual channels and both output limits

`Bosonic/UnitaryChannels.lean` constructs actual Hilbert-unitary conjugation,
completely positive at all finite matrix amplifications, with supremum
preservation/normality and trace preservation for arbitrary positive
trace-class inputs. Trace-class membership and norm invariance follow from the
actual CFC absolute value and the proved basis-independent trace.

`Bosonic/FockPhases.lean` constructs genuine unitary inhabitants by bounded
pointwise multiplication, including local system action with identity on
EVERY reference index type. It proves the exact arbitrary-input matrix-unit
coefficient action. The number-phase family is U_z|k,l>=z^k|k,l>, norm(z)=1.
This is not merely a conditional field listing a hypothetical channel.

The actual TMSV output of this channel has canonical unbounded quadrature
images, zero means and all covariance entries. The source response is
X=[[Re z,-Im z],[Im z,Re z]], Y=0; the same actual output covariance is identified
with the one-sided source matrix formula. Its reference PT is a constructed
self-adjoint trace-one trace-class NPT operator with exact trace norm
(1+lambda)/(1-lambda).

`Bosonic/RankTwoTrace.lean` computes the actual CFC absolute value of an
orthogonal pure-state cutoff difference, proving norm_1(rho-rho_K)<=2lambda^K
without assuming the general trace-class triangle inequality.
`TMSVCutoff.lean` connects that bound to the actual unnormalized Schmidt
cutoff, independently of the preserved PT error
A^2(2lambda^K-lambda^(2K)). Both limits are proved separately.

`reference_partial_transpose_two_trace_limits` uses both domain certificates
and both trace-norm limits, derives the two operator limits, and passes the
finite-cutoff matrix-coefficient PT relation to the limit. It is a closed-graph
result, not a globally bounded PT map. `TMSVPhaseCutoff.lean` ACTUALLY applies
this theorem to the concrete phase-channel output and its two transported
cutoffs. It preserves trace(rho_K)=1-lambda^(2K), not a renormalized cutoff.

This closes a real unitary/phase output application, not the generic noisy
Gaussian channel requirement. The physical MS symplectic-unitary lift,
Gaussian environment and partial trace, general Weyl action, arbitrary noisy
X,Y (including rank-deficient responses), normal CPTP tensor extensions in
that generality, and generic output moment/characteristic-function bridges
remain. An arbitrary-reference unitary map is not an all-reference EB proof.

## Review section 4: signed geometric operators and actual log norms

`Bosonic/SignedDiagonal.lean` constructs signed absolutely summable diagonal
operators and proves that their ACTUAL CFC absolute value is diag(abs weights).
The proposed G_nu has trace one, trace-class norm max(1,1/(2nu)), is positive iff
nu>=1/2, and has the natural-log norm max(0,-log(2nu)). Below half it is not a
positive density operator. The actual two-mode diagonal product and its norm
product/log sum are also proved.

The Gaussian characteristic functions of G_nu, actual Williamson-unitary
implementation and uniqueness needed to identify generic physical output PTs
with these signed products remain. Neither an unconstructed output nor its
negativity is defined by the desired spectral expression. The generic output
spectral-bridge flag therefore remains false.

## Review section 5: full EB and clocks remain a separate acceptance layer

Actual weakly normalized POVMs, state-weighted trace-class output integration,
and arbitrary-reference separability in the trace-norm closed convex hull of
product states are not completed. The already-proved matrix split is not
relabeled as a measure-and-prepare map. No operator-norm Bochner integrability
condition is imposed on a nonintegrable phase-space POVM density. The proposed
threshold-set equality and extended-infimum clock identity T_G=N_EB remain
false completion flags until their real operator links are supplied.

## Review section 6: actual sharp MS remainder by a direct matrix proof

The needed actual-kernel remainder is closed by a different proof: second
integration by parts on the actual ordered matrix kernel rather than by first
formalizing all six complex coefficients. With C(J)=J K_BS-K_BS J, F'=K and
K'=-4F, the second bounded primitive F2=K/4-r C(K)/8 has derivative
-F+(r/2)C(F). Its dressed x^-2 boundary differentiates to the OLD differentiated
remainder plus an absolutely integrable x^-3 remainder.

Continuity, finite/infinite integral conversion, integrability of the new
remainder, its exact inverse-cube integral and the vanishing boundary are all
proved. Uniqueness connects the result to the EXISTING improper selector and
OLD msBoundaryTerm. The independent physical-parameter contract gives

    norm(old actual MS improper integral + old boundary)
      <= (1+R/2)(R+1)(R+4)/(4X^2),

for R>=0, abs(r)<=R, X,xStar>0. This improves the review's safe factor 1/2 and
requires no common upper bound on xStar. Absolute integrability is never
claimed for the original oscillatory 1/x kernel.

The literal six-frequency coordinate identity is NOT implemented or assumed;
its explicit flag remains false. The sharp remainder for the original matrix
kernel is nevertheless proved by this independent route. The old sharp scalar
theorem and original sign/order conventions are preserved.

## Review sections 7–8: remaining claims, evidence and cost

The noninteger Hankel certificates/open regions remain established. Integer
orders 1 and 0 with the correct continuation/recurrence/Wronskian still need a
separate connection. Finite-turn action/geometry/jets and actual-generator ODE
enclosures/root counts/purity/numerical output values/figures remain separate.
Input/reference truncation alone does not make a generic system output finite
dimensional. No quoted numerical figure claim is closed by an operator identity.

The new release has 157 named theorem/lemma audit targets in fourteen modules
and seven independent source contracts. All 1200 earlier targets remain, for
1357 total. There are 199 modules, 201 audited Lean sources, 90 guard tests,
179 canonical equation labels and 179 registered claims. Twenty-three new
mutation tests protect the domain, source covariance, actual CP/normality,
arbitrary reference, signed branch, two limits, unnormalized cutoff and old
MS kernel/boundary, while rejecting promotion of still-unproved general claims.
The tests supplement the independent Lean proofs; counts are not completion
percentages.

The release verifier records unchanged source fingerprints, all 12 stages and
complete axiom logs in `verification/review-v24-release/`. Publication requires
all stages and the fixed 1357-target kernel audit to pass with only propext,
Classical.choice and Quot.sound. The actual published Git tree is rechecked
against those source bytes. Existing project/mathlib artifacts may be reused;
this is not a claim of a project-clean full-paper or dependency-cold build.

The workflow remains unchanged: no ordinary push/synchronize trigger, one
Ubuntu job, exact-head checkout, project-only/mathlib caches, concurrency
cancellation and a 30-minute cap. Changes are batched into one non-force
source/evidence push and at most one new exact-head hosted integration request.
Its real outcome is recorded on PR #3; baseline #34 is not reused as new-head
evidence. Billing records are not accessed. Main is not merged.

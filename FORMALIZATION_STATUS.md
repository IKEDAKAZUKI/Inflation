# Formalization status — review v29

**Full-paper formalization is not complete.** This revision starts from
published v28 `e11ff33229905279b5d70da136283d96f3c84361` and responds to external
review v19. The successful v28 Actions #38 is baseline evidence only.
The exact new-head release evidence is recorded separately, not inferred here.

## 1. Actual Hilbert–Schmidt partial transpose

`HSNormBounds.lean` connects the original CFC trace class to Hilbert–Schmidt
operators and proves `operator norm <= HS norm <= trace norm` on the correct
domains. `HSPartialTranspose.lean` permutes the four actual Fock coefficients,
constructs conjugate square-summable rows, and uses the existing row operator
construction to produce a BOUNDED operator. Literal partial transpose, exact
HS isometry, involution and commutation with adjoints are proved.

`CanonicalPartialTranspose.lean` applies this construction to every original
trace-class input. The resulting continuous linear map has codomain B(H),
not trace class. Its norm chain is

    ||PT(T)||op <= ||PT(T)||HS = ||T||HS <= ||T||1.

Differences obey the corresponding trace-norm-to-operator-norm Lipschitz bound.
This does not assert S1-to-S1 continuity or that a finite-energy state's PT
is always trace class. The earlier obstruction to global S1-to-S1 continuity
remains unchanged. The paper's spectral-norm notation is not reused for HS.

## 2. Closed separability and witnesses without an external PT

Trace-norm-closed separability implies positivity of the canonical bounded PT
using the existing closed-separability theorem. No countable product-state
decomposition is imposed. `CanonicalPPTWitness.lean` consequently returns
nonseparability of the SAME actual finite-energy density from a violated PT
uncertainty matrix or the root-free source witness, without receiving a PT
operator as an input. The source Schur necessary threshold also follows from
closed separability without an external PT argument.

For GENERAL X,Y, the SAME density's covariance identification with the source
TMSV output remains an explicit hypothesis. This revision does not silently
turn that hypothesis into a construction of a general Gaussian channel.

## 3. General local-channel partial-transpose transport

`TraceMatrixUnits.lean` proves trace-norm convergence of rank-one finite-ket
approximations and that continuous trace-class maps are determined by their
finite Fock matrix units. `ReferenceBlocks.lean` derives off-diagonal reference
product action by complex polarization and constructs actual trace-class
reference blocks. `LocalChannelPartialTranspose.lean` then proves block
naturality and

    PT((C tensor id)(T)) = (C tensor id)(S), when S is a trace-class PT of T.

Both T and S remain in the original trace-class domain. Equality with the
canonical output PT is proved. This uses coefficient blocks, polarization and
trace-class density, not a globally continuous S1-to-S1 PT or the specific
rectangular-cutoff bound suggested as an optional route in the review.

## 4. Jordan contraction and the SAME source TMSV output

`PositiveMapTraceNorm.lean` derives preservation of trace norm on positive
inputs and contraction on self-adjoint inputs from the original CFC Jordan
parts and positivity/trace preservation of the actual map. No Gaussianity,
contractivity field or invalid noncommutative absolute-value inequality is used.

`LocalChannelTMSV.lean` applies ANY actual local channel to the original source
TMSV and its already proved trace-class PT. It constructs the same output's
trace-class PT, proves self-adjointness and trace one, and derives

    1 <= ||T_out||1 <= (1+lambda)/(1-lambda), lambda=sqrt(n/(n+1)), n>0.
    log ||T_out||1 = 0  iff  the canonical PT of the same output is positive.

Actual all-reference EB implies this zero test. The general Gaussian converse
is NOT proved here. The qualitative test is not the quantitative Williamson
formula for logarithmic negativity. No finite-energy output hypothesis is
needed for this generic local-channel PT result.

## 5. Actual logarithmic PT-norm monotonicity and revival

`LocalNegativity.lean` derives local logarithmic trace-norm contraction on the
actual trace-class PT graph. The original source TMSV is fixed through actual
map composition; its logarithmic PT norm cannot increase under local
post-processing and a zero remains zero. An actual CP-divisible channel family
has an antitone diagnostic, so any strict revival excludes CP divisibility.
This does not assume PPT implies separability, does not prove the general
Gaussian EB converse, and does not certify the original plotted revival.

## 6. Preserved work and remaining full-paper obligations

All prior mathematical modules are retained. Theorem 2's L1/absolutely-continuous
solutions, the same BD and retained-environment families, sharp actual MS
remainder, completed QSI probability/finite-time analysis, weak CCR, actual
uncertainty, positive-PT moments, actual all-finite-energy pure-loss covariance,
and existing all-reference pure-loss EB/post-processing remain in place.

Pending: actual bounded Weyl operators with their original quadrature connection,
strong continuity and characteristic uniqueness; general actual Gaussian/MS/QSI
maps with the original retained environment; all-reference measure-and-prepare
including singular rank-one response; general finite-energy EB converse and
clock equality; quantitative Gaussian spectral/Williamson negativity; general
positive h_S Gaussian-unitary coordinates; integer Hankel continuation through
orders 1 and 0 and normalization; complete finite-turn action/connection/Hessian/
jets; original ODE enclosures, root existence/uniqueness/counts, interval purity,
and all original numerical/figure certifications. Original preparations and
numerical parameters are unchanged. The optional quantitative cutoff graph-tail
lemma and the review's infinite-series counterexample are not newly proved.

## 7. Verification, provenance and cost

The 1871 v28 fixed audit targets are archived and retained; 100 named declarations
in eleven new modules, including ten independent source-facing contracts, bring
the target set to 1971. Counts include definitions and are not paper completion
percentages. The claim registry has 222 entries; registration is not a proof of
every original claim. All old scope/provenance/audit validators and tests are retained. The two
claim dispatchers additionally execute 49 new v29 scope-mutation tests and
ten frozen source-facing proposition checks; these are not kernel proofs.
The total guard execution count is 270, including repeated provenance checks.

The release authority is `verification/review-v29-release/RESULT.json` with its
raw logs. Publication requires all twelve stages, `passed=true`, unchanged source
inputs, all-module compilation, all-target kernel axiom checks and exact Git-blob
comparison. Only propext, Classical.choice and Quot.sound are allowed. Development
failures and LSP diagnostics are retained separately, not passed off as release
verification. The isolated cache uses the same nine checked dependency pins;
this is an incremental build, not a cold rebuild.

Raw/canonical manuscripts, references, dependency pins and workflow are retained.
The original Drive metadata was rechecked: manuscript.tex, 102080 bytes, last
modified 2026-09-10T18:14:05.273Z. No new manuscript download is claimed. The latest
feedback's exact attachment fingerprint is in `paper/REVIEW_V29_INPUTS.json`.

The publication policy remains one consolidated non-force push and at most one
new-head integration request. Ordinary push/synchronize does not start heavy CI.
Exact-head checkout, one Ubuntu job, project-only cache, concurrency protection,
the thirty-minute cap and all existing proof/source gates are unchanged. Actual
commit/run/outcome are recorded on PR #3. No billing amount is inferred and no
merge to main is performed.

Finalization recovered an unpublished ten-module candidate (88 targets), preserved
a backup and added eight mathematical theorems plus two checked contracts
(12 targets). The final release must verify the combined sources afresh.

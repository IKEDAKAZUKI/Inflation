# v48. Authoritative latest-PDF analytic core

The current source is the attached 21-page PDF **No Unique Quantum-to-Classical
Transition: Inflationary Perturbations as Quantum Channels**, by Kazuki Ikeda
and Yaron Oz. See `paper/LATEST_PDF_SOURCE_V48.json` for its exact identity.
Theorem 1, Theorem 2 and their analytic prerequisites are addressed by
`Mukanov.Paper.LatestPDFCore`. Full types are in `LatestPDFCoreSpec.lean`.

The matching-source verification and separate completion flags are recorded in
`verification/review-v48-final-core-r1/RESULT.json`. Scope and proof changes are
in `paper/REVIEW_V48_RESPONSE.md`. Whole-paper completion remains false.
No new hosted CI is requested. Earlier numerical certificates, source
registries, pins and workflows are preserved.

## Preserved v47 and earlier status

# Current original observation certificate, v47

Full paper completion remains **false**.

The same original finite-turn model now has a closed certificate on
`Icc (finiteN originalFiniteTurn.epsilon 20) 6`. Its reference still starts at
xi=250 and its entropy marginal is retained at xLambda=20. The exact observation
interval has two response roots, a complete sign chart, EB on the closed
between-root interval and strictly decreasing actual reference operator purity.
At N=6 and n=1/5, the actual source-output PT logarithmic norm lies in
(0.065,0.075). The preserved endpoint operator purity lies in (0.3995,0.4005).
The original early transient at N=-441/80 has a positive purity derivative,
so monotonicity from the initial surface is explicitly disproved.

The main theorem is `Mukanov.Bosonic.original_finite_turn_observation_separation`.
See `paper/REVIEW_V47_RESPONSE.md`, `paper/REVIEW_V47_ACCEPTANCE.json`,
`paper/REVIEW_V47_SOURCE_MAP.json` and `paper/NEXT_AFTER_V47.md`.
The derived manuscript and exact patch are under `paper/revisions/`.
The original manuscript, Theorem 2 and all physical preparations are retained.

The validation scope adds 45 rooted modules, 28 complete-type propositions,
149 kernel-checked observation windows and 670 selected audit declarations.
There are 6,970 selected audit targets and 65 mandatory guard suites. Counts
are verification scope, not paper-completion percentages.
The immutable final local result is recorded under
`verification/review-v47-final-local-r1/RESULT.json` after all checks complete.

The previous hosted run 37737389161 was cancelled before its audit.
This revision requests zero new hosted jobs. Local verification and any
matching-head hosted result are separately identified in PR 3.
Lean/mathlib pins and existing workflows are preserved.

## Preserved historical status

# Current original-source formalization status, v46

Full paper completion remains **false**.

The original finite-turn model now has 618 kernel-checked rational ODE cells,
exact joins, validated inverse/residual and elementary-function error bounds,
two rational brackets with unique roots inside them, a strictly positive
actual n=1/5 late entanglement witness at N=6, and the original endpoint
operator-purity window 0.3995 < gamma_S(6) < 0.4005. The earlier actual channel
is EB and the later one is not EB, proving physical-domain CP indivisibility.
Original xi=250, xLambda=20, model parameters, reference and channel are retained.

Root exclusion outside the two brackets and whole-interval purity monotonicity
remain open. The explicit approximately 0.07 negativity rounding and full figures,
metaplectic strong/domain/generator results, integer Hankel continuation and
covariant action/geometry are also remaining obligations.

The verification scope is 67 new modules, 26 independent propositions,
1738 new named audit declarations and 6300 total targets in 18 generations.
All 61 suites are mandatory. Counts describe verification scope.
The successful current 618-cell compilation is preserved and checked by hashes.
The final release verifier reruns the complete project, guards and audit.

See `paper/REVIEW_V46_RESPONSE.md`, `paper/REVIEW_V46_ACCEPTANCE.json`,
`paper/REVIEW_V46_SOURCE_MAP.json`, `paper/REVIEW_V46_CELL_DATA.json` and
`paper/NEXT_AFTER_V46.md`. Final local evidence belongs under
`verification/review-v46-final-local-r1/`. Matching-head hosted completion
is recorded in PR#3 after artifact validation.

## Preserved historical status

# Current formalization status, v45

Full paper completion remains **false**.

The original finite-turn construction is preserved. This revision adds an
exact time-integrated residual-envelope bound, its application to the same
reference initialized at x_i=250, covariance error transfer through N_f=6,
and exact scalar composition of finite-cell error budgets.

Four new Lean modules and ten complete source propositions contribute 36 named
audit declarations. The full target set has 4,562 declarations and all 57
mandatory guard suites. These counts describe verification scope.

The original Lean workflow is byte-preserved. A separately activated disk-safe
copy keeps all verification steps and prepares only the disposable hosted runner.
Its explicit activation label is `lean-disk-safe`.

See `paper/REVIEW_V45_RESPONSE.md`, `paper/REVIEW_V45_ACCEPTANCE.json`,
`paper/REVIEW_V45_SOURCE_MAP.json` and `paper/NEXT_AFTER_V45.md`.
The local release receipt is under `verification/review-v45-final-local-r1/`.
PR #3 records the exact published head and matching-head hosted verification.

The integral bound uses a continuous certificate envelope. Numerical roots,
whole-interval purity signs and quoted figure values remain separate enclosure
obligations. Regular metaplectic lifts and generator domains, integer Hankel
continuation and complete covariant geometry also remain explicitly tracked.

## Preserved historical status

# Current original-source formalization status, v44

Full paper completion remains **false**.

The original finite tanh turn now has a proved zero ultraviolet limit and a
separate finite-surface Hamiltonian IVP. That construction starts at the
original x_i=250 vacuum and retains the same reference entropy marginal at
xLambda=20. The original all-input replacement Weyl law, finite-energy mixed
moments, same-PT logarithmic negativity, EB criterion and actual reference
purity are connected to that same constructed solution.

The actual x(N) orientation and classical e-fold ODE are derived. Relative
ODE residuals have a proved constant-cell Gronwall bound and covariance-error
transfer. Stable same-PT frequency evaluation and the actual trace-purity
derivative are available. Scalar-phase generator ambiguity has an exact
Hilbert-space regression. Original numerical enclosures and a phase-fixed
global metaplectic generator/domain remain separate obligations.

There are 14 new rooted modules, 83 independent full-type propositions,
279 new selected audit declarations and 4526 total declarations in sixteen
fixed audit generations. All 50 prior suites and three new suites are
required. These counts describe verification scope.

See `paper/REVIEW_V44_RESPONSE.md`, `paper/REVIEW_V44_ACCEPTANCE.json`,
`paper/REVIEW_V44_SOURCE_MAP.json` and `paper/NEXT_AFTER_V44.md`.
The immutable final local receipt is
`verification/review-v44-final-local-r1/RESULT.json`.
Hosted evidence is recorded for the exact published head in PR 3.

## Preserved historical status

# Current original-source formalization status, v43

Full paper completion remains **false**.

This revision adds an actual implementer for every original Sp(4,R) matrix,
constructive Williamson diagonalization of the same trace-class operator,
exact original-source PT logarithmic negativity, actual Gaussian operator purity,
and original MS Hilbert frames, BD and finite-surface densities, retained entropy
marginals and all-input replacement-channel Weyl laws. The global locally-L1
construction retains the original covariance state-limit scope.

The validation scope is 29 new rooted modules, 46 independent original-source
propositions, 351 new selected audit declarations, 4247 total selected audit
targets and 50 guard suites. These are validation counts.

See `paper/REVIEW_V43_RESPONSE.md`, `paper/REVIEW_V43_ACCEPTANCE.json`,
`paper/REVIEW_V43_SOURCE_MAP.json` and `paper/NEXT_AFTER_V43.md`.
The immutable final local release record belongs under
`verification/review-v43-final-local-r2/`. Hosted completion is recorded for the
matching exact head in PR 3 after artifact validation.

Strong continuity and generator domains, integer Hankel orders, finite-turn
geometry and jets, and original numerical/figure certificates remain open in
this repository. The original MS-specific pointwise construction is on its
proved tail domain. The generic locally-L1 construction covers all positive
scales. Their specific finite-turn background instantiation remains separate.

The same original one-mode curvature and entropy marginal purities are proved in
`OneModePurity.lean` and `ActualMarginalPurity.lean`, including BD and finite-surface
MS references. Completed R1 evidence is retained with an exact source snapshot.
R2 freshly builds the three additions and reruns the complete build, guards and audit.

## Preserved historical status

# Current additive unit — review v42

The original actual Gaussian channel now has an all-rank mixed-input moment law.
Output finite energy, original square-root quadrature graphs, intrinsic means,
full covariance and spectral energy are derived from its bounded Weyl law.
The same raw and positive-h_S-prepared source outputs are retained. The original
signed Gaussian operators now have their all-positive-parameter Weyl laws,
including subvacuum signed branches. The actual PT characteristic follows from
two separate trace-class cutoff limits. The same real output covariance and its
reference-momentum reversal are positive definite, including singular noise.

An explicit actual QND shear/vacuum dilation gives nonzero rank-one added noise.
Five constructed boundary types have the new mixed-output law. Its singular-noise
NPT regression also has a positive-definite real reversed covariance.

See `paper/REVIEW_V42_RESPONSE.md`, `paper/REVIEW_V42_ACCEPTANCE.json`,
`paper/REVIEW_V42_SOURCE_MAP.json`, `Mukanov/Paper/ReviewV42Spec.lean`, and
`Mukanov/Paper/ReviewV42OperationalSpec.lean`. All 22 new modules are rooted.
There are 33 independent source propositions and 276 new audit declarations,
for 3,896 fixed targets. All 44 prior suites and three new suites are mandatory.
Completed immutable local receipts and matching-head CI establish release status.

**Full-paper formalization remains incomplete.** The general actual two-mode
implementer, original MS reference dynamics, quantitative Williamson/PT norm
identification, and remaining original domains/numerical certificates are listed
in `paper/NEXT_AFTER_V42.md`. The all-rank original output moments are closed.
Counts and dependency audits are distinct from completion percentages and
independent alternative kernel replay.

---

## Historical v41 and earlier status

# Current additive unit: review v41

General positive-definite `h_S` now has an actually constructed Fock-unitary
preparation, derived mixed-input energy transport, the original ground-form
bound and prepared-vacuum attainment, exact finite excitation `n sqrt(det h_S)`,
and a same-actual-output all-rank EB/NPT test inside every positive finite budget.
Exact-zero event sets and extended clocks equal those of the original channel.
The non-diagonal `[[2,1],[1,2]]` regression retains actual NPT at unit budget.

See `paper/REVIEW_V41_RESPONSE.md`, `paper/REVIEW_V41_ACCEPTANCE.json`,
`paper/REVIEW_V41_SOURCE_MAP.json`, and `Mukanov/Paper/ReviewV41Spec.lean`.
There are 8 new modules, 18 independent propositions, and 102 new audit declarations
(3,620 total fixed targets). All 41 previous guard suites and 3 new suites are
mandatory. Completed exact-source local receipts and matching-head CI are the
release evidence; audit counts are not completion percentages.

**The entire paper is not yet fully formalized.** Remaining original obligations
are listed in `paper/NEXT_AFTER_V41.md`. In particular, a quantitative Williamson
formula, general MS Fock dynamics, and full singular-output moment identification
are separate from the exact-zero result. Ground/form claims use the stated finite
two-mode Fock-energy domain. Positive-budget probe tests retain `E > 0` and `n > 0`.

---

# Review v40: sharp rank-one Gaussian channels and all-rank exact zero tests

The original nonzero rank-one response now has an onto Fock-to-real-L2 realization, a genuine sharp PVM with weak and strong countable additivity, the original Weyl Fourier law, and an actual normalized measurement-and-preparation integral on every complex trace-class input and every reference. The pure noise boundary and a nonreset rank-one example are retained. Literal Theorem 1 includes det X=0.

The same actual Gaussian channel satisfies EB iff the original scalar threshold for every rank. Every fixed finite canonical n>0 source has zero actual logarithmic PT norm exactly at EB. Singular-noise necessity uses a constructed isotropic postprocessing channel and only a scalar determinant limit. The corresponding exact event sets and extended clocks agree. General h_S preparation, full singular-original-output moment identification and the quantitative Williamson formula remain separate obligations.

There are 40 new modules, 41 independent source propositions and 412 selected new audit targets. All 3,106 previous targets are retained, giving 3518 targets in twelve generations. All 38 prior guard suites and three additional suites are mandatory. Counts include definitions/helper lemmas and repeated test executions, and are not paper-completion percentages.

Read `paper/REVIEW_V40_RESPONSE.md`, `paper/REVIEW_V40_ACCEPTANCE.json` and `paper/NEXT_AFTER_V40.md`. Completed verification is established by the immutable `verification/review-v40-final-local-r3/RESULT.json` and matching-head hosted CI recorded separately in PR #3. Full-paper formalization remains incomplete. The original manuscript, dependency pins, workflows, previous proofs and receipts remain preserved.

## Historical records

# Review v39 — actual Gaussian measurement/preparation and QSI exact clocks

The original invertible one-mode Gaussian channel now has a normalized state-weighted measurement-and-preparation integral for every complex trace-class input and every reference extension. Both determinant signs and the equality boundary are included. The actual prepared density and measurement outcome distribution have precisely the original Y_P and Y_M characteristic laws. The rank-zero response is separately an actual EB reset.

The original anisotropic QSI threshold is equivalent to operator-level EB and to the same finite-energy raw or Hamiltonian-prepared source output's exact-zero logarithmic PT norm. Physical event sets are equal before taking extended infima. The original Hankel benchmark proves both energy-aligned operational nonimplications and the corresponding actual clock orderings.

This proof unit adds 28 modules, 21 independent source propositions and 233 selected audit targets. All 2,873 earlier targets are retained, for 3106 targets across eleven generations. All 36 earlier guard suites and two new suites are mandatory. Counts include definitions and helper lemmas and are not paper-completion percentages. Existing workflows and dependency pins are unchanged.

See `paper/REVIEW_V39_RESPONSE.md`, `paper/REVIEW_V39_ACCEPTANCE.json` and `paper/NEXT_AFTER_V39.md`. Fresh immutable local receipts are under `verification/review-v39-*`; publication and matching-head hosted CI are recorded in PR #3. Read their actual completion and source-hash fields rather than treating a development log as release verification.

Full-paper formalization remains incomplete. The nonzero rank-one sharp quadrature case, general all-rank equivalence and quantitative Williamson, general MS/BD/finite-surface construction, general h_S, remaining maximal domains, integer Hankel, finite-turn geometry and remaining original numerical certificates remain explicit obligations.

## Historical records

# Review v37

The original anisotropic QSI map is constructed from actual one-mode Fock unitaries and the existing loss-amplifier channel. Its unrestricted Weyl law, zero-time identity and all-reference semigroup are proved from the original matrix functions. General finite-energy mixed-input moment laws derive the same source output's energy, covariance and actual NPT witness.

The original Hankel benchmark now connects certified slow stochastic accuracy with actual entanglement transmission. Its Hamiltonian input normalization is implemented by a genuine unitary, with excitation n*mu above the original mu/2 ground energy. The fixed input-prepared family is distinguished from the raw QSI semigroup.

The candidate adds 33 Lean modules, 14 independent source propositions and 90 selected named audit targets. The complete nine-generation audit retains all 2,680 old targets and requires 2,770 targets. Counts do not measure paper completion. All original workflows, dependency pins, historical mathematics and 31 old guard suites are preserved.

Actual local verification results belong to `verification/review-v37-final-local/RESULT.json`. Publication and exact-head hosted CI are recorded separately in PR #3. Earlier development errors and timeouts retain their own receipts. See `paper/REVIEW_V37_RESPONSE.md`, `paper/REVIEW_V37_ACCEPTANCE.json` and `paper/NEXT_AFTER_V37.md` for the precise mathematical scope.

Full-paper formalization remains incomplete. General MS implementing/reference dynamics, normalized measure-and-prepare including nonzero rank-one response, general actual Gaussian EB sufficiency and exact clocks, quantitative Williamson, general positive h_S, remaining maximal domains, integer Hankel, finite-turn geometry and original numerical certificates remain separate obligations.

## Historical v36 record

# Review v36 — same-output moments and constructive QSI canonical core

The original retained-environment source output now has an explicit Hilbert--Schmidt purification, derived finite energy, and all sixteen entries of the original covariance formula, given its actual unitary and bounded Weyl law. The original vacuum amplifier has parameter-only output moments, exact spectral energy, actual NPT and positive logarithmic PT norm, including zero squeezing.

The canonical loss-amplifier channel is constructed from the existing actual channels. Its unrestricted Weyl law, uniqueness, all-reference composition and identity endpoint are proved. The original QSI microscopic CP input supplies its finite-time canonical core. At positive time, the original noise is positive definite and the constructed symplectic matrices L,R reconstruct the original X,Y exactly. The actual Gaussian conjugating Hilbert unitaries and original anisotropic QSI semigroup remain separate obligations; matrix identities alone do not construct them.

There are 19 new modules, 199 additive audit targets and 12 independently stated propositions. The complete eight-generation audit requires all 2,680 targets. These counts include definitions and helper lemmas and are not paper-completion percentages. The earlier 2,481 targets, 28 guard suites, manuscript, workflow and dependency pins are preserved.

The recovered failed receipt `verification/review-v36-local/RESULT.json` remains unchanged. The joined audit-file Path error is repaired and covered by an executed 29-case regression suite. The new final verification is recorded separately in `verification/review-v36-verified-local/RESULT.json`; read its `passed`, source-inventory, build and audit fields. Publication and exact-head hosted CI are recorded separately in PR #3.

See `paper/REVIEW_V36_RESPONSE.md`, `paper/REVIEW_V36_ACCEPTANCE.json` and `paper/NEXT_AFTER_V36.md` for the exact theorem scope, reproducible verification and remaining original-paper obligations. **Full-paper formalization remains incomplete.**

## Historical v35 snapshot

This candidate closes the given-unitary Weyl-to-original-common-quadrature-
graph bridge and applies v34 mixed-state moment transport to the same joint
output. Four independent specifications and 41 additive targets are required.
The complete audit now requires all 2481 targets in seven generations.
General MS/QSI implementing dynamics, retained-environment output covariance,
measure-and-prepare, general EB/exact-zero/clock equivalence, and the remaining
original-paper analytical and numerical obligations are unfinished.

The runner/counting repairs and the historical 809-to-939 guard accounting
supplement are described in `paper/REVIEW_V35_RESPONSE.md`. Immutable earlier
receipts retain their original time-of-verification fields. Final local
results are stored in `verification/review-v35-local/RESULT.json`. Subsequent
publication and exact-head hosted CI status are recorded in PR #3.

## Historical status entries

The following entries describe the earlier versions at their own recorded times.

## Review v34 local candidate

The actual factor/affine-graph moment bridge is implemented in `Mukanov/Paper/ReviewV34Spec.lean`. See `paper/REVIEW_V34_RESPONSE.md` and `paper/REVIEW_V34_ACCEPTANCE.json` for exact hypotheses and remaining scope. General Gaussian/MS/QSI output covariance and full-paper completion remain open. All old targets are preserved and the combined audit now requires 2440 targets. The delivery receipt distinguishes fresh local checks from full build and hosted CI. A new local candidate is not a statement that it has been pushed.

# Review v33 local candidate — constructive two-mode squeezing

This candidate constructs the original TMSV's closed joint characteristic, an
actual two-mode squeezing unitary on the original Fock space, and its actual
reduced amplifier with an all-input Weyl law. The same source density is prepared
by the unitary and the same amplifier source output has a closed joint law.

The live baseline is v32 `6526db61545b55b0cbff8261787e320f4790dfc5`, whose exact-head
CI #41 succeeded. This v33 candidate has not been pushed or hosted-integrated.
Local proof evidence is recorded in `verification/review-v33-local/RESULT.json`.
See [the implementation and scope](paper/REVIEW_V33_RESPONSE.md),
[the fixed specifications](Mukanov/Paper/ReviewV33Spec.lean), and
[the acceptance boundary](paper/REVIEW_V33_ACCEPTANCE.json).

The additive audit preserves 2,282 old targets and requires 103 new targets,
for 2,385 in a full integration. Existing 494 guard executions are retained,
with 98 new mutations. These counts do not measure paper completion. The
original workflow, manuscript, preparation conventions, and dependencies are
unchanged. No new Actions were requested for this local candidate.

General Gaussian MS/QSI realization, the original reference evolution, and the
general same-output `he`/`hV` obligations remain open. The source-preparation
energy/covariance result concerns the joint prepared state. `full_paper_complete`
remains false. Full local project build and new-head hosted integration are
separate outstanding verification stages.

---

## Historical v32 snapshot (later exact-head CI #41 succeeded)

# Review v32 — joint Weyl separation and actual retained-environment dilation

**Full-paper formalization remains incomplete.** The existing local v31 history
is retained, with a new operator-level construction layer responding to external
review v22. The update connects joint Weyl injectivity, all-reference isometry
and partial-trace channels, arbitrary mixed-environment preparation, and the
same retained-environment dilation and source TMSV joint law.

The actual Hilbert unitary and actual reference density remain inputs. Gaussian
implementer/reference-evolution existence, finite output energy and same-output
covariance are still open. The original conditional he/hV theorem is unchanged.
This is not a full general Gaussian MS/QSI realization or an EB sufficiency proof.

Seven independently stated specifications and 102 new named audit targets are
added to all 2,180 preserved targets. The combined audit requires **2,282** targets;
494 guard executions retain the old 400 and add 94 mutations. These are verification
counts, not completion percentages. See [the response](paper/REVIEW_V32_RESPONSE.md)
and [the exact acceptance boundary](paper/REVIEW_V32_ACCEPTANCE.json).

Use a fresh directory for local verification:

```sh
python3 scripts/verify_v32_targeted.py --reuse-built-dependencies --output verification/review-v32-recheck
python3 scripts/verify_release.py --output verification/review-v32-full
```

The targeted receipt and the hosted exact-head integration in PR #3 are separate
records. The historical v30 run #40 (36313123574, attempt 1) succeeded; it does not
verify this update. The production workflow and manuscript are byte-identical to
the baseline. One cache-only maintenance attempt failed immediately and was not
rerun; its failure is recorded in the response. No billing claim is made.

---

## Historical snapshots below (their local-only and pending statements are historical)

## Review v31 — local candidate: characteristic uniqueness and quadrature test-family bridge

**Full-paper formalization is not complete.** The new candidate is based on
`f8bb918278488844a56c6ec4cca491b6026ce058` (v30). It adds constructive injectivity
of the literal Weyl characteristic function on every complex trace-class input,
equality of full channels including all reference extensions, and the actual
same-Kraus pure-loss composition law including both endpoints. It also connects
the same Weyl strong derivative to the old quadrature graphs on a proved
Hilbert-dense coherent-product test family; maximal/graph-norm domains remain open.

There are **13 new modules, 7 independent propositions and 103 fixed new audit
targets**. Existing 2,077 targets remain unchanged; complete integration requires
**2,180 targets**. No count is a paper-completion percentage. General actual
Gaussian MS/QSI realization, premise-free output covariance, normalized
measure-and-prepare (including rank one), general EB/clock equivalence and the
original numerical certifications remain pending.

See [the response and scope](paper/REVIEW_V31_RESPONSE.md),
[the acceptance matrix](paper/REVIEW_V31_ACCEPTANCE.json), and
[the local verification receipt](verification/review-v31-local/RESULT.json).
A targeted local result is not a new full-library build or a hosted CI result.
The remote branch has not been updated by these local artifacts.

Fresh targeted verification in an existing pinned environment:

```sh
python3 scripts/verify_v31_targeted.py --output verification/review-v31-recheck
```

Full integration, in a new output directory (never overwrite frozen v29/v30 receipts):

```sh
python3 scripts/verify_release.py --output verification/review-v31-full
```

The production Actions workflow is unchanged: no heavy ordinary-push or
synchronize trigger, exact-head checkout, one Ubuntu job, project-only cache,
all guards/all fixed targets, and a 30-minute cap. No new Actions request or
billing claim is made by this local update.

---

## Historical status retained below

# Inflation — Lean 4 formalization

**Review v30. Full-paper formalization remains in progress.**
Current scope: `FORMALIZATION_STATUS.md`.
External review v20 response: `paper/REVIEW_V30_RESPONSE.md`.
Acceptance matrix: `paper/REVIEW_V30_ACCEPTANCE.json`.

## New: constructed Weyl operators and SAME pure-loss map

Review v30 constructs actual exponential vectors, proves their totality,
constructs unitary displacement operators and their strong continuity, and
proves the Weyl phase and Euclidean vacuum factor. It derives the SAME old
Kraus action on off-diagonal exponential dyads and extends it in trace norm
to **every trace-class input**, including eta=0,1, without Gaussianity,
positivity, normalization, or finite-energy premises. Physical-time-domain
CP divisibility and no-revival results are also added.

Eleven independent contracts and all 106 new named targets are mandatory
additions to the unchanged 1,971-target audit: **2,077 targets**, not a
paper-completion percentage. Local targeted evidence and exact-head hosted
integration are distinguished in the response and PR #3. General MS/QSI
realization, quadrature generators, general EB sufficiency and original
numerical certifications remain pending.

The following sections retain the v29 baseline and its historical evidence.

## Actual canonical partial transpose and general local transport

Review v29 constructs the bounded Hilbert–Schmidt partial transpose of every
original trace-class input, proves its HS isometry/involution/adjoint laws,
and derives trace-norm-to-operator-norm continuity. Closed separability now
implies positivity without an externally supplied PT. General local-channel
PT transport is proved using complex polarization and reference-block
naturality on all trace-class inputs. The SAME source TMSV output has a
constructed trace-class PT, norm bounds and the Jordan qualitative zero test.
Actual EB implies this zero test; a general Gaussian converse is still pending.
This is not a globally bounded S1-to-S1 PT or a quantitative Williamson formula.
Ten new independent contracts are included without removing any old targets.

## Same CFC trace norm, now a Banach space

The actual Fock trace-class subtype now has the norm triangle, complex linear
structure, ideal estimates, trace pairing/cyclicity, finite-rank nuclear density
and completeness. Polar contraction and Hilbert-Schmidt factorization connect
these results to the existing CFC absolute-value trace norm. No disconnected
completion and no false operator-order absolute-value triangle are used.

The intrinsic mixed covariance predicate uses Hilbert-Schmidt images of
`(R_i-d_i)sqrt(rho)`. It includes the unchanged pure predicate and gives uniqueness
for the same density and mean. Review v27 additionally proves uniqueness
of BOTH mean and covariance, full covariance matrix positivity and
nonnegative variance of every real linear combination. It constructs these images and real
centered means for every finite-energy two-mode density, then proves finite
energy and centered intrinsic mixed covariance for the actual noisy TMSV output.
Review v28 derives weak CCR, actual quantum uncertainty, bounded positive-PT
momentum reversal and the all-finite-energy pure-loss moment law with its
explicit same-source TMSV entries. The pure-loss all-input Weyl action is added in v30; general MS/QSI
Gaussian realization and quadrature-generator identification remain pending.

## Actual noisy pure loss, not another unitary example

For every `eta in [0,1]` and arbitrary reference basis index type, the literal
binomial Fock isometry is constructed and its environment is reduced by an
actual trace-norm convergent partial trace. The Schrödinger map acts on ALL
trace-class inputs, is positive, trace preserving and contractive. Its bounded
Heisenberg observable map has exact trace duality, unitality, operator-norm
contraction, complete positivity on every Hermitian positive finite operator
block, and normality for every trace-pairing ultraweak net. Hermitian symmetry
is part of the positivity criterion; accretivity alone is not called positivity.

The SAME source TMSV at n>0 is passed through this map. Its actual trace-class
partial transpose is self-adjoint and trace one. The finite vector

```
v = sqrt(eta)|0,1> - lambda|1,0>, lambda=sqrt(n/(n+1))
```

has exact expectation

```
<v, outputPT v> = -(1-lambda^2) eta lambda^2 (1+eta) < 0  (eta>0).
```

The preserved Jordan criterion gives positive ACTUAL logarithmic trace norm.
For `0<eta<1`, the actual density has no rank-one representation: the output is
genuinely mixed. The normal channel was not merely inferred from Gaussian
matrices or a unitary endpoint.

## Separate cutoffs and exact endpoints

The original finite Schmidt cutoffs are unnormalized, with trace
`1-lambda^(2K)`. The actual density and PT output errors are separately bounded
by `2lambda^K` and `2(1+lambda)/(1-lambda)lambda^K`, and both limits are proved
in the same Banach trace norm. The trace-class PT relation retains its proved domain. Review v29 additionally
constructs a continuous S1-to-bounded-operator PT, not an S1-to-S1 map.

`eta=1` is identity on every trace-class input/reference. `eta=0` satisfies the
actual vacuum-reset/reference-marginal coefficient formula. For this TMSV output
family, `log norm_1(outputPT)=0 iff eta=0` is proved. This is not relabeled the
general all-reference Gaussian EB theorem or `T_G=N_EB`.

## Closed separability, actual EB and local post-processing

Review v26 constructs full trace-norm-closed separability, proves that a
separable state has positive **existing bounded** partial transpose using
finite bounded witnesses, and connects the same source TMSV's actual noisy
output to nonseparability. A CFC-square-root positive-density expansion permits
arbitrary mixed reference marginals. The constructed pure-loss channel is
all-input/all-reference EB exactly at zero transmission, and its source TMSV
logarithmic negativity vanishes exactly in that case.

Actual local tensor extensions and composition preserve closed separability
and EB. This is a derived theorem, not a channel-record field. The record is
realized by the concrete noisy loss channel; its product action is proved
for all trace-class inputs. A reset-to-positive-transmission revival excludes
an intermediate local channel factorization. General Gaussian MS/QSI
realization and the paper's numerical revival are still separate obligations.

## Historical v29 scope and current verification command

Ten independent contracts are in `Mukanov/Paper/ReviewV29Spec.lean`.
There are **100 added named audit targets in 11 new modules**, with **1971 fixed
axiom targets**, retaining all **1871** v28 targets. All **264 project modules**
are rooted; **266 Lean sources** enter escape checks. There are **270 guard-test
executions**, including 49 added v29 scope tests, **179 canonical equation labels**,
and **222 registered claims**. Counts are not paper-completion percentages.

`LocalNegativity.lean` also proves actual logarithmic PT-norm monotonicity under
local post-processing, persistence of a zero, and exclusion of CP divisibility
by strict revival for the same finite-energy TMSV input. This is not a numerical
certificate of the original finite-turn plot or the general Gaussian EB converse.

```
python3 scripts/verify_release.py --output verification/review-v30-release
```

The release records immutable source fingerprints, full incremental library
compilation, all guards/source checks and every fixed axiom target. Only
`propext`, `Classical.choice`, and `Quot.sound` are allowed. Source bytes must
be unchanged during verification and match the committed Git blobs. The
separate exact-head hosted result is recorded on PR #3. Cache reuse is explicit;
no cold rebuild is claimed, and v28 Actions #38 is not reused as v29 evidence.
One consolidated push and at most one hosted request use the unchanged
30-minute single-job workflow. Billing is not accessed.

Full-paper gaps are listed in `FORMALIZATION_STATUS.md` and the acceptance
matrix: general Gaussian covariance/Weyl laws and general MS/QSI channel
realization; general Gaussian measure-and-prepare, including singular rank-one
response; the general finite-energy EB/clock theorem; quantitative spectral
negativity and general energy coordinates; integer Hankel continuation;
finite-turn geometry/jets; and the actual ODE/numerical/figure certifications.
The paper, source versions, bibliography and dependency pins are preserved.

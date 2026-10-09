# Review v43. Original Sp4, same-PT Williamson, purity and MS Hilbert references

Published `addecbebaa13fd21abcde5e249ba36a22f383890`, parent `06931740cbb4e594e249d26fd3deb12cb36a8b2a`, on `formalize/unified-manuscript`.
**Complete exact-source local verification and matching-head Lean CI #52 / attempt 1 passed. Full paper completion remains false.** Main and private visibility are preserved.

[Matching-head CI](https://github.com/IKEDAKAZUKI/Inflation/actions/runs/37660529473) · [Immutable local receipt](https://github.com/IKEDAKAZUKI/Inflation/blob/addecbebaa13fd21abcde5e249ba36a22f383890/verification/review-v43-final-local-r2/RESULT.json) · [Response to review v32](https://github.com/IKEDAKAZUKI/Inflation/blob/addecbebaa13fd21abcde5e249ba36a22f383890/paper/REVIEW_V43_RESPONSE.md) · [Exact scope](https://github.com/IKEDAKAZUKI/Inflation/blob/addecbebaa13fd21abcde5e249ba36a22f383890/paper/REVIEW_V43_ACCEPTANCE.json) · [Original spectral propositions](https://github.com/IKEDAKAZUKI/Inflation/blob/addecbebaa13fd21abcde5e249ba36a22f383890/Mukanov/Paper/ReviewV43Spec.lean) · [Original dynamics propositions](https://github.com/IKEDAKAZUKI/Inflation/blob/addecbebaa13fd21abcde5e249ba36a22f383890/Mukanov/Paper/ReviewV43DynamicsSpec.lean) · [Original marginal-purity propositions](https://github.com/IKEDAKAZUKI/Inflation/blob/addecbebaa13fd21abcde5e249ba36a22f383890/Mukanov/Paper/ReviewV43MarginalSpec.lean) · [Preserved R1 checkpoint](https://github.com/IKEDAKAZUKI/Inflation/blob/addecbebaa13fd21abcde5e249ba36a22f383890/paper/REVIEW_V43_R1_CHECKPOINT.json)

## Completed original proof units

`exists_original_two_mode_implementer` constructs an actual Fock unitary from every original real Sp(4) matrix. The finite word proves an admissible q/p chart among 0, 1 and -1, handles signed GL(2) pivots, and proves both shear symmetries. `original_two_mode_weyl` holds on every Fock vector. Pointwise phase choices give the same action on every complex trace-class operator.

`original_two_mode_williamson` constructs the decomposition of the original positive real covariance, including repeated frequencies. `actual_trace_class_williamson` constructs the Fock implementer, inverse-conjugates the SAME trace-class operator, identifies its signed Gaussian pair through the actual characteristic, and transfers its exact norm. Positive original density yields the physical determinant lower bound. Reference-momentum reversal preserves that determinant. The original source-output PT therefore has the exact `max 0 (-log (2 nu_minus))` logarithmic norm.

`actual_gaussian_source_log_negativity_formula` identifies the original invariant square-root frequency. `actual_hamiltonian_source_log_negativity` includes the original general positive input Hamiltonian preparation. Original arbitrary-rank channel matrices, all positive finite source energies, NPT outputs, repeated frequencies, and singular added noise remain in scope. Implementing unitaries, output moments, output spectra, positive PT, and invertible response/noise are conclusions or unnecessary premises as specified in the independent source propositions.

`actual_gaussian_density_purity` proves trace-class membership of the square of the actual density and evaluates its trace as `1/(4 sqrt(det V))`. `actual_gaussian_source_purity` applies this to the same original channel output. Exact regression theorems cover identity conjugation, coincident frequencies, the vacuum edge and the original singular-noise family.

`actual_one_mode_gaussian_purity` proves the actual one-mode operator-square trace `1/(2 sqrt(det V))`. The normalizing symplectic matrix and its original Fock unitary are constructed from the positive covariance, with off-diagonal terms retained. The same reference curvature and retained entropy marginals are addressed by `actual_reference_curvature_purity` and `actual_reference_entropy_purity`. `ms_original_reference_curvature_purity`, `ms_original_reference_entropy_purity` and `ms_finite_surface_reference_curvature_purity` retain the original MS preparation. This closes the analytic actual-reference operator-trace obligation for Eq. curvature_purity. Numerical curve values, whole-interval monotonicity and figure certificates remain separate obligations.

`msHilbertFrame` and `msHilbertPropagator` implement the original canonical MS fundamental matrix on its proved tail domain. Their exact common-frame composition transports the same actual BD and finite-surface densities. Finite energy and intrinsic covariances are proved. The original positive-frequency boundary condition identifies the covariance of the constructed density.

The retained entropy marginal belongs to that same reference state at preparation time. Its Gaussian characteristic yields the original replacement law on EVERY complex trace-class curvature input, with X=A and Y=B Sigma_E B^T. The actual pure-vacuum environment channel has its corresponding all-input law. The external TMSV reference remains distinct from the retained entropy mode.

`original_global_uv_hilbert` starts from the original locally-L1 UV hypotheses and constructs a normalized raw fundamental matrix and actual Hilbert frame throughout the positive half-line. Exact two-time composition, reference and finite-surface density moments, finite-energy retained marginals, and the original quantitative covariance state-limit estimate follow. Global strong continuity of the selected frame and its Schrödinger-generator domain remain separate obligations.

## Completed verification

- All 29 new rooted modules have accepted exact-source compilation evidence. R1 freshly compiled the first 26 modules and passed all 37 stages, including a full build, 50 guard suites and its 4,222-target audit. Its immutable receipt and exact source archive are preserved. R2 validates all 26 original compiler receipts, all 520 unchanged prior Lean proof sources and unchanged dependency sources, then freshly builds the three marginal-purity modules from absent artifacts with verbose pinned Lake. R2 passes all 14 stages, including the full current-source build, all guards and the complete 4,247-target audit. The independent full fresh-replay verifier also supports all 29 modules.
- All 50 mandatory guard suites passed, with 2,205 executions including repetitions in historical aggregate suites. All 47 prior suites remain unchanged.
- All 3,896 prior targets and 351 new declarations passed their named axiom-dependency checks, giving 4,247 selected targets in 15 mandatory generations. There are 46 independently stated original-source propositions, comprising 20 in ReviewV43Spec, 20 in ReviewV43DynamicsSpec and 6 in ReviewV43MarginalSpec. These counts describe verification scope.
- All 821 source fingerprints are unchanged across verification and match the committed Git blobs. All 3,666 protected parent files are byte-preserved. Lean/mathlib pins, dependency source trees and workflows are preserved.
- Recovered drafts and current failed development receipts are retained separately from this successful final release. Generated parse-error diagnostics in those failed logs have no accepted compiler output.
- The downloaded hosted artifact matches GitHub's digest. Its entire named audit passes the exact current-source validator. Alternative-kernel replay is a separate procedure.

Local receipt SHA-256 `38fee7bdbe83cb5b63a3dfd0607d7b81ee0b589a79e555a412509b38a15942e7`.
Source-inventory SHA-256 `a9fb303a98e026eaa3a56cfc76716bf1f325321d4325478ddf3e9bef81427112`.
Hosted artifact SHA-256 `2614edb6ec3a58e20e952ce7858c04054d45869ca4c02b2298b9283abef9c505`.
Hosted audit SHA-256 `f7c4a06d89115fc579bd203f2862b8eaaa8576df6fa7a372c02dd877269ffb9e`.

One non-force push and one ready-for-review request produced one matching-head Lean run and one executed runner job. Job wall time was 556 seconds. This is a runtime measurement. No invoice amount is inferred. No dispatch, rerun, workflow/pin change, main merge or visibility change was requested. The historical maintenance workflow remained skipped without a runner.

External review-v32 archive SHA-256 `ceba3a5bd3c7d78c12a6f6d43b56bfb1ac1d447e178a54f737f27063efea9cfb`.
Fresh Drive manuscript SHA-256 `9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.

## Remaining original obligations

The current source explicitly retains the remaining global strongly continuous metaplectic lift and Schrödinger-generator domain, maximal quadrature-domain equivalences, integer Hankel-order continuation, finite-turn action/geometry/jets, specific finite-turn global-reference instantiation, and certified original ODE roots, whole-interval numerical purity values and figures. The general actual operator-purity formula is completed separately from numerical figure certificates. Theorem 2 retains covariance convergence. See [NEXT_AFTER_V43.md](https://github.com/IKEDAKAZUKI/Inflation/blob/addecbebaa13fd21abcde5e249ba36a22f383890/paper/NEXT_AFTER_V43.md).

<details>
<summary>Preserved historical v42 and earlier publication record</summary>

# Review v42: original all-rank output moments and signed Gaussian characteristics

Published `06931740cbb4e594e249d26fd3deb12cb36a8b2a`, parent `3d5b5782606b019e7c29561924447e884dee36fa`, on `formalize/unified-manuscript`.
**Complete local verification and matching-head Lean CI #51 / attempt 1 passed. Full-paper formalization remains incomplete.** Main and private visibility are unchanged.

[Matching-head CI](https://github.com/IKEDAKAZUKI/Inflation/actions/runs/37514298784) · [Immutable local receipt](https://github.com/IKEDAKAZUKI/Inflation/blob/06931740cbb4e594e249d26fd3deb12cb36a8b2a/verification/review-v42-final-local-r4/RESULT.json) · [Review response](https://github.com/IKEDAKAZUKI/Inflation/blob/06931740cbb4e594e249d26fd3deb12cb36a8b2a/paper/REVIEW_V42_RESPONSE.md) · [Exact acceptance scope](https://github.com/IKEDAKAZUKI/Inflation/blob/06931740cbb4e594e249d26fd3deb12cb36a8b2a/paper/REVIEW_V42_ACCEPTANCE.json) · [Bounded/signed/PT source propositions](https://github.com/IKEDAKAZUKI/Inflation/blob/06931740cbb4e594e249d26fd3deb12cb36a8b2a/Mukanov/Paper/ReviewV42Spec.lean) · [Original-output source propositions](https://github.com/IKEDAKAZUKI/Inflation/blob/06931740cbb4e594e249d26fd3deb12cb36a8b2a/Mukanov/Paper/ReviewV42OperationalSpec.lean)

## Original all-rank output moments

`actual_gaussian_all_rank_moment_law` proves the same actual C's `HasJointMomentLaw` for every finite-energy mixed system-reference input, including non-Gaussian inputs and nonzero input means. The original centered X,Y Weyl convention is retained. Output finite energy, intrinsic mean, every covariance cross entry, and the spectral energy are derived, with no det X / det Y restriction and no output-domain assumption.

The bounded real-characteristic quotient equals the Hilbert--Schmidt square of (W(t a)-I)sqrt(rho)/t. Input derivative bounds give its exact limit. For the same original output, finite row-sum bounds construct summable original quadrature-probe rows and the coefficient graph on the whole square-root range. First derivatives and polarization identify the intrinsic moments. This direct row construction implements M1–M2's bounded-Weyl goal through an alternative route; a separate global position-PVM maximal-domain equivalence is not asserted.

The same raw TMSV output and the raw C acting on the preserved general h_S-prepared TMSV now have their original full covariance and spectral energy. The actual PT threshold also has a direct proof using these original moments. No convergence of unbounded output moments is assumed. The earlier regularization proof remains preserved.

## Signed operators, PT and real covariance

The existing infinite signed Gaussian operator now has its exact Weyl law for every nu>0, derived using the existing coherent trace integral. The 0<nu<1/2 branch retains its nonpositive spectrum and trace norm 1/(2nu). The signed pair has its original tensor characteristic; characteristic uniqueness identifies that diagonal operator before applying its exact logarithmic norm.

For the same original output and its already trace-class PT, the Weyl transpose identity follows through TWO separate trace-class cutoff limits. No globally bounded PT operator on all trace class is assumed. The full all-rank original-output PT characteristic is now available without an output-energy premise.

Original canonical uncertainty proves strict positive definiteness of the actual real full covariance. Reference-momentum reversal preserves its real positive definiteness and determinant, throughout the NPT region and at singular added noise. These are real covariance statements, independent of positivity of the PT operator.

An actual nonlocal QND shear is constructed from original one-mode shears and passive mixers. Its actual number-vacuum dilation has X=I, Y=diag(0,r^2/2), with a proved full complex trace-class Weyl law. Five constructed boundary families are covered: identity, sharp rank-one response, nonzero rank-one noise, vacuum reset, and phase conjugation. The nonzero singular-noise source is NPT for every n>0 while its reversed real covariance is positive definite.

## Completed verification and preservation

The final local receipt is an explicit source-identical continuation. The fresh
22-module compilation and full build succeeded in r2; its guard stage stopped
when the unchanged synthetic-compiler success test reached its existing
five-second deadline. That failed overall receipt remains preserved. The same
12-test script subsequently passed unchanged. A source-identical r3 continuation
passed all 47 suites, then stopped on a ten-second scanner subprocess timeout
during the audit-preparation script's repeated guard pass. That second failed
receipt also remains immutable. The same unchanged 29-test scanner suite then
passed. Neither timeout's underlying scheduling cause is asserted. In r4,
system sleep is prevented only for the verification process lifetime; no test
deadline is changed. Every successful r2 compiler
receipt, source hash and compiler-log hash is checked again, and all six static
checks, the full build, ALL 47 original guard suites and the complete audit are
executed again. The r4 receipt explicitly records zero module recompilations in
that invocation, 22 reused successful fresh-compilation stages, and 11 newly
executed verification stages. No guard, timeout, proof source, dependency pin or
workflow was weakened. [First failure and continuation provenance](https://github.com/IKEDAKAZUKI/Inflation/blob/06931740cbb4e594e249d26fd3deb12cb36a8b2a/verification/review-v42-guard-recovery/RECOVERY_NOTE.md) and [second timeout record](https://github.com/IKEDAKAZUKI/Inflation/blob/06931740cbb4e594e249d26fd3deb12cb36a8b2a/verification/review-v42-guard-recovery/SECOND_TIMEOUT_NOTE.md).

- All 22 new modules freshly compiled in r2 with compiler evidence revalidated by r4; full `lake build` re-executed; the 33-stage combined verification has passed.
- All 47 mandatory suites passed, 2,019 executions including aggregate repetitions. All 44 previous suites remain unchanged; the three new suites contain 156 tests.
- All 3,620 previous targets plus 276 new declarations passed, 3,896 targets in 14 fixed generations. There are 33 independently stated source propositions. Counts include definitions/helpers and are not completion percentages.
- All 769 source inputs are unchanged across verification and match the published Git blobs. All 3,002 protected parent files are byte-preserved. Dependency pins and tracked dependency sources agree before and after.
- The unpublished interrupted v42 draft and its raw failures/successes are archived with hashes. Current failed development attempts are retained separately from the successful final receipt.
- The hosted artifact matches GitHub's digest; its full audit is validated against this exact source. Independent alternative kernel replay is not claimed.

Local receipt SHA-256: `d6427db6f8477620705bef96c135f5dcd500d4528363c8e820c7866a50b43094`.
Source-inventory SHA-256: `3e514d8f6f06ec0268adad491c221550e41eeb82994bdc48e3a4d4183fdd2e17`.
Hosted artifact SHA-256: `d28304fd31631ac1a19042dd832f2776d28f857cc4420d8fcc97a44feac509a8`.
Hosted audit SHA-256: `150d5209160c0f75831fdf3cd6bdf72fca7e78bfcb4fe6b1514e9ce5c4251580`.

One non-force push and one ready-for-review request produced one matching-head Lean run, with one executed runner job (853 seconds wall time, not an invoice estimate). No dispatch, rerun, workflow/pin change, main merge, or visibility change was requested. The legacy maintenance workflow was skipped without a runner.

External review-v31 archive SHA-256: `b3ec4b1ee4fb8b78e70b161c9a286dad856096eca33e8a277924f37d94f6a860`.
Fresh original Drive manuscript SHA-256: `9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.

## Remaining original work

W2 still requires the general actual two-mode symplectic implementer and same-PT signed Williamson identification for the quantitative logarithmic-negativity formula. MS1 still requires the original MS two-time Fock dynamics, original BD/finite-surface densities and retained entropy marginal. Remaining maximal generator domains, integer Hankel continuation, finite-turn action/geometry/jets, and original whole-interval ODE/root/purity/figure certificates remain explicit. Theorem 2 retains its covariance scope. See [NEXT_AFTER_V42.md](https://github.com/IKEDAKAZUKI/Inflation/blob/06931740cbb4e594e249d26fd3deb12cb36a8b2a/paper/NEXT_AFTER_V42.md).

The original all-rank mixed-output moments, signed characteristic, actual PT characteristic, and positive real output covariance are closed proof units. The v40/v41 PVM, all-rank zero tests, general h_S preparation/budget/clocks and all earlier QSI/Hankel results are preserved.

<details>
<summary>Preserved historical v41 and earlier publication record</summary>

# Review v41: positive-Hamiltonian finite-energy probes and exact clocks

Published `3d5b5782606b019e7c29561924447e884dee36fa`, parent `7ab919627ecc906faa348ef5ea5414408bbd5869`, on `formalize/unified-manuscript`.
**Full local verification and matching-head Lean CI #50 / attempt 1 passed. The entire paper remains incompletely formalized.** Main is unchanged; the repository is private.

[Matching-head CI](https://github.com/IKEDAKAZUKI/Inflation/actions/runs/37396214798) · [Immutable local receipt](https://github.com/IKEDAKAZUKI/Inflation/blob/3d5b5782606b019e7c29561924447e884dee36fa/verification/review-v41-final-local-r1/RESULT.json) · [Detailed response](https://github.com/IKEDAKAZUKI/Inflation/blob/3d5b5782606b019e7c29561924447e884dee36fa/paper/REVIEW_V41_RESPONSE.md) · [Exact acceptance scope](https://github.com/IKEDAKAZUKI/Inflation/blob/3d5b5782606b019e7c29561924447e884dee36fa/paper/REVIEW_V41_ACCEPTANCE.json) · [Independent source propositions](https://github.com/IKEDAKAZUKI/Inflation/blob/3d5b5782606b019e7c29561924447e884dee36fa/Mukanov/Paper/ReviewV41Spec.lean)

## Original-source construction

For arbitrary real symmetric positive-definite h_S, the positive matrix square root constructs S with det S=1 and S^T h_S S=sqrt(det h_S) I. The actual number-basis Fock unitary, its unrestricted Weyl law, and both full-reference inverse channel identities are derived. No diagonal h_S or assumed implementing unitary is used.

The same preparation has a proved finite-energy mixed-input moment law. Its original quadratic-form energy includes QP cross terms and equals omega times the normalized oscillator energy. Spectral number positivity gives the omega/2 ground-form bound, attained by the actually prepared vacuum. The domain is the existing finite total two-mode Fock-energy domain; this is not a new maximal self-adjoint domain theorem.

For the original TMSV, the prepared input has excitation n*omega. Every real E>0 is attained exactly by n=E/omega. Literal equality identifies the raw original channel acting on this prepared density. The preserved all-rank v40 theorem and actual input-unitary inverse give positive PT / zero logarithmic PT norm iff the ORIGINAL C is EB, including singular ranks and noise boundaries. Every positive finite energy budget contains an actual NPT witness outside EB. There is no added original-output moment premise.

Nonnegative-time event sets and extended-infimum clocks agree exactly with the original EB events, including empty sets and revivals. The exact clock is independent of positive h_S and finite positive probe size. E=0/n=0, tolerance-based clocks, a uniform detection margin, and the quantitative Williamson formula are not inferred. The exact off-diagonal h_S=[[2,1],[1,2]] regression has frequency sqrt(3) and retains actual NPT at unit budget through the identity channel.

## Completed verification

- All 8 new modules freshly compiled; full `lake build`; all 19 local stages passed.
- All 44 mandatory suites passed, 1,863 test executions including repetitions in aggregate suites. All 41 old suites are unchanged; the 3 new suites have 112 tests.
- All 3,518 old audit targets plus 102 new named declarations passed: 3,620 targets in 13 fixed generations. There are 18 independent source-facing propositions. These counts include definitions and helpers, not paper-completion percentages.
- All 728 source inputs are unchanged across verification and match the published Git blobs. All 2,822 protected parent files are byte-preserved; pins and tracked dependency sources match before and after.
- The downloaded hosted artifact matches GitHub's digest and its complete audit is validated against the exact published source. Independent alternative kernel replay is not claimed.

Local receipt SHA-256: `256bcfa3df9ac2489928201ba2e7db3c8368fb71973e4d9cbaa5c77a7f9e11e1`.
Source-inventory SHA-256: `86de21c3afbfbee90335c2a75e7645ce0363d306085fd27ff4fff086deb67f56`.
Hosted artifact SHA-256: `fabd4a7faf3cb0981652617d590e37dafa0a964aa4e4a7a012656239e560683f`.
Hosted audit-log SHA-256: `ecfa5ac832be5e557c28360768e9bd46d7b81f4c1ff1a81c4b2c7f30eadbb1da`.

One non-force push and one ready-for-review request produced one matching-head Lean run, with one executed runner job (540 seconds wall time, not an invoice estimate). No workflow dispatch, rerun, pin/workflow change, main merge, or visibility change was requested. The legacy maintenance job was skipped without a runner. Failed development receipts are preserved separately from the successful final receipt.

The fresh Drive manuscript remains unchanged, SHA-256 `9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`. The reattached review-v30 archive matches `d544037f14902ec624f18e2c5ece0cfce232ad781a15e4bdfd335c257777b477`; its rank-one principal request was already closed in v40 and is preserved.

## Still-open original obligations

Full singular-original-output energy/covariance identification, quantitative Williamson trace norm, general MS two-mode Fock implementation and same two-time dynamics, original BD/finite-surface densities and retained entropy marginal, remaining maximal generator domains, integer Hankel orders, complete finite-turn action/geometry/jets, and remaining original whole-interval ODE/root/figure certificates remain open. [NEXT_AFTER_V41.md](https://github.com/IKEDAKAZUKI/Inflation/blob/3d5b5782606b019e7c29561924447e884dee36fa/paper/NEXT_AFTER_V41.md) records these without reopening closed QSI, rank-one, or general h_S units.

<details>
<summary>Preserved historical v40 and earlier publication record</summary>

# Review v40: sharp rank-one channels and all-rank exact zero tests

Published commit `7ab919627ecc906faa348ef5ea5414408bbd5869`, parent `157bdb92da6403919ddb57712b4d109399fca90d`, on `formalize/unified-manuscript`. **Local verification and exact-head hosted CI #49 / attempt 1 passed. Full-paper formalization remains incomplete.** Main remains unchanged and the repository remains private.

[Matching-head Lean CI](https://github.com/IKEDAKAZUKI/Inflation/actions/runs/37389501572) · [Immutable final local receipt](https://github.com/IKEDAKAZUKI/Inflation/blob/7ab919627ecc906faa348ef5ea5414408bbd5869/verification/review-v40-final-local-r3/RESULT.json) · [Review response](https://github.com/IKEDAKAZUKI/Inflation/blob/7ab919627ecc906faa348ef5ea5414408bbd5869/paper/REVIEW_V40_RESPONSE.md) · [Precise acceptance boundary](https://github.com/IKEDAKAZUKI/Inflation/blob/7ab919627ecc906faa348ef5ea5414408bbd5869/paper/REVIEW_V40_ACCEPTANCE.json)

## Original source mathematics

The nonzero rank-one response now has a genuine sharp quadrature PVM on the original number-basis Fock space. The real-line Gaussian kernel's Gram law gives an isometry; an independent Fourier-uniqueness argument proves surjectivity. Normalization, projection laws, weak and strong countable additivity, and the same original Weyl Fourier identity are proved. The original rank-one factorization supplies the implementing input unitary and the outcome line lambda=v q.

The representation-independent trace-class-to-L1 construction gives positive normalized measurement weights, actual positive trace-one prepared densities, and a trace-norm Bochner integral for every complex trace-class input. The prepared characteristic has precisely Y_P=Y and the sharp measurement has Y_M=0. Every reference index type is retained, and the same complete-channel output is a closed convex mixture of product states. Characteristic uniqueness identifies the original channel and every reference extension. Selective instruments are trace-norm countably additive and positive on all references. The exact boundary X=diag(1,0), Y=I/2 is EB and has two normalized inputs with different actual outputs.

Combining the rank-one construction with the preserved invertible and reset cases proves the literal original Theorem 1, including det X=0. Operator-level EB is equivalent to the original scalar threshold for every rank. For each fixed finite canonical TMSV parameter n>0, the same actual source output has positive PT, or equivalently zero logarithmic PT norm, exactly at EB. The exact physical event sets and extended clocks agree, including empty event sets.

The singular-noise necessity proof adds a constructed isotropic-noise channel to the same actual source PT, derives the regularized output moments, and takes only a scalar determinant limit. It assumes neither singular-original-output moments nor convergence of unbounded moments. General positive h_S preparation, full singular-original-output moment identification, and the quantitative Williamson/logarithmic-negativity formula remain distinct unfinished obligations.

Independent original-source specifications: [ReviewV40Spec.lean](https://github.com/IKEDAKAZUKI/Inflation/blob/7ab919627ecc906faa348ef5ea5414408bbd5869/Mukanov/Paper/ReviewV40Spec.lean) and [ReviewV40OperationalSpec.lean](https://github.com/IKEDAKAZUKI/Inflation/blob/7ab919627ecc906faa348ef5ea5414408bbd5869/Mukanov/Paper/ReviewV40OperationalSpec.lean).

## Verification evidence

- All 40 new Lean modules were freshly compiled, followed by the complete `lake build` and all 51 verification stages.
- All 41 mandatory guard suites passed: 1,751 executions, including repetitions inside aggregate suites. All 38 prior suites are retained.
- All 3,106 prior named targets are retained, plus 412 new targets: 3,518 in twelve fixed audit generations. There are 41 independently stated source propositions.
- All 701 source inputs remained unchanged across verification and match the published Git blobs. Dependency pins and tracked dependency sources were checked before and after. The protected 2,133 parent files are byte-preserved.
- Earlier development failures, the interrupted draft, the failed first final attempt, and the deliberately interrupted r2 attempt remain preserved. The operational-specification proof was repaired without changing its proposition; README and status links now point to the successful r3 receipt.

Local receipt SHA-256: `52d494d454b09c50ebd733e59a54047b0a296e7d86c9bdd9f693b0cd5defa81a`.
Source-inventory SHA-256: `af4f963d9eba4048e3a30cde211f92eb3b6ae72bf9939bb4e270742b9f9dbc3a`.
Downloaded hosted artifact SHA-256: `929c8b09a90af5a11d0fc55615f005e4468a62454c896f09ae7e20fc4f70a7b9`.
Hosted audit log SHA-256: `2065696de78f1d846aaa703d51b81c6e89ed1c4776b45e10c0da78d88dbcaef1`.

The downloaded archive agrees with GitHub's digest. Its complete audit was independently parsed against this exact source's 3,518 targets. Named-target counts include definitions and helpers, and do not represent paper-completion percentages. Lean compilation and transitive axiom-dependency auditing are not replay by an independently implemented alternative kernel.

## Actions discipline and remaining original work

One non-force push and one ready-for-review event requested the single necessary matching-head run. There was one executed Lean runner job, with 724 seconds of wall time; this is not a monetary billing estimate. The legacy one-shot cache workflow was skipped without executing a runner. No dispatch, rerun, workflow change, main merge, or visibility change was requested.

The original manuscript is unchanged (SHA-256 `9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`). The supplied external review-v30 archive has SHA-256 `d544037f14902ec624f18e2c5ece0cfce232ad781a15e4bdfd335c257777b477`.

General MS two-mode implementing/reference dynamics, the original BD and finite-surface densities and retained entropy marginals, general positive h_S preparation, singular-original-output moments, quantitative Williamson, remaining maximal domains, integer Hankel orders, full finite-turn geometry/jets, and remaining original numerical/figure certificates remain explicit obligations. See [NEXT_AFTER_V40.md](https://github.com/IKEDAKAZUKI/Inflation/blob/7ab919627ecc906faa348ef5ea5414408bbd5869/paper/NEXT_AFTER_V40.md). Theorem 2 retains its original covariance-convergence scope.

<details>
<summary>Preserved historical v39 and earlier publication record</summary>

# Review v39: original normalized measurement/preparation and actual QSI clocks

Published commit [`157bdb92da64`](https://github.com/IKEDAKAZUKI/Inflation/commit/157bdb92da6403919ddb57712b4d109399fca90d), parent `32b164fed1d7c9bb64958a05674247f8af1cd5e1`, on `formalize/unified-manuscript`. Main remains `22305f93aa21973d5f660e43ffc3cc7611e101f2`; the repository remains private.

**Exact-head hosted CI #48 / attempt 1 passed.** The downloaded artifact's SHA-256 agrees with GitHub's digest, and its audit was independently parsed against this commit's complete 3,106 fixed targets.

Artifact archive SHA-256: `6a6d1c6eb675b5be244afb490656fff613e495fbc6f234a8c435203a4f0f89b5`. Audit log SHA-256: `e623a674d9483f082cfdd1e7682cea20daeec5fd060c9ce814e7494181bea5cc`.

[CI run #48](https://github.com/IKEDAKAZUKI/Inflation/actions/runs/37261166794) · [Exact-source local receipt](https://github.com/IKEDAKAZUKI/Inflation/blob/157bdb92da6403919ddb57712b4d109399fca90d/verification/review-v39-final-local/RESULT.json) · [Review response](https://github.com/IKEDAKAZUKI/Inflation/blob/157bdb92da6403919ddb57712b4d109399fca90d/paper/REVIEW_V39_RESPONSE.md) · [Independent source propositions](https://github.com/IKEDAKAZUKI/Inflation/blob/157bdb92da6403919ddb57712b4d109399fca90d/Mukanov/Paper/ReviewV39Spec.lean)

**Full-paper formalization remains incomplete.** The closed cases and remaining original-paper obligations are fixed separately in [REVIEW_V39_ACCEPTANCE.json](https://github.com/IKEDAKAZUKI/Inflation/blob/157bdb92da6403919ddb57712b4d109399fca90d/paper/REVIEW_V39_ACCEPTANCE.json).

## Mathematics added

The original normalized coherent overlap is identified on every Fock vector. Its actual Kraus operators give trace-norm Bochner integrals for all complex trace-class inputs, selective CP instruments and the same original coherent effects. Arbitrary reference index types are retained. Normalized continuous mixtures are proved to be in the original closed convex separable-state set.

For every invertible original Gaussian response X, both determinant signs and the equality threshold are covered. The actual output is the integral of actual positive normalized measurement weights times actual prepared densities. The constructed prepared-state characteristic has precisely Y_P=Y/(1+|det X|), while the actual measurement Fourier law has precisely Y_M=|det X|Y/(1+|det X|) and the original response X. The negative sign is handled by classical outcome reflection; both implementing symplectic matrices have determinant one. Full characteristic uniqueness identifies the same original channel and every reference extension, proving actual EB sufficiency. X=0 is separately an actual Gaussian reset, with C(T)=Tr(T) C(vacuum), and is EB on every reference.

For the original anisotropic QSI maps, the scalar threshold is equivalent to operator-level EB and to exact-zero logarithmic PT norm of the same finite-energy raw or Hamiltonian-input-prepared source output. The physical event sets are equal before taking extended infima; an empty event set has infinite clock. The original light-field drift and microscopic CP give the finite positive root and actual EB upper ray.

The original Hankel benchmark proves both operational nonimplications: stochastic accuracy at N=1/10 without actual EB, and actual EB at N=3/10 while the source discrepancy at the second energy setting exceeds 1/1000. The EB-first probe has n=10 and excitation 2 above the original ground energy 1/10; its actual Hamiltonian-prepared output has zero logarithmic PT norm. Both strict physical clock orderings are proved.

## Completed local verification

- 28 new modules, freshly compiled; all 410 project modules are rooted.
- 21 independently stated original-source propositions.
- Full `lake build` succeeded, and all 39 verification stages passed.
- 38 guard suites, 1,623 test executions including repetitions in aggregate suites.
- All 2,873 old named audit targets retained, plus 233 new targets: 3,106 across eleven mandatory generations.
- 642 source inputs unchanged across verification; dependency pins and tracked package sources checked before and after.
- 1,805 old tracked files protected byte-for-byte; original manuscript, workflows, old mathematical modules, historical audits and guard suites retained.

Local receipt SHA-256: `d998de283e5099b809d0490af4a81ad5f60eeb2712a81956ba16e19547c1c96b`.
Source-inventory SHA-256: `388064882a9fe41b1b6b2e622fb5cf293a3081e4fe45e4f45f6395863e4143ca`.

Named targets include definitions and helper lemmas; they are not a paper-completion percentage. The Lean build and transitive axiom-dependency audit do not constitute replay by an independent alternative kernel. Historical development failures and unchanged raw compiler logs remain preserved as historical evidence. Publication and hosted CI are not retroactively inserted into the earlier local-verification receipt.

## Publication and Actions discipline

One non-force push and one ready-for-review event requested the single necessary exact-head Lean run. No workflow dispatch or rerun was requested. The old one-shot cache workflow is skipped. Existing workflow timeouts, concurrency and project-only cache configuration are unchanged.

## Original obligations still open

The nonzero rank-one response needs its actual sharp quadrature PVM, normalized output integral and same-channel identification. General all-rank Gaussian equivalence and quantitative Williamson/logarithmic-negativity formulas remain distinct from the closed invertible sufficiency and QSI zero tests. General MS two-mode/reference dynamics, BD/finite-surface densities and retained marginals, general positive h_S preparation, remaining maximal domains, integer Hankel orders, finite-turn geometry/jets, and remaining original numerical/figure certificates remain explicit obligations. See [NEXT_AFTER_V39.md](https://github.com/IKEDAKAZUKI/Inflation/blob/157bdb92da6403919ddb57712b4d109399fca90d/paper/NEXT_AFTER_V39.md).

<details>
<summary>Preserved historical review and publication record</summary>

# Review v37: actual QSI channel and finite-energy diagnostics

Published head `a3c34a4ede843fe0bd2b8ca45172731d681408c4`, parent `b6fdc65923eab54d9a03923e31f4625db560a75f`. One non-force push updated `formalize/unified-manuscript`. Main remains unchanged and the repository remains private.

**Local verification and exact-head hosted CI #46 / attempt 1 passed. Full-paper formalization remains incomplete.**

## Completed review-v28 bridges

Actual balanced passive and one-mode squeezing unitaries, a proved reducing ancillary vacuum subspace with two-sided unitary compression, and implementing Fock unitaries for every real determinant-one 2 by 2 matrix are constructed. The zero anomalous coefficient and identity/small-squeeze cases are retained.

The original anisotropic `qsiXMatrix` and `qsiNoise` now define an actual all-input channel. Its unrestricted complex trace-class Weyl law, identity at zero and all-reference semigroup follow from the original matrix laws. The same physical family is CP divisible, and its actual source logarithmic PT norm is antitone. No scalar canonical-noise semigroup is assumed.

The mixed-input purification retains the original SR and environment CFC square-root columns. Finite output energy and centered moments are derived after retaining the nonzero raw cross-Gram mean products. The resulting general mixed-input moment law supplies the same original QSI source output energy, full covariance and actual NPT witness. No output factor, energy or covariance assumption enters the final QSI theorem.

The canonical original Hankel benchmark has certified slow stochastic accuracy at N=1/10 on [1/10,15], tolerance 1/1000 and n=1, while the same actual channel still transmits entanglement. The actual Hamiltonian input preparation proves excitation n*mu above mu/2, aligning the diagnostic with the original stochastic energy convention. The input-prepared family is distinguished from the raw semigroup.

## Immutable local verification

[Local receipt](https://github.com/IKEDAKAZUKI/Inflation/blob/a3c34a4ede843fe0bd2b8ca45172731d681408c4/verification/review-v37-final-local/RESULT.json) SHA-256 `a60adb44c99fef6840d49b32b7e080c530f31560e1827aa330f0ad55365300b7`.

All **44 stages**, fresh recompilation of **33 new modules**, the full incremental `lake build`, **34 guard suites / 1,488 executions**, and the complete **2,770-target / nine-generation audit** passed. The 90 additional targets are selected milestones, propositions and proofs, not a count of all new declarations. Fourteen independently stated source propositions are included. All 2,680 old targets and all 31 old guard suites are retained. These counts do not measure paper completion.

All **577 source-input hashes** matched the committed Git blobs before push. Source-inventory SHA-256 `5f173754294475035220d30cfe2be26e02f3f4f8f8fa965af21f76f7fde08a7c`. Lean remains 4.33.1. All nine pinned dependency repositories were checked before and after verification. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The axiom audit is not an independent replay with a different kernel implementation.

A publication-time recheck freshly rechecked the independent Lean specification, reran the full incremental build, all 34 suites / 1,488 executions, all 2,770 audit targets, the contracts and proof-escape checks. All eight stages passed. The original 577 source inputs and all 44 earlier stage-log hashes were rechecked. The separate [publication recheck](https://github.com/IKEDAKAZUKI/Inflation/blob/a3c34a4ede843fe0bd2b8ca45172731d681408c4/verification/review-v37-recovery/publication-recheck-20261004/RESULT.json) has SHA-256 `afd71b24ae929a73405dafe020af63af146fc02a75d405533eeca4739dfe3791`. It preserves the original immutable 44-stage receipt.

The unpublished earlier v37 worktree is preserved, with a recovery inventory in the commit. Development failures and timeouts retain separate logs and receipts. The current final receipt is immutable and its publication fields describe its own earlier local-verification time.

## Source alignment and remaining scope

The freshly fetched Drive manuscript SHA-256 is `9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`, identical to the preserved source. The supplied review-v28 ZIP SHA-256 is `77a422d8fafb189dab489ed94f6164b00e36b6ab9bfe4aeb75e0cd626d17578a`.

[Mathematical response](https://github.com/IKEDAKAZUKI/Inflation/blob/a3c34a4ede843fe0bd2b8ca45172731d681408c4/paper/REVIEW_V37_RESPONSE.md), [acceptance boundary](https://github.com/IKEDAKAZUKI/Inflation/blob/a3c34a4ede843fe0bd2b8ca45172731d681408c4/paper/REVIEW_V37_ACCEPTANCE.json), and [remaining original-source obligations](https://github.com/IKEDAKAZUKI/Inflation/blob/a3c34a4ede843fe0bd2b8ca45172731d681408c4/paper/NEXT_AFTER_V37.md).

General MS implementing/reference dynamics and the same retained environmental state, normalized measure-and-prepare including nonzero rank-one X, general actual Gaussian EB sufficiency, exact-zero/EB time-set and extended-clock equality, quantitative Williamson, general positive h_S, remaining maximal domains, integer Hankel, finite-turn geometry/jets and original numerical/figure certificates remain unfinished. An actual EB-first conclusion is not inferred solely from a negative scalar witness.

## Actions cost control

The original production and legacy maintenance workflows, dependency pins and manuscript are unchanged. One necessary exact-head hosted integration was executed successfully using the unchanged PR-ready trigger. No repeated source pushes or hosted reruns were requested. Actual run records and results are recorded below. Billing information was not accessed.

## Exact-head hosted verification completed

[Lean verification #46 / attempt 1](https://github.com/IKEDAKAZUKI/Inflation/actions/runs/37219137503) succeeded on `a3c34a4ede843fe0bd2b8ca45172731d681408c4`. Its full project build, required manuscript/proof checks and all nine generations of the 2,770-target audit passed.

The artifact was downloaded again and verified against GitHub's SHA-256 digest: `1abfc5acbb9d90bfeed73076da7891a9459942370017c26793951e8690aa543d` (35567 bytes; artifact ID `11310111680`). The extracted 346402-byte `axiom-audit.log` has SHA-256 `60e4ef20833e0ee456f37de8933ba59c205ad219e3016adb3ff59ca0d203bcfb`. Running the unchanged exact-source validator against this downloaded log passed all **2,770 targets**. The local verification receipt is preserved unchanged and describes its earlier verification time.

Job record: `[{"id": 111485715793, "name": "build", "conclusion": "success", "started_at": "2026-10-04T17:04:41Z", "completed_at": "2026-10-04T17:13:21Z", "wall_seconds": 520.0, "steps": 11}]`. These durations are job wall time, not a monetary billing estimate.

Exact-head workflow records: `[{"id": 37219137503, "name": "Lean verification", "number": 46, "attempt": 1, "status": "completed", "conclusion": "success", "event": "pull_request"}, {"id": 37219113754, "name": "One-shot PR3 v33 local proof cache", "number": 5, "attempt": 1, "status": "completed", "conclusion": "skipped", "event": "pull_request"}]`. The corresponding job records show **1 executed runner job(s)**: `[{"run_id": 37219137503, "job_id": 111485715793, "name": "build", "conclusion": "success", "runner_id": 1000001774, "steps": 11}, {"run_id": 37219113754, "job_id": 111485669465, "name": "export", "conclusion": "skipped", "runner_id": null, "steps": 0}]`. Skipped legacy workflow records have no executed runner job. No reruns, workflow changes, merge or visibility change were requested.


<details>
<summary>Preserved v36 publication record (historical)</summary>

# Review v36: same-output moments and constructive QSI canonical core

Published exact head: `b6fdc65923eab54d9a03923e31f4625db560a75f`. Parent: `55aac56d5319760f1c5a3b2d2975b8221132404e`. One non-force push updated `formalize/unified-manuscript`; main is unchanged.

**Local verification and exact-head hosted CI #45 / attempt 1 passed. Full-paper formalization remains incomplete. The repository remains private; its visibility has not been changed.**

## Mathematical scope

The original prepared dilation now has explicit all-reference Kraus purification and, for its original finite-energy environment and supplied actual unitary/Weyl law, a derived reduced moment domain and all sixteen original covariance entries. The retained reference marginal is preserved. The concrete original vacuum amplifier has parameter-only output covariance, exact spectral energy `(g+1)n+g`, actual NPT and positive logarithmic PT norm, including zero squeezing.

The canonical loss-amplifier is an actual composition of the existing channels. Its unrestricted trace-class Weyl law, unique complete channel, all-reference composition and identity endpoint are proved. The original QSI infinitesimal CP matrix constructs its isotropic canonical core, with N=0 identity. At N>0 the original Y is positive definite, and the CFC-square-root matrices L,R are symplectic and reconstruct the original X,Y. Actual Gaussian conjugating Hilbert unitaries and the original anisotropic QSI semigroup remain unconstructed; the scalar core is not substituted for them.

There are **19 new modules, 199 additive declared audit targets and 12 independently stated propositions**. All 2,481 published targets are retained. These are not paper-completion percentages.

## Exact-source local evidence

[Immutable local receipt](https://github.com/IKEDAKAZUKI/Inflation/blob/b6fdc65923eab54d9a03923e31f4625db560a75f/verification/review-v36-verified-local/RESULT.json) SHA-256:
`d277ea59b37cbe188375e15ec18e4cfbd80f6f7d4a3e153dcf71ec43c7ff2562`.

All **30 verification stages**, the full incremental `lake build`, **31 guard suites / 1,282 executions**, and all **2,680 audit targets across eight generations** passed. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. All 19 new modules were freshly recompiled by the unchanged checked runner. All 531 source-input SHA-256 hashes were compared with the committed Git blobs before push. Source inventory SHA-256: `2e4b54bed14f254b47010639c4baa9cc29f58023f0b4fe76efa5b91354852c5e`. The pinned Lean version is 4.33.1 and all nine dependency revisions remained unchanged and tracked-clean.

The recovered failed `verification/review-v36-local/RESULT.json` remains byte-identical (SHA-256 `5da83d207727e4ddc2900ce41da6dfb9881552357a4595d44864f3f1fd317d99`). Its joined audit-filename Path error is fixed and covered by 29 executed regression cases. Historical and current failures/retries retain separate raw logs. Publication fields in a receipt describe its own verification time, not later GitHub publication.

## Original source and remaining work

[Scope and proofs](https://github.com/IKEDAKAZUKI/Inflation/blob/b6fdc65923eab54d9a03923e31f4625db560a75f/paper/REVIEW_V36_RESPONSE.md), [acceptance boundary](https://github.com/IKEDAKAZUKI/Inflation/blob/b6fdc65923eab54d9a03923e31f4625db560a75f/paper/REVIEW_V36_ACCEPTANCE.json), and [next original-source obligations](https://github.com/IKEDAKAZUKI/Inflation/blob/b6fdc65923eab54d9a03923e31f4625db560a75f/paper/NEXT_AFTER_V36.md).

The Drive manuscript hash `9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd` matches the preserved source snapshot. Original MS/QSI implementing dynamics, retained reference evolution, normalized measure-and-prepare including nonzero rank-one response, general EB/exact-zero/clock equivalence, quantitative Williamson negativity, general positive energy coordinates, maximal domains, integer Hankel, finite-turn geometry/jets and original ODE/numerical/figure certificates remain open.

## Cost and hosted verification

The production and maintenance workflows, old 28 guard suites, paper and dependency pins are unchanged. One necessary exact-head hosted integration was requested using the existing PR-ready trigger. It passed without reruns, repeated source pushes or workflow edits. No billing amount or independent alternative-kernel replay is claimed.

## Exact-head hosted result

[Lean verification #45 / attempt 1](https://github.com/IKEDAKAZUKI/Inflation/actions/runs/37146107659) completed successfully for `b6fdc65923eab54d9a03923e31f4625db560a75f`. The single Ubuntu build job `111270275125` ran from `2026-10-03T18:56:59Z` to `2026-10-03T19:04:17Z` (438 seconds of job wall time, not a billing estimate). The full library build and all eight audit generations passed.

The uploaded `axiom-audit.log` was downloaded and independently passed through the unchanged fixed-target validator on this exact source. All **2,680** targets were present, with no forbidden axioms. Its SHA-256 is `cf6af028558a401f4d7de27442ff3c5299f8a057ff7f9db004be9ba4efc4a651` (336559 bytes). Artifact ID: `11282620963`. The artifact expires at `2026-10-10T19:04:04Z`; the local complete audit is preserved in the committed receipt.

Exact-head workflow records: [{"run_id": 37146107659, "run_number": 45, "name": "Lean verification", "status": "completed", "conclusion": "success", "jobs": [{"id": 111270275125, "name": "build", "conclusion": "success", "runner_id": 1000001769, "steps": 11}]}, {"run_id": 37146050115, "run_number": 4, "name": "One-shot PR3 v33 local proof cache", "status": "completed", "conclusion": "skipped", "jobs": [{"id": 111270100483, "name": "export", "conclusion": "skipped", "runner_id": null, "steps": 0}]}].


<details>
<summary>Preserved earlier v35 publication record (historical)</summary>

## Published v35 with successful exact-head integration

Head `55aac56d5319760f1c5a3b2d2975b8221132404e`, tree `b8e18fbe73074bea38df088da99509a0d8df4609`, parent `7c90765e779b0e912181f7d0a5f8956061cfa435`. One guarded non-force push advanced `formalize/unified-manuscript`. All 500 frozen source inputs matched the committed Git blobs. Main remains unmerged.

## Exact-head hosted verification completed

**Lean verification #44, run 37089578564, attempt 1, SUCCESS** on head `55aac56d5319760f1c5a3b2d2975b8221132404e`. The full build, manuscript and proof-escape checks, complete seven-generation audit, and audit artifact upload succeeded. It started at 2026-10-03T02:22:22Z and completed by 02:28:35Z.

Artifact `11262116665` was downloaded through the connector. Its 33,382-byte ZIP was independently SHA256-verified against GitHub's digest `68af92f2f94a5dc11b6957cc142ff2047752593b82bba93b1150b5bc4a9c8e0e`. The extracted 315,638-byte audit log has SHA256 `376959279f150b46bb2f560b6dd486eee061e97cbb30cc3dc8fc25d7c106602b`, identical to the completed local audit log. The published validator was executed again on the downloaded log and passed **2481/2481 targets**, counts `[1971,106,103,102,103,55,41]`. No targets or allowed-axiom checks were removed.

The local receipt remains immutable and its publication/hosted-CI fields describe the earlier local verification time. The subsequent publication and CI results are recorded separately here. Declaration counts are not paper completion percentages, and the axiom-dependency audit is not an independent replay of every imported proof term.

Five mathematical modules and four independent specifications prove strong differentiation of the original joint Weyl group on the entire original common quadrature domain, recover the literal coordinate graph from a strong derivative, and derive affine graph transport from an actual unitary's all-direction bounded Weyl law. The v34 mixed-state theorem then supplies finite energy, mean Sd+b, and covariance SVS^T of the same joint output. An actual unitary and its Weyl law remain explicit inputs. General original MS/QSI implementing dynamics, retained-environment output covariance, maximal individual generator domains, measure-and-prepare, EB/clock equality, and original numerical certification remain unfinished.

The local final run passed all 17 stages, including fresh recompilation of six modules (five mathematics plus one independent-specification module), full `lake build`, all 28 guard suites with 1085 executions, and all 2481 fixed targets in one seven-generation audit. Counts are [1971,106,103,102,103,55,41]. The unchanged allowlist is propext, Classical.choice, Quot.sound. Local receipt SHA256 is `bd772a756d0c156c593a2c96fcec0554024b1d1bac451fd3929d7aa94008e505`. Its 500-input inventory SHA256 is `11855e82a3c066b4dfc678059c48ae140759f4453c8f4a0c7357ed26eb31512e`. All nine pinned dependency repositories were checked before and after verification. Lean remains 4.33.1.

The checked compiler runner now propagates failures/timeouts and atomically commits a new nonempty olean only after success and source-hash agreement. Structured guard records retain every child's exit status and reject missing/ambiguous counts. The same 24 old suites total 939 executions. The former 809 omitted four legacy-format suites totaling 130; immutable v34 receipts remain unchanged, with a separate accounting supplement. Counts measure executions, not unique paper claims or completion percentages.

The original production and legacy maintenance workflows are byte-identical. Publication used no transport Actions jobs. One exact-head hosted integration was executed successfully on this existing PR, preserving the single-Ubuntu/project-only-cache/30-minute configuration. No rerun was requested. The prior v33 cache workflow produced a separate skipped run record 37089503461. There was one executed CI run and one skipped legacy record. No import/cache transport Actions jobs were run. No billing data was accessed. Full-paper completion remains false.

<details>
<summary>Historical v34 publication record (guard count supplemented above)</summary>

## Published v34 with successful exact-head integration

Head `7c90765e779b0e912181f7d0a5f8956061cfa435`, tree `56e34874b1af9c6b88258babb0ec82e7d48c7987`, parent `37dea7f756c5aedd61c29748e5953d3bad7f0909` on `formalize/unified-manuscript`. On October 2, 2026, one guarded non-force Git push imported the exact previously prepared v34 commit. GitHub readback confirmed the commit, parent and tree. Main remains unmerged.

**Lean verification #43, run 37046306486, attempt 1 succeeded on this exact head.** The full project build, proof-escape and manuscript checks, complete fixed-target audit and artifact upload all succeeded. The run started at 2026-10-02T18:16:21Z and was completed by 18:22:19Z. No rerun was requested.

Artifact `11245360517` was downloaded and independently rehashed. ZIP size is 33,046 bytes and SHA256 is `081669f5504b5d5cf68f0e83f5cdeab216fa675e190265bc4353071d661b14b4`, matching GitHub's digest. The 311,167-byte `axiom-audit.log` has SHA256 `70d4a294bd1c25654cd8282261ad9643537a1e3cdbc81212dc99893dc08dce5c`. The published six-generation validator was executed again against this downloaded log and passed **2440/2440 targets**, with counts `[1971, 106, 103, 102, 103, 55]`. The allowlist remains `propext`, `Classical.choice`, `Quot.sound`.

## Publication integrity

The original 97,056-byte bundle was SHA256-verified (`a231639ab7d46709123a231a8723cdc75364da4a23ef0716601b627b1e2028ae`). All 478 frozen source inputs were checked against the candidate Git blobs immediately before the push. The delivered archive's 1005 manifest entries were also rehashed without mismatches. The original workflow files and dependency pins are unchanged. A temporary isolated clone on the authorized Mac was used, preserving existing user worktrees. The temporary owner-only Drive transfer copy was deleted.

## Mathematical scope retained from the verified update

Six new mathematical modules and one independent specification module connect finite Fock energy to the original mixed-state HS-Gram covariance domain. For actual Hilbert-Schmidt factorizations rho=T T* and actual quadrature images, finite energy is derived before means and covariance are identified. Actual unitary affine graph transport gives finite output energy and covariance transport for finite-energy mixed inputs. The source-facing wrapper refers to the same C.sourceTMSVOutput. Construction of the factorization and quadrature images for the general original Gaussian MS/QSI output remains required. No manuscript claims, preparation surfaces, retained environments, or energy conventions were changed.

## Frozen local verification versus later hosted verification

The immutable local receipt `verification/review-v34-local/RESULT.json` has SHA256 `d86de950d42108c0d798f01cdf0eeea714cfa2aae32f79a307bea64692a57ffe`. It records successful recompilation of 7 new modules, 4 independent specifications, 55 new fixed axiom targets and 24 guard suites with 809 tests. Lean remains pinned at 4.33.1. The earlier local full-root load stopped at its 360-second bound. That timeout remains recorded. The receipt fields saying that push and hosted integration had not yet happened describe the original local-verification time and are preserved unchanged.

The later successful hosted CI #43 supplies the full-build and combined 2440-target integration evidence for the published v34 head. In addition, 75 v34 audit-guard tests and 37 v34 contract-guard tests were rerun successfully during publication. Declaration and guard counts are not paper-completion percentages. The axiom audit reports dependencies rather than independently replaying every imported proof term.

The previous v33 exact-head CI #42, run 36667359258, succeeded on v33. Earlier PR wording that it was still running has been corrected. Its success is recorded separately from the new v34 integration.

## Actions and cost controls

This publication used **one executed full integration run**, #43, attempt 1, with no reruns and no import/cache transport jobs. The original v33 one-shot cache workflow also produced run record `37046182329` on push, with conclusion `skipped` under its original exact-base guard. Thus there are two workflow run records for the published head, one successful integration and one skipped legacy cache workflow.

The production workflow is unchanged and retains a single Ubuntu job, project-only cache, exact-head checkout, concurrency, pipefail and a 30-minute cap. No billing information was accessed, so no monetary cost is claimed. Repository visibility and main were not changed.

## Remaining original-paper obligations

Full-paper formalization remains incomplete. General Gaussian implementers and original MS/QSI reference evolution, the same retained environment and preparation, general output covariance identification, normalized measure-and-prepare including nonzero rank-one X, general EB/exact-zero/clock equivalence, general positive h_S, quantitative Williamson, maximal generator domains, integer Hankel, finite-turn geometry and original validated ODE/root-count/interval-purity/numerical/figure obligations remain open. `actual_positive_pt_implies_gaussian_threshold` is unchanged, with its original conditional premises.

</details>


</details>


</details>


</details>


</details>


</details>


</details>


</details>


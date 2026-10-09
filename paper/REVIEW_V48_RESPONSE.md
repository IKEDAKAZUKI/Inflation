# v48. Latest-PDF Theorems 1 and 2

The authoritative source is the attached 21-page PDF *No Unique Quantum-to-Classical Transition: Inflationary Perturbations as Quantum Channels*, by Kazuki Ikeda and Yaron Oz. Its SHA-256 is `9a1dd2d94e8b6fdf31a9c1073a3e967e9fed25a81308749589e4af66bea011ef`. The exact bytes, the latest feedback and a theorem transcription are registered in `LATEST_PDF_SOURCE_V48.json`. The PDF is unchanged. A matching TeX source has not been obtained. Earlier TeX files and source registries remain historical sources with their original identities.

The feedback identifies Theorem 1 on page 6 and Theorem 2 on page 8 as the immediate completion target. Appendix A and Appendix B provide their analytic prerequisites. Numerical finite-turn certificates and later QSI, geometry and phase-fixed Schrödinger results are preserved outside this target.

## Exact B5 tails

`LatestPDFUVData` supplies the original coefficients and the B14 envelope. The PDF-facing data structure has no free error-envelope fields. The three tails are defined by their actual source formulas.

* The oscillatory primitive is `improperIntegralAtTop`, the limit of genuine finite-interval integrals. Its existence and local integrability are explicit hypotheses.
* `exactOscillatoryTail` is the supremum of the norm of this primitive on the whole preparation tail. Nonemptiness, boundedness, nonnegativity and antitonicity are proved. Boundedness uses local absolute continuity on a finite interval and the vanishing improper tail on the remaining half-line.
* The remainder and turn tails are the integrals of the original nonnegative functions. Their antitonicity and nonnegativity are proved on the positive domain. Convergence of each component is derived from convergence of their nonnegative sum.

`LatestPDFUVHypotheses.toUVHypotheses` instantiates the reusable UV theorem with these exact tails. Both integral-tail inequalities become equalities. The B14 multiplier-tail inequality retains the exact oscillatory and remainder tails. The theorem allows general profiles `r(x) -> rInf != 0` and general initialization errors tending to zero. No `1/x` rate is added to the general theorem.

## Independent Bunch-Davies identification

`GeneralUVPositiveFrequencyBoundary` is an independent predicate on a complex 4 by 2 mode family. It requires local absolute continuity, the original raw mode equation almost everywhere on x>0, and the dressed boundary value

    [U0(x) UBS(x)]^(-1) M(x) -> Fplus.

It contains no proposed normalized fundamental matrix and no covariance identity. Existence follows from the constructed real normalized solution W. A bounded real-linear realification map transports any other candidate's AC regularity, ODE and boundary value. The general locally-L1 uniqueness theorem identifies the realifications, and `modes_reconstruct` identifies the complex modes. Consequently

    Re[M(x) M(x)^dagger] = W(x) W(x)^T / 2.

The same W proves the canonical sesquilinear and bilinear mode normalizations. The raw propagator is independently specified by its ODE and identity initial value and is identified with `W(x) W(t)^(-1)`. Exact mode and covariance transport, including equation 48, follow for all positive x and t.

## Quantitative Theorem 2 on one flow

`latestPDF_theorem2` constructs one W and one independently characterized BD mode family M. The quantitative conclusions use these same objects. The arbitrary joint preparation covariance family Sigma(t) and the fixed channel environment VE are separate arguments. There is no equality between the entropy block of Sigma(t) and VE, and no product-state requirement on Sigma(t).

For each fixed background, fixed final x and fixed environment, the theorem supplies constants C, Cy, Csigma and a preparation threshold t0 outside the quantifier over t. It proves the source equation 45 and equation 47 with the exact epsilonUV(t), and proves the corresponding y estimate. The single-environment identity `y=nuE*|1-tau|` supplies the y estimate at all ranks. This includes the regular-stratum clause in the PDF.

`latestPDF_theorem2_with_periodicity` also proves that the three one-period invariant differences tend to zero. The original proof compares the reduced response after removing the input free rotation, using the small sum of two approximately opposite matrices. It does not assert periodicity of raw propagator entries or a nonzero response amplitude at every final scale.

`latestPDF_raw_generator_identification` recovers the given raw generator from the original interaction-picture equation 43. No replacement raw equation is introduced at the PDF boundary.

The local regularity behind “symplectic dynamics” is stated explicitly as locally-L1 raw coefficients, locally absolutely continuous solutions and an a.e. ODE on x>0. The new result is the fixed-background, fixed-final-x theorem. The source's discussion of uniform compact parameter families is not promoted to a new uniform theorem.

## Theorem 1 and pre-Theorem-2 channel statements

`latestPDF_theorem1_all_reference` retains arbitrary reference index type, arbitrary density input and operational separability of the actual output. The original all-rank construction covers tau<0, rank-one tau=0 and the zero response. The scalar threshold is connected to that operational statement.

The full-type specifications also retain the actual characteristic-function law, uniqueness of the same Gaussian channel, all-rank mixed-input moment transport, the original CP factorization, normalized positive measurement weights and actual prepared densities. Invertible and sharp rank-one measurement/preparation formulas are equalities of the original trace-class outputs. Rank zero is an actual reset of every complex trace-class input. Equation 36 is exported for every fixed finite n>0, including an arbitrary positive reference Hamiltonian and an exact positive energy budget. No n=0 entangled-input test is asserted.

## Full types, analytic corollaries and verification

`LatestPDFCoreSpec.Theorem2` explicitly lists all 18 source assumptions and all 16 output fields, followed by qualitative periodicity. It existentially quantifies W and M once. The proof constructs the source-hypothesis structure and discharges the fully written output proposition. The specification accepts no conclusion as a caller hypothesis. Theorem 1 and 24 supporting statements give 26 complete PDF-facing propositions.

The existing analytic constant-coupling state/channel separation is rechecked as a supporting proposition. Its final scale is existentially chosen before the preparation limit, as in the source discussion around equation 49. No claim about a prescribed x=10 numerical bound is added.

The immutable result in `verification/review-v48-final-core-r1/RESULT.json` is the authority for current verification and completion flags. The target is `Mukanov.Paper.LatestPDFCore`. Every new module is freshly compiled from absent generated objects. Earlier analytic dependency objects are reused with source and pinned dependency checks. Full types and selected axiom dependencies are recorded separately. Every new declaration and the named preserved semantic dependencies are audited. The old numerical branches remain preserved and are excluded from this targeted build.

Reproduction commands from the repository root are

```sh
lake build Mukanov.Paper.LatestPDFCore
lake env lean LatestPDFCoreTypeAudit.lean > latest-pdf-types.log
python3 scripts/latest_pdf_core_audit.py types latest-pdf-types.log
lake env lean LatestPDFCoreAxiomAudit.lean > latest-pdf-axioms.log
python3 scripts/latest_pdf_core_audit.py axioms latest-pdf-axioms.log
python3 scripts/test_latest_pdf_core.py
```

The source contract verifies the latest PDF identity, full specification text, analytic dependency closure and every protected predecessor file. The original source registry, Lean/mathlib pins, numerical certificates and workflows remain intact. Mutation tests cover changed types and error functions, added BD covariance premises, lost all-rank boundaries, altered source fingerprints, missing audit targets, forbidden axioms and truncated logs.

## Publication and remaining whole-paper work

Publication is restricted to one ordinary non-force push on the existing branch, with `[skip ci]`. No activation label, workflow dispatch, ready-for-review transition or hosted rerun is requested. Any posted success status is explicitly labeled local. The local matching-source verification is not described as a hosted CI result.

Theorem 1 completion, Theorem 2 completion, analytic corollaries and whole-paper completion have separate fields in the verification result. Whole-paper completion remains false. The remaining whole-paper work includes integer-order Hankel/QSI identification, regular metaplectic sections with common operator domains and a phase-fixed generator, a global strong lift, complete covariant action/geometry and smooth completion, and additional parameter-region or figure certificates. These are outside the immediate two-theorem target specified by the attached feedback.

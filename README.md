# Inflation — Lean 4 formalization

Lean 4 formalization of the Mukhanov–Sasaki / Gaussian-channel manuscript.
This repository is still an in-progress formalization of the full paper.

## Review v18: actual QSI joint laws and source accuracy

Eight probability/accuracy modules and independent source-facing specifications
extend the review-v16 base. The exact and slow one- and two-time Gaussian laws
are constructed from a positive shared-noise Gram covariance. Their source
cross-time covariances are proved, rather than discarded or assumed. Singular
covariances and coincident observation times remain in scope.

The genuine infimum-over-all-couplings Wasserstein distance now controls the
whole Gaussian energy input class and every real observation pair in a suffix
window. Its upper supremum equals the source endpoint expression. Microscopic
quantum positivity derives diffusion PSD and strictly positive stationary
normalization. Actual coherent mean witnesses exclude earlier certified clocks.

The four rational fixed-time enclosure obligations have a proved **conditional**
composition theorem. They are **not certified numerical data**: no instance of
`QSIReviewFixedTimeBounds` for the actual Hankel benchmark is supplied.
Full-paper formalization is **not complete**. Actual Hankel normalization and
intervals, Bures equality, all-reference operator EB/TMSV semantics, original
locally-L1/AC UV generality and the remaining finite-turn claims stay open.
See `FORMALIZATION_STATUS.md`, `paper/REVIEW_V18_ACCEPTANCE.json`, and the
fingerprinted local preflight evidence under `verification/review-v18-release/`.
The full library and complete manifest are independently checked by the hosted
exact-head CI; a local preflight record is not a substitute for that result.

The existing hosted workflow is unchanged. Ordinary batched pushes do not start
Actions; a single exact-head verification can be requested after local checks.

## Preserved review v15: global MS/BD flow and normalized shell diffusion

One fundamental matrix now exists on the entire positive half-line, rather
than being chosen separately for each final scale. The independently specified
raw positive-frequency mode is unique on that domain. Exact preparation-surface
covariance transport, quantitative vacuum-like preparation convergence, and
Gaussian CP with a fixed physical mixed environment use that same flow.
No regular continuation through the singular endpoint x = 0 is asserted.

`QSI/ShellDiffusion` constructs the diffusion matrix from complex mode amplitudes.
Their normalized Wronskian derives its determinant and infinitesimal CP, hence
actual finite-time matrix CP and stationary uncertainty. The actual Gaussian
threshold is unique, and its exact time set is a closed half-line. These last
uniqueness/time-set proofs existed at the base revision but were omitted from
the fixed axiom manifest; review v15 adds their explicit audit coverage.

This does not prove the Hankel special-function Wronskian, normal bosonic-channel
semantics, arbitrary-reference separability, joint QSI Gaussian laws or the
numerical/figure claims. Review v16 adds genuine coupling lower bounds, not the
complete QSI synchronous-coupling construction. Original coefficient
generality and compact-parameter uniformity remain distinct obligations.
Read `FORMALIZATION_STATUS.md`, `COVERAGE.md`, and `paper/CLAIMS.yaml` for scope.
The review-v10 text drafts remain historical and are not counted as proofs.

## Source identity

`paper/manuscript/main.tex` is the unchanged formalization-aligned source with
179 equation labels. The exact Drive source requested on September 15 is also
preserved at `paper/versions/drive-20260910-manuscript.tex`.
`paper/SOURCE_VERSIONS.json` hashes both versions and records six renamed or
reorganized labels. Label correspondence is not a mathematical-equivalence claim.

## Verification

```sh
lake build
python3 scripts/check_source_versions.py
python3 scripts/check_claims.py
python3 scripts/prepare_release_audit.py
lake env lean GeneratedReleaseAudit.lean > axiom-audit.log
python3 scripts/check_axioms.py axiom-audit.log
```

`python3 scripts/verify_release.py --output verification/local-release` runs the
full release gate with immutable input hashes. All project modules must be
reachable from the root. Independent specifications and a fixed axiom manifest
are checked in addition to proof-escape and negative guard tests.

## CI cost policy

Ordinary pushes do not trigger the expensive workflow. It runs only on an explicit
ready-for-review transition or manual dispatch. The workflow uses the exact head,
cancels superseded runs, keeps mathlib's precompiled cache, disables whole-.lake
GitHub cache archives, and retains the 20-minute job limit and all verification gates.

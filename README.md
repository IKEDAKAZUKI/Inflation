# Inflation — Lean 4 formalization

Lean 4 formalization of the Mukhanov–Sasaki / Gaussian-channel manuscript.
This repository is still an in-progress formalization of the full paper.

## Review v16: QSI deterministic/probability bridges

Seven new modules derive the actual slow response error, the fast-only shared-noise
integral, and the finite-time two-scalar noise determinant. Genuine probability
couplings define an ENNReal squared Wasserstein cost, with a proved mean lower
bound and finiteness before conversion to Real. A synchronous coupling is also
constructed from two measurable maps of the same probability space, proving
the genuine transport upper bound by their expected squared difference. The coherent probe satisfies the
source uncertainty and exact energy constraint and maximizes every finite stacked
response in one common direction. The certified accuracy clock retains the source
infimum, infinity convention, endpoint cases and logarithmic interior crossing.

Full-paper formalization is **not complete**. In particular, the physical joint
QSI Gaussian law and its synchronous transport upper bound, actual Hankel
normalization/enclosures, the four benchmark interval certificates, and operator
EB semantics are not supplied by these results. Consult the explicit scopes in
`FORMALIZATION_STATUS.md` and all fifteen review items in
`paper/REVIEW_V16_ACCEPTANCE.json`.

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

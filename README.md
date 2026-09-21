# Inflation — Lean 4 formalization

**Full-paper formalization remains in progress.** The current scope is recorded
in `FORMALIZATION_STATUS.md`; the twelve current review conditions are in
`paper/REVIEW_V20_ACCEPTANCE.json`. Earlier status files are retained in history.

## Review v20: actual Hankel input and the source resolvent

The original canonical Hankel input at `(mu,sigma_c)=(1/5,1/10)` is now connected
to the previously proved fixed-time certificate. This is no longer a theorem
about arbitrary shell amplitudes supplied with assumed normalization and bounds.

The proof constructs canonical regularized 0F1/Bessel/Hankel functions, proves
the signed Wronskian, cancels the original complex phase exactly, and certifies
actual s,q membership in the existing box by finite rational proofs with analytic
remainders. Canonical Gamma values are bounded from their integral representation,
not by assuming the review's external Stirling remainder. The negative initial
Bessel-series factor is retained. No numerical special-function oracle is trusted.

The same original diffusion satisfies

```
N_acc(n=1) <= 1/10 < T_G < 3/10 <= N_acc(n=10)
```

at M=15 and tolerance=1/1000. A nonempty open region in the original physical
(mu,sigma_c) plane preserves both orders. Joint parameter continuity is proved
with a locally uniform summable majorant; continuity of N_acc is not assumed.
The noninteger-order chart is explicit and is not a global integer-order extension.

The existing three-protocol shared-noise error integral is also proved equal
to the manuscript's general resolvent formula. Invertibility of A+lambda_p I
comes from the physical parameters, and the product order B^-1*(exp(NB)-I)*D*c
and sqrt(mu) factor are preserved. No commutation of D with the drift is assumed.

## Preserved results and verification scope

The prior concrete MS/BD results, actual QSI slow probability/accuracy layer,
source 2x2 Bures identity including singular covariance, arbitrary finite Gaussian
coupling replacement, all-three-protocol finite-J laws and bounds, coincident
D2(u,u)=D1(u), and normalized box certificate are retained unchanged in scope.

26 new Lean files include three name-preserving dependency refactors; 138 new
public results and independent source contracts extend the fixed audit from
841 to 979 targets. All 169 project modules are reachable from the root.
These counts are not percentages of manuscript completion.

`Paper/ReviewV20Spec.lean` checks the literal canonical input, original source
clocks, physical open set and source three-protocol resolvent. The existing
allowed axioms remain only `propext`, `Classical.choice`, and `Quot.sound`.
No proof-escape gate, original theorem target or manuscript hash is removed.

## Important completion boundary

T_G is the Gaussian matrix threshold; it is NOT yet identified with the
all-reference operator-level entanglement-breaking time. Actual bosonic
states/POVMs/normal channels, TMSV operator semantics, original locally-L1/AC
Theorem2 generality, uniform/sharp UV and retained-environment noise periodicity,
finite-turn geometry/jets/validated ODEs, quoted numerical values and figures
remain distinct obligations. The actual Hankel fixed-time witness is certified;
that does not certify every approximate number in the paper.

## Reproduce the verification

The original Lean and mathlib pins, both manuscript snapshots and the bibliography
are preserved. With the pinned Lean environment:

```sh
lake exe cache get
python3 scripts/check_imports.py
python3 scripts/check_proof_escapes.py
python3 scripts/test_audit_guards.py
python3 scripts/test_claim_guards.py
python3 scripts/test_source_version_guards.py
python3 scripts/check_coverage.py
python3 scripts/check_claims.py
lake build
python3 scripts/prepare_release_audit.py
lake env lean GeneratedReleaseAudit.lean > axiom-audit.log 2>&1
python3 scripts/check_axioms.py axiom-audit.log
```

`check_claims.py` also deterministically regenerates both the existing boundary
certificate and all eight new Hankel finite proof modules. The claim test suite
includes six new negative Hankel source-integrity tests. Source equality tests
are integrity checks, not a substitute for Lean's mathematical proof.

```sh
python3 scripts/generate_hankel_certificate.py --root .
```

Local source fingerprints and new-target evidence are in
`verification/review-v20-release/`. The exact-head hosted run recorded on PR#3
is the independent full-library/full-manifest check; previous successful runs
do not verify a new commit. The pre-push local record and CI result are separate.

## Cost controls

QSI thresholds and boundary-source certificates are separated from unnecessary
Paper/MS/BD and Bures dependencies, preserving their old theorem names and
statements. Gamma finite sums use 32-term lemmas, and large arithmetic proofs
restrict their premise sets. Ordinary pushes do not start CI; changes are batched
before an exact-head integration run. The hosted single-job, bounded-runtime
workflow and mathlib distribution cache remain in use. Runtime improvement is
not inferred from source refactoring; actual new-run timing is reported on PR#3.
The original20-minute timeout is retained. GitHub rejected the proposed timeout
edit because the OAuth connection has no workflow-edit scope; that edit was
reverted before publication. No extra job, trigger or CI run resulted from it.
Account billing has not been accessed.

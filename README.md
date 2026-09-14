# Inflation — Lean 4 formalization

Lean 4 formalization of the formalization-aligned Mukhanov–Sasaki / Gaussian-channel manuscript.

The canonical formalization-aligned input for this branch is the byte-for-byte snapshot `paper/manuscript/main.tex`: **179 distinct `eq:` labels**, SHA-256 `1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`. CI hashes and parses the source directly against `COVERAGE.md`; the exact `paper/manuscript/references.bib` is also pinned by `paper/REFERENCES_SHA256`. `paper/versions/` preserves the exact aligned-179 and submission-164 source snapshots separately; label count alone is never treated as a version identifier.

## Current architecture

The formalization uses the manuscript's mode-first phase-space order `(q_S,p_S,q_E,p_E)` with mathlib-native matrices. Algebraic helper results are separated from paper-facing semantic closure. Scalar CP/EB inequalities and TMSV threshold algebra are not presented as substitutes for semantic entanglement breaking, and Theorem 2 is not declared proved until the dressing–Volterra–covariance/response chain is actually closed.

See `FORMALIZATION_STATUS.md`, `COVERAGE.md`, and `paper/CLAIMS.yaml` for the exact state. The claim registry covers theorem, proposition, corollary, lemma, prose-mathematical, numerical, and figure claims in addition to labeled equations.

## CI cost policy

The expensive GitHub Actions job runs only when a draft PR is explicitly marked **ready for review** (or by manual dispatch). Ordinary branch pushes, draft synchronization, and PR reopening do not trigger the build. Superseded runs are cancelled, mathlib dependencies are cached, and the workflow performs one build plus coverage/proof-escape/allowlisted-axiom checks.

## Review-v8 construction

`Mukanov/Persistent/UVCompletion.lean` and `UVPositiveScale.lean` connect the
canonical normalized solution to quantitative bounds, the original frame and
constructed continuation to every positive final scale. This closes the
continuous-coefficient state-side assembly, NOT full manuscript Theorem 2:
channel phase-periodicity, concrete MS/BD and the remaining semantics still
need their own proofs. See `FORMALIZATION_STATUS.md` for exact hypotheses.

Mathlib's precompiled cache remains enabled. Whole-.lake GitHub cache saving
is disabled because it exhausted runner disk space in run 22. Ordinary pushes
still do not trigger expensive CI.

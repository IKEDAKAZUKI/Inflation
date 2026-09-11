# Inflation — Lean 4 formalization

Lean 4 formalization of the formalization-aligned Mukhanov–Sasaki / Gaussian-channel manuscript.

The canonical input supplied for this revision has **179 distinct `eq:` labels** and SHA-256 `1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`. `paper/equation_labels.generated.tex` is regenerated from that source rather than maintained independently, and CI checks it against `COVERAGE.md`. The source digest is retained explicitly so a future native `main.tex` snapshot can be verified byte-for-byte.

## Current architecture

The formalization uses the manuscript's mode-first phase-space order `(q_S,p_S,q_E,p_E)` with mathlib-native matrices. Algebraic helper results are separated from paper-facing semantic closure. Scalar CP/EB inequalities and TMSV threshold algebra are not presented as substitutes for semantic entanglement breaking, and Theorem 2 is not declared proved until the dressing–Volterra–covariance/response chain is actually closed.

See `FORMALIZATION_STATUS.md` and `COVERAGE.md` for the exact state.

## CI cost policy

GitHub Actions runs only on pull requests or manual dispatch, not on every push. Superseded runs on the same PR are cancelled, mathlib dependencies are cached, and the workflow performs one build plus coverage/proof-escape/axiom-audit checks.

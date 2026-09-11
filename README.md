# Inflation — Lean 4 formalization

This repository formalizes the aligned inflation manuscript on Gaussian channels, persistent-coupling Mukhanov–Sasaki dynamics, finite turns, and quantum stochastic inflation.

## Reproducibility and proof policy

- Lean 4 and mathlib are pinned to **v4.33.1**.
- Checked theorem code may not contain `sorry`, `admit`, or a project-local `axiom`.
- `paper/equation_labels.txt` is an exact label manifest extracted from the aligned manuscript supplied with this formalization pass.
- `COVERAGE.md` is CI-checked against every `eq:` label in the manuscript; the current aligned revision contains 179 distinct labels.
- Numerical roots, fitted slopes, negativity values, purity values, and parameter-grid classifications remain separate from theorem claims until interval/ODE certificates are present.

## Current machine-checked core

The first integrated layer closes the reusable algebraic/logical backbone: the exact `2 × 2` symplectic identity, phase-conjugating CP ⇒ Gaussian-EB threshold, the finite-energy TMSV threshold equivalence, the EB-revival obstruction to CP divisibility, the QSI response determinant law and EB persistence, the analytic slow-protocol endpoint bound and interior accuracy-time substitution, and strict-ordering stability under a quantitative gap.

`Mukanov/Persistent/UVStateChannel.lean` also installs the formal hypothesis/conclusion interface for the revised Theorem 2 so that the decomposition, dressing, Volterra-at-infinity, Bunch–Davies identification, and nontrivial-orbit proofs can be discharged without changing the paper-facing theorem shape.

## CI cost policy

GitHub Actions runs only for pull requests or manual dispatch. There is deliberately no `push` trigger. `concurrency.cancel-in-progress` prevents overlapping runs on the same PR. This allows large batches of formalization work to be pushed without charging Actions minutes for every intermediate commit.

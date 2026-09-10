# Inflation — Lean 4 formalization

Machine-checked formalization accompanying the inflation manuscript on Gaussian channels, persistent-coupling Mukhanov–Sasaki dynamics, finite turns, and quantum stochastic inflation.

## Policy

- Lean 4 / mathlib is pinned reproducibly.
- No `sorry`, `admit`, or project-local `axiom` is permitted in checked theorem code.
- `COVERAGE.md` tracks every `eq:` label in the current aligned manuscript.
- Numerical benchmark claims are separated from analytic theorems until interval/ODE certificates are available.
- CI is intentionally pull-request/manual only so intermediate pushes do not consume GitHub Actions minutes.

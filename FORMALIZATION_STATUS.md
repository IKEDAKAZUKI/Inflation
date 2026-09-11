# Formalization status

This repository is an auditable in-progress formalization of the aligned manuscript. A theorem is marked closed only when Lean elaborates the derivation without `sorry`, `admit`, or project-local `axiom`.

## Section II — Gaussian channels

Closed core: exact two-by-two symplectic identity; scalar CP/EB threshold algebra; phase-conjugating CP implies the Gaussian EB threshold; pure-environment threshold equivalence; finite-energy TMSV zero-negativity threshold equivalence at the scalar Gaussian/PPT layer.

Remaining closure: symplectic block dilation from the Mukhanov–Sasaki propagator; characteristic-function channel semantics; complex PSD equivalence of the scalar CP criterion; constructive Gaussian measure-and-prepare realization; Weyl/POVM all-reference-state semantic definition of entanglement breaking; full Schur-complement derivation of the finite-energy TMSV PPT criterion.

## Section III — persistent coupling and ultraviolet theorem

Closed core: beam-splitter scalar-block algebra; quantitative regular-stratum square-root bound; generic two-subsequence nonconvergence theorem; constant-slow-roll period algebra; paper-facing theorem interface.

Remaining closure: interaction-picture generator decomposition; oscillatory primitive and uniform tail; near-identity dressing; integrable transformed generator; normalized Volterra fundamental matrix at infinity; quantitative tail bound; one-period response/noise estimates; covariance convergence; Bunch–Davies identification; explicit Mukhanov–Sasaki preparation subsequences and their distinct determinant limits; marginal-environment periodicity.

## Section IV — finite turn

Closed core: the general theorem that EB revival excludes CP divisibility.

Remaining closure: background/tubular metric/potential reconstruction; Hamiltonian derivation; smooth global completion and jet preservation; certified ODE/interval enclosures for roots, negativity, purity and parameter-grid claims.

## Section V — QSI

Closed core: QSI drift/symplectic algebra; constant-generator matrix-exponential response semigroup core; response-determinant scalar law and EB-persistence logic; slow one-time bound, endpoint maximum and interior crossing substitution; strict-ordering gap stability and continuous-ordering open-set core; response-memory block identity; elementary two-time max bound.

Remaining closure: exact diffusion covariance integral and its semigroup law; Gaussian CP integral proof; determinant of the response from the matrix exponential; Hankel/Wronskian diffusion-mode construction; finite-dimensional Gaussian probability laws; project-local Wasserstein coupling definition and Gaussian formulas; synchronous-coupling certificate; multi-time bound; actual parameter witnesses for both orderings; certified figure grids and normalization-crossing numerics.

## Numerical policy

The manuscript itself keeps finite-turn roots, fitted amplitudes/slopes, negativity/purity values and QSI grid crossings numerical until an interval/certificate layer exists. The Lean repository follows that distinction rather than turning floating-point output into theorem statements.

# Mathematical scope and source identity

The library exposes the manuscript-numbered results through
`Inflation.Cosmology`. `paper/source.json` identifies the accompanying PDF,
matching TeX, figures, authors, date, and equation labels. The verification
requirements pin that registration and its file fingerprints.

## Gaussian channels

For a symmetric real noise matrix $Y$, `physical_iff_noisePSD_and_CPScalar`
proves the equivalence between the complex Gaussian CP matrix condition and

$$
Y\succeq0,\qquad \sqrt{\det Y}\ge\frac{|1-\det X|}{2}.
$$

The operator-level entanglement-breaking and finite-energy theorems accept
`ActualGaussianWeylLaw` and `GaussianChannel1.Physical` as explicit hypotheses.
Their conclusions concern arbitrary density inputs and external references,
and the trace norm of the same output partial transpose. The constructed
Mukhanov–Sasaki channels obtain their positive, trace-preserving reference
extensions through unitary dilation and partial trace. Their Gaussian CP
matrix condition follows from symplecticity and environmental uncertainty.
These interfaces distinguish the scalar reduction of a matrix condition from
the concrete operator-channel construction.

## Ultraviolet limits

Theorem 1 constructs the same normalized fundamental matrix and independent
BD modes for covariance convergence and fixed-environment channel periodicity.
`retained_environment_periodicity` additionally uses the entropy marginal at
each preparation scale and proves the retained-channel estimate of equation
(52). The constant-turn model has an inverse-square environmental increment
and an inverse-linear complete invariant increment.

`UniformUVHypotheses` specifies shared control for a parameter family. It
includes the original raw dynamics and normalization, a common integrable
multiplier majorant, uniform tail convergence, a common normalized inverse
estimate, a finite-scale propagation bound, and a fixed-environment determinant
bound. `uniform_environment_periodicity` chooses constants and a threshold
before quantifying the parameter and observation scale. The shared Volterra
inverse estimate remains an explicit family hypothesis. The companion
pointwise estimates expose the quantitative route from those controls to
channel invariants.

The concrete normalized model instance in this release is the constant-turn
de Sitter Mukhanov–Sasaki generator. Other background families can use the
general UV interface after establishing their coefficient and frame hypotheses.

## Features and phases

The feature-response theorem propagates the full correlated BD covariance.
Its denominator is proved positive. The error is controlled by
$C(|g|+g^2)/t$, with a uniform $C_G|g|/t$ bound on each prescribed interval
$|g|\le G$. The harmonic-envelope error is also controlled at finite preparation.

`featureFastPhase` is the principal value of `Complex.arg`. Its formalized use
is through trigonometric identities in the observable. A real-valued phase
expansion on an interval uses a nonvanishing leading complex response and a
chosen continuous phase lift. Observable and envelope estimates are the
phase-related conclusions supplied by the current public interfaces.

## Constant-turn modulation

Theorem 2 constructs the physical connection data and proves the UV-then-late
ordered sech limit for every nonzero real coupling and nonnegative bare mass.
The Appendix E29 estimate retains every strict subgap exponent, including the
repeated-root case. Its constants and thresholds precede both independent
physical scales. The [Appendix E guide](AppendixE.md) explains the complete
construction.

## Numerical and model-dependent content

The paper's figures, fitted coefficients, parameter scans, and finite-turn
purity curves are computational illustrations. The general implication from
EB revival to failure of CP divisibility is an operator theorem. Pointwise
finite-turn roots and continuous-time purity behavior require separate
numerical certificates for their specified initialization and time domain.
Covariant background completion and stochastic-inflation Wasserstein analyses
are separate mathematical parts of the manuscript.

## Source maintenance

The software release fixes the Lean toolchain, dependency commits, complete
public theorem specifications, and source fingerprints. The manuscript is
versioned independently by its registered PDF and TeX hashes. Updating that
registration requires the actual corresponding source files, equation-label
checks, metadata checks, and a fresh verification receipt. The 29-page manuscript
and its matching source package are registered together. The principal proof
sources are identified by the fixed mathematical commit in `paper/source.json`.

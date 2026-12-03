# Scope of the formal proofs

The library proves Gaussian-channel criteria, ultraviolet covariance and channel
bounds, and the constant-turn modulation law. The [theorem guide](Theorems.md)
links these topics to Lean declarations and the accompanying
[manuscript](../paper/manuscript.pdf).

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
The scalar reduction and the operator-channel construction supply the
corresponding matrix and operational conclusions.

## Ultraviolet limits

The ultraviolet theorem constructs the same normalized fundamental matrix and independent
BD modes for covariance convergence and fixed-environment channel periodicity.
`retained_environment_periodicity` additionally uses the entropy marginal at
each preparation scale and proves its retained-channel period-difference estimate. The constant-turn model has an inverse-square environmental increment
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

The concrete normalized model is the constant-turn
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
phase-related conclusions supplied by these interfaces.

## Constant-turn modulation

The modulation theorem constructs the physical connection data and proves the UV-then-late
ordered sech limit for every nonzero real coupling and nonnegative bare mass.
The finite-scale estimate retains every strict subgap exponent, including the
repeated-root case. Its constants and thresholds precede both independent
physical scales. The [modulation guide](Modulation.md) explains the complete
construction.

## Numerical calculations and background models

The Python calculations in [`numerics/`](../numerics) evaluate ultraviolet
channel discrimination, feature modulation over specified finite scales,
entanglement transfer, and quantum stochastic inflation benchmarks. The
[Numerical methods](Numerics.md) guide identifies their inputs, saved data,
and relation to the supplied figure artwork. The operator theorem relating
entanglement recovery to failure of CP divisibility supplies the analytic
interpretation of the finite-turn calculation. The reported crossing times and
purity trends are evaluated for the specified preparation and time interval.

The covariant completion of the background and the stochastic-inflation
Wasserstein analysis are additional mathematical parts of the manuscript. The
Lean scope described above concerns the Gaussian channels, ultraviolet limits,
feature response, and modulation estimates.

## Reproducible verification

The toolchain and dependency commits are fixed in `lean-toolchain` and
`lake-manifest.json`. Independent theorem specifications, boundary tests, and
transitive axiom inspection are described in [Verification](Verification.md).
The public guides identify manuscript results by their mathematical content.
Verification checks the Lean declarations against independent specifications
and records the fingerprint of the distributed manuscript PDF.

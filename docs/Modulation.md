# Constant-turn modulation

The formalization constructs the asymptotic feature-envelope amplitude for every
nonzero real turn coupling and finite nonnegative bare entropy mass. The
[manuscript](../paper/manuscript.pdf) presents the result and its physical regime.

$$
\lim_{\ell\to0^+}\lim_{t\to\infty}R(r,m,\ell,t)
 =\operatorname{sech}\!\left(\frac{\pi|r|}{2}\right),
\qquad r\ne0,\quad m\ge0.
$$

The notation is $m=m_{\rm bare}/H$, $\ell=x_{\rm late}$, $t=x_{\rm feat}$, and $R=2A_f$, where $A_f$ is the response-row amplitude in the manuscript. The leading ultraviolet envelope has mean $\bar f=1/2$. The result is identified by the LaTeX labels `thm:sech_modulation` and `eq:sech_law` in `paper/manuscript.tex`.

The Lean definition `relativeResponse` is the row invariant of `S(ell,t)=W(ell)W(t)⁻¹`. Final-side rotations remain in `W` when the curvature-field row is selected. Independent theorem specifications preserve the parameter domain and order of limits.

```lean
import Inflation

#check Inflation.Modulation.physical_modulation_theorem
#check Inflation.Modulation.physical_two_scale_estimate
#check Inflation.Modulation.physical_feature_bounded_strength_remainder
#check Inflation.Modulation.physical_harmonic_envelope_rate
```

## The physical construction

`normalized_physical_flow_exists` constructs a globally defined normalized fundamental matrix for the manuscript Mukhanov–Sasaki generator. Local absolute continuity and the a.e. differential equation are upgraded to pointwise differentiability on the positive half-line in `PhysicalRegularity.lean`.

The endpoint coefficient, Fourier integral, adjoint row, normalization and late functional belong to this same model. `connection_data_exists` constructs every field of `ConnectionData` from `r`, `m` and `NormalizedPhysicalFlow r m W`. The modulation theorem constructs its connection data from the model hypotheses.

| Construction | Main declaration | Module |
| --- | --- | --- |
| Physical flow | `normalized_physical_flow_exists` | `PhysicalPreparation` |
| Real odd endpoint solution | `normalizedLegendreCurve_solves` | `LegendreSolution` |
| Nonzero endpoint coefficient | `legendreEndpointCoefficient_ne_zero` | `LegendreSolution` |
| Fourier differential equation | `actual_legendre_fourier_equation` | `ActualFourierEquation` |
| Physical adjoint | `actualAdjoint_hasDerivAt` | `ActualAdjoint` |
| Physical ultraviolet Gram limits | `actualAdjoint_gram_limits` | `AdjointUVLimit` |
| Scaled late fundamental matrix | `physical_scaled_matrix_limit_exists` | `PhysicalPairing` |
| Removable adjoint limit | `scaledActualAdjoint_limit` | `ScaledAdjoint` |
| Nonzero normalization | `actualNormalization_ne_zero` | `ConnectionConstruction` |
| Complete connection construction | `connection_data_exists` | `ConnectionConstruction` |
| Ordered physical limit | `physical_modulation_theorem` | `ConnectionConstruction` |

Module paths in this table have prefix `Inflation/Modulation/` and suffix `.lean`.

## Endpoint and Fourier analysis

The endpoint coefficients are defined by their explicit recurrence and identified with a convergent hypergeometric series. Its differential equation follows from the coefficient recursion. The two endpoint branches have orders `+i r/2` and `-i r/2` and a nonzero weighted Wronskian. This gives a unique solution normalized by `h(0)=0` and `h′(0)=1`, together with reality, oddness, a nonzero endpoint coefficient, boundedness and integrability.

The finite-domain Fourier moments are actual Bochner integrals. Every fixed-order derivative is moved under the same integral using an integrable majorant. Weighted boundary values and their derivatives tend to zero at the two endpoints, which justifies the integrations by parts leading to the fourth-order Fourier equation and the physical adjoint.

The damped Gamma integral is evaluated from its integrability and differentiation properties. The one- and two-order endpoint estimates use integrable derivatives of an explicit remainder. For the physical ultraviolet calculation, the combinations `B+B″` and `B′+B‴` are assembled before taking asymptotics. Their additional endpoint zeros supply the required order. The regular-end boundary term is retained until its imaginary part vanishes.

`actualAdjoint_leading_limit` proves convergence of the difference between the constructed adjoint and its oscillating Coulomb leading row. The individual oscillatory phases remain in the formulas. The two Gram quantities have limits

$$
\|w_*(t)\|_2^2\longrightarrow8\bigl(|C_+|^2+|C_-|^2\bigr),
\qquad
\det w_*(t)\longrightarrow4\bigl(|C_+|^2-|C_-|^2\bigr).
$$

The coefficients are the manuscript Gamma expressions with the coefficient of this same normalized endpoint solution. Their norm ratio is `exp(πr/2)` for both signs of `r`. The shared mass-dependent factor cancels in the normalized row invariant.

## Normalization and late identification

Write `M=m²+r²` and let `B_n` be the real Fourier jet of order `n`. The removable normalization is

$$
N=a_*'(0)=\frac{M B_1(0)}{r^2}.
$$

The actual Fourier equation gives `(M+10) B₃(0)+(m²+6) B₁(0)=0`. Differentiability and L'Hopital's rule establish the one-sided quotients required by the rescaled adjoint. In particular,

$$
\frac{B_0(x)-xB_1(x)}{x^3}\longrightarrow-\frac{B_3(0)}3.
$$

Consequently,

$$
w_*(x)D(x)^{-1}\longrightarrow N\lambda_0,
\qquad
\lambda_0=\left(1,\frac{m^2}{3M},-\frac{3r}{M},-\frac rM\right).
$$

These are right-sided limits of functions on `x>0`. The proof evaluates the removable limits from the positive physical domain.

The physical late construction proves `D(x)W(x)→e_q L`. The conserved pairing is `K=w_*(x)W(x)=NL`. Its nonzero ultraviolet Gram limit proves `K≠0`, hence both `N≠0` and `L≠0`. Multiplication by `W(x)⁻¹` identifies the same adjoint as `w_*(x)=N L W(x)⁻¹`. These identities construct the connection data and establish the complete ordered `sech` limit.

## Every strict subgap exponent

For

$$
0<\gamma<\delta,
\qquad
\delta=\frac32-\operatorname{Re}\sqrt{\frac94-M},
$$

the shifted entropy block has

$$
\tau_\gamma=3-2\gamma>0,
\qquad d_\gamma=M-3\gamma+\gamma^2>0.
$$

`ShiftedLyapunov.lean` constructs a positive form with

$$
P=\frac{M^2+d_\gamma+(\gamma-3)^2}{2\tau_\gamma d_\gamma},\quad
Q=\frac{M\gamma-\gamma+3}{2\tau_\gamma d_\gamma},\quad
S=\frac{d_\gamma+\gamma^2+1}{2\tau_\gamma d_\gamma}.
$$

Its determinant is `((M+1)²+τγ²)/(4τγ²dγ)>0`. Along the stable dynamics, the energy derivative is `-2γ E` minus a positive square sum. Young's inequality absorbs the coupling to the exponentially small perturbation and leaves an `exp(-4s)` forcing term. The resulting energy bound has exponent `2γ`, and the vector norm bound has exponent `γ`.

The center derivative has an integrable `exp(-2s)` bound. Together these estimates prove

$$
\|\ell e_q^{\mathsf T}W(\ell)-L\|\le C\ell^\gamma.
$$

The argument covers the light-mass range and the repeated root `M=9/4` with the same strict exponent condition.

## Uniform two-scale estimate

The canonical quantitative ultraviolet construction is identified with the same normalized physical flow by the conserved symplectic pairing. Both its dressed matrix and inverse have `C/t` errors. Local Lipschitz regularity of the row invariant at nonzero `L`, including zero-amplitude rows, then gives

$$
\left|R(r,m,\ell,t)-\operatorname{sech}(\pi|r|/2)\right|
\le\frac{C_1}{t}+C_2\ell^\gamma.
$$

`physical_two_scale_estimate` quantifies the constants and positive thresholds before both scales. The conclusion holds for every `0<ell≤ell0` and every `t≥t0`. The constants may depend on the fixed model and exponent. The full quantifier order is independently checked in `Tests/ModulationTheorem.lean`.

## Feature response and harmonic envelope

The same physical flow has a quantitative BD-to-vacuum covariance bound. Applied to the exact correlated quadratic kick, it gives a positive lower bound for the normalization denominator and

$$
|\text{signal}-f(-g\sin2\vartheta+g^2\sin^2\vartheta)|
\le \frac{C(|g|+g^2)}t.
$$

On any prescribed interval `|g|≤G`, this becomes `C_G |g|/t`, including `g=0`. The proof preserves the complete correlated BD input.

`physical_harmonic_envelope_rate` also proves the error between the actual finite-preparation fraction and

$$
\frac12+\frac{\mathcal A(e_q^{\mathsf T}W(\ell))}{2}
\cos(r\log t+\psi).
$$

Its phase is fixed for each observation scale and its remainder is `C/t`. The stronger fraction estimate is uniform over all positive observation scales. These analytic statements have direct independent specifications in `Tests/FeatureRemainders.lean`. The fitted amplitudes and finite-scale parameter scans are described in the [numerical methods](Numerics.md).

## Kernel verification

The independent specification and regression modules import the public library. `Tests/ModulationTheorem.lean` directly assigns the public theorem to an independently stated complete source type. Its additional specifications check the construction of the connection data, nonzero normalization, physical Gram limits and the full two-scale bound. Boundary tests retain negative coupling, zero bare mass and all strict subgap exponents at the repeated root.

The verification script checks source identities and mathematical-interface hashes, compiles all public sources and tests, exercises mutation regressions, and performs transitive axiom inspection. The accepted foundational axioms are `Classical.choice`, `Quot.sound` and `propext`.

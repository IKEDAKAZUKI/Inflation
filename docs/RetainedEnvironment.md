# Retained BD environments

The replacement channel retains the entropy marginal of the same joint reference
state at the preparation scale. For its normalized physical fundamental matrix
$W$, define

$$
S(x,t)=W(x)W(t)^{-1},\qquad
V_E(t)=[\tfrac12 W(t)W(t)^{\mathsf T}]_{EE},\qquad
\nu_E(t)=\sqrt{\det V_E(t)}.
$$

The Lean definitions are `retainedEnvironmentCovariance`,
`retainedEnvironmentEigenvalue`, `retainedFlowNoise`, and
`retainedFlowNoiseAmplitude`. The noise is exactly
$Y_{\rm marg}(x,t)=B(x,t)V_E(t)B(x,t)^{\mathsf T}$.
`actual_retained_reference_flow_law` identifies this matrix with the
characteristic law of the actual retained-density replacement channel on every
complex trace-class input. `flowReferenceDensity` and `flowRetainedChannel` construct the reference and
replacement map for every positive-scale symplectic flow. Their finite-energy
moments, exact reference-state transport, and all-input Weyl law are proved by
`flow_reference_density_moments`, `flow_reference_density_transport`, and
`flow_retained_channel_weyl_law`. Specializing their matrix argument to the
normalized W in the rate theorems supplies the same physical channel.
`ms_retained_environment_weyl_law` also specializes the identity to the existing
canonical Mukhanov–Sasaki channel.

## The period difference

Set $s=t\exp(2\pi/|r_\infty|)$ and
$\epsilon_E(t)=|\nu_E(s)-\nu_E(t)|$. The one-environment symplectic identity gives

$$
y_{\rm marg}(x,t)=\nu_E(t)|1-\tau(x,t)|.
$$

At the two preparation scales,

$$
|y_{\rm marg}(x,s)-y_{\rm marg}(x,t)|
\le \nu_E(s)|\tau(x,s)-\tau(x,t)|
 + |1-\tau(x,t)|\,|\nu_E(s)-\nu_E(t)|.
$$

`varying_environment_noise_difference` proves this inequality. Symplecticity,
the normalized UV limit, and the fixed-environment response estimate supply
common eventual bounds. `Cosmology.retained_environment_periodicity` constructs
one $W$ and one independently characterized BD mode family for which

$$
|\tau(x,s)-\tau(x,t)|+|y_{\rm marg}(x,s)-y_{\rm marg}(x,t)|
\le C\,[\epsilon_{\rm UV}(t)+\epsilon_E(t)].
$$

For each positive fixed $x$, the constant and positive threshold precede the
universal preparation-scale quantifier. The UV error is the exact sum of the oscillatory, integrable-remainder,
and coupling-drift tails. The same construction proves
$\nu_E(t)\to1/2$, $\epsilon_E(t)\to0$, and vanishing of both invariant increments.
The estimate covers all response ranks and the zero-noise boundary.

## Quadratic environmental error

The joint reference covariance is pure because $W$ is symplectic. Writing its
blocks as $V_S,C_{SE},V_E$, purity gives

$$
\det V_E+\det C_{SE}=\frac14.
$$

The entropy principal block satisfies the quantum uncertainty relation.
Consequently,

$$
0\le\nu_E-\frac12
\le |\det C_{SE}|
\le\|C_{SE}\|_2^2
\le\left\|\sigma_{\rm BD}-\frac{I_4}{2}\right\|_2^2.
$$

The proof obtains both purity and marginal uncertainty from the same
constructed symplectic covariance. It therefore applies directly to the
physical BD trajectory.

For the constant-turn Mukhanov–Sasaki family, the established covariance
estimate supplies $K\ge0$ and $b>0$ such that its joint vacuum error is at most $K/t$.
`Cosmology.retained_environment_inverse_square` proves on a common tail

$$
0\le\nu_E(t)-\frac12\le\frac{K^2}{t^2},\qquad
\epsilon_E(t)\le\frac{K^2}{t^2}.
$$

Both eigenvalues lie between $1/2$ and $1/2+K^2/t^2$, since $s\ge t$. This gives
the stated coefficient for the environmental increment. The response-period
error has inverse-linear decay. Combining the two estimates yields

$$
|\tau(x,s)-\tau(x,t)|+|y_{\rm marg}(x,s)-y_{\rm marg}(x,t)|\le\frac{C}{t}.
$$

The public entry is `Cosmology.retained_environment_period_rate`.
`physical_retained_environment_rates` constructs the normalized flow from the
original model parameters and exports both rates. The hypotheses retain all
nonzero real turn couplings, including negative coupling and zero bare mass.

## Uniform parameter families

`UniformUVHypotheses` records an explicit family of kernel data, normalized
matrices, and fixed environment covariances over parameter and observation
sets. Its common analytic controls are an integrable multiplier majorant,
a vanishing scalar tail majorant, a normalized inverse-tail estimate, a bound
on finite-scale propagation, and an environmental determinant bound. Each
parameter carries the original UV hypotheses and the original raw dynamics.

`Cosmology.uniform_environment_periodicity` proves

$$
\exists C\ge0,\ b>0\quad\forall p\in K\quad\forall x\in I\quad\forall t\ge b,
\qquad |\Delta_T\tau_p(x,t)|+|\Delta_T\det Y_p(x,t)|
\le C\epsilon_{{\rm UV},p}(t).
$$

The common normalized inverse estimate is an explicit input at the Volterra
estimate level. The theorem derives the shared threshold and channel-invariant
constants from these controls. It applies to arbitrary indexing sets, including
compact parameter sets and compact positive observation intervals satisfying
the stated common controls. Each background has its own preparation period.

## Proof interfaces

```lean
import Inflation

#check Inflation.Cosmology.retained_environment_periodicity
#check Inflation.Cosmology.retained_environment_inverse_square
#check Inflation.Cosmology.retained_environment_period_rate
#check Inflation.Cosmology.uniform_environment_periodicity
```

`Tests/RetainedEnvironment.lean` states complete independent specifications and
checks the varying-environment term, the exact retained block, the zero-noise
rank boundary, and negative coupling with zero mass. The verification script
includes these declarations in its transitive axiom audit.

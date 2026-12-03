# Localized curvature features

This guide describes the correlated feature response in the accompanying
manuscript. The paper, its source files, and their checksums are identified in
`paper/source.json`.

## Exact kick and covariance

For the curvature field $q$ and its conjugate momentum $p$, the kick with
real strength $g$ is defined by `Inflation.Features.kick` as

$$
K(g)=I-g e_p e_q^{\mathsf T}.
$$

The generator is nilpotent, and its inverse and symplecticity are proved for
every real $g$. The full $4\times4$ covariance $V$ retains all
curvature–entropy cross correlations.
For any subsequent real propagator $S$, the covariance change is

$$
(SK)V(SK)^{\mathsf T}-SVS^{\mathsf T}
 =S(KVK^{\mathsf T}-V)S^{\mathsf T}.
$$

For symmetric $V$, the curvature variance changes by

$$
\delta V_\zeta=-2g a b+g^2 a^2 V_{\mathrm{feat}},\qquad
 a=S_{q p},\quad b=(SV)_{q q},\quad V_{\mathrm{feat}}=V_{q q}.
$$

The entry $b$ contains the complete covariance, including its off-diagonal
system–environment block. `bd_covariance_change` and `bd_variance_change` apply
these identities to the exact BD trajectory of the same normalized fundamental
matrix. The decomposition about the isotropic vacuum is also exact.

The declarations `kick_symplectic`, `bd_covariance_change`, and
`bd_variance_change` are in the `Inflation.Features` namespace. The
[correlated-state module](../Inflation/Features/CorrelatedState.lean) connects
the kick identities to the physical BD covariance.

## Exact harmonic envelope

For two real rows $u,v\in\mathbb R^2$, define
$D=\|u\|^2+\|v\|^2>0$. The leading response is the rotation family

$$
\alpha=u\cos\Theta+v\sin\Theta,\qquad
\beta=-u\sin\Theta+v\cos\Theta.
$$

`rowSq` is the Euclidean sum of squares. `rowSq_euclidean` identifies it with
the Euclidean-space norm squared. Expanding the first row norm and using denominator conservation gives

$$
f_\infty(\Theta)=\frac12+
 \frac{\|u\|^2-\|v\|^2}{2D}\cos(2\Theta)
 +\frac{u\cdot v}{D}\sin(2\Theta).
$$

Its exact period mean is one half. The amplitude

$$
A_f=\frac{\sqrt{(\|u\|^2-\|v\|^2)^2/4+(u\cdot v)^2}}{D}
$$

obeys $0\le A_f\le1/2$. The extrema $1/2+A_f$ and $1/2-A_f$ are attained, and every
phase lies between them. This identifies the formula as the actual amplitude
of the harmonic orbit, including the zero-amplitude case.

Evaluating the amplitude from $\alpha$ and $\beta$ at any
one exact mixing phase gives the same value. The same common free rotation of
both rows preserves this value. The Gram identity gives

$$
(2A_f)^2=1-\frac{4}{D^2}\left[\det\begin{pmatrix}u\\v\end{pmatrix}\right]^2.
$$

The physical rows are selected from $e_q^{\mathsf T}W(x_{\rm late})$.
The fixed final-side rotations in $W$ are included before selecting the observed
curvature quadrature. `physical_row_total_pos` derives $D>0$ from symplecticity.
`physical_row_mixing` connects these rows to the passive mixing matrix in the
chosen quadrature order.

| Harmonic property | Lean declaration in `Inflation.Features` |
| --- | --- |
| Conserved normalization | `mixed_total` |
| Exact harmonic form | `logarithmic_harmonic_form` |
| Period mean $1/2$ | `envelope_period_mean` |
| Period $2\pi/\lvert r\rvert$ in log scale | `logarithmic_periodicity` |
| Exact extrema | `envelope_extrema` |
| Amplitude range | `amplitude_bounds` |
| Relative-amplitude Gram identity | `relative_amplitude_gram` |
| Physical observation row | `physical_final_frame` |

## Analytic identities and numerical calibration

The exact rotation family describes the leading ultraviolet response. The
finite feature-scale propagator retains the remainder from the ultraviolet
construction. The amplitude formula is proved exactly for the rotation family,
while its substitution into finite-scale numerical data is an estimator with
that remainder.

The harmonic representation and period mean are proved for
arbitrary nonzero rows. `physical_harmonic_envelope_rate` connects them to the
actual finite-preparation physical response with an error bounded by $C/t$.
The phase is fixed at each observation scale, and the relative amplitude is the
same physical row invariant used in the modulation theorem.

`physical_feature_polynomial_remainder` bounds the exact normalized kick error
by $C(|g|+g^2)/t$. Its denominator is bounded below by one quarter of the physical
row norm squared. `physical_feature_bounded_strength_remainder` gives
$C_G|g|/t$ uniformly for $|g|\le G$. Both statements use the correlated BD
covariance of $W$ and include $g=0$. These complete specifications are checked independently in
`Tests/FeatureRemainders.lean`.

The [numerical methods](Numerics.md) describe the fitted harmonic amplitude
and its finite-scale comparison. The analytic ordered-limit sech law and its
uniform two-scale bound are proved in the [modulation construction](Modulation.md).

## Independent checks

`Tests/FeatureResponse.lean` writes out the covariance, exact variance, harmonic
row, denominator, amplitude, mean, period, and correlated-BD statements independently.
It compares the exported declarations with complete mathematical specifications.
Boundary regressions include zero kick, zero amplitude, maximal amplitude,
and an explicit cross-covariance contribution.

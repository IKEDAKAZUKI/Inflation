# Localized curvature features

This extension follows the feature identities retained in the current **28-page manuscript**, dated October 10,
2026. The authoritative PDF is `paper/manuscript.pdf`, registered by
its SHA-256 in `paper/source.json`.

## Exact kick and covariance

`Inflation.Features.kick` is the manuscript's matrix

\[
K(g)=I-g e_p e_q^{\mathsf T}.
\]

Its nilpotent generator, inverse and symplecticity are proved for every real g.
The full 4 by 4 covariance retains all curvature–entropy cross correlations.
For any subsequent real propagator S, equation (61) is

\[
(SK)V(SK)^{\mathsf T}-SVS^{\mathsf T}
 =S(KVK^{\mathsf T}-V)S^{\mathsf T}.
\]

For symmetric V, the same expression gives the exact equation (62)

\[
\delta V_\zeta=-2g a b+g^2 a^2 V_{\mathrm{feat}},\qquad
 a=S_{q p},\quad b=(SV)_{q q},\quad V_{\mathrm{feat}}=V_{q q}.
\]

The entry b contains the complete original covariance, including its off-diagonal
system–environment block. `bd_covariance_change` and `bd_variance_change` apply
these identities to the exact BD trajectory of the same normalized fundamental
matrix. Equation (65)'s decomposition about the isotropic vacuum is also exact.

| Manuscript | Public declaration |
| :--- | :--- |
| (60), symplectic kick | `Inflation.Features.kick_symplectic` |
| (61), covariance change | `Inflation.Features.equation61` |
| (62), all-g variance response | `Inflation.Features.equation62` |
| (63), response coefficients | `Inflation.Features.equation63` |
| (65), vacuum-plus-perturbation coefficients | `Inflation.Features.equation65` |
| Same correlated BD input | `Inflation.Features.bd_variance_change` |

## Exact harmonic envelope

For two real rows u and v, define D=||u||²+||v||² and assume D>0. The exact
leading rotation family is

\[
\alpha=u\cos\Theta+v\sin\Theta,\qquad
\beta=-u\sin\Theta+v\cos\Theta.
\]

`rowSq` is the Euclidean sum of squares. `rowSq_euclidean` identifies it with
the Euclidean-space norm squared. Equation (68) and denominator conservation give

\[
f_\infty(\Theta)=\frac12+
 \frac{\|u\|^2-\|v\|^2}{2D}\cos(2\Theta)
 +\frac{u\cdot v}{D}\sin(2\Theta).
\]

Its exact period mean is one half. The amplitude

\[
A_f=\frac{\sqrt{(\|u\|^2-\|v\|^2)^2/4+(u\cdot v)^2}}{D}
\]

obeys 0<=A_f<=1/2. The extrema 1/2+A_f and 1/2-A_f are attained, and every
phase lies between them. This identifies the formula as the actual amplitude
of the harmonic orbit, including the zero-amplitude case.

`equation70` proves that evaluating the amplitude from alpha and beta at any
one exact mixing phase gives the same value. The same common free rotation of
both rows preserves this value. The Gram identity gives

\[
(2A_f)^2=1-\frac{4\det[u;v]^2}{D^2}.
\]

The physical rows are selected from **e_q^T W(x_late)**. In particular, the fixed
final-side rotations in W=U0 UBS F are included before the observed curvature
quadrature is selected. `physical_row_total_pos` derives D>0 from symplecticity
of this original response. `physical_row_mixing` connects the row formulas to
the original paper-order beam-splitter matrix.

| Manuscript | Public declaration |
| :--- | :--- |
| (68), harmonic row norm | `Inflation.Features.equation68` |
| Conserved normalization | `Inflation.Features.mixed_total` |
| (69), general exact harmonic form | `Inflation.Features.logarithmic_harmonic_form` |
| Period mean 1/2 | `Inflation.Features.envelope_period_mean` |
| Period 2*pi/|r| in log scale | `Inflation.Features.logarithmic_periodicity` |
| (70), phase-invariant amplitude | `Inflation.Features.equation70` |
| Exact extrema | `Inflation.Features.envelope_extrema` |
| Amplitude range | `Inflation.Features.amplitude_bounds` |
| Relative-amplitude Gram identity | `Inflation.Features.relative_amplitude_gram` |
| Same physical observation row | `Inflation.Features.physical_final_frame` |

## Analytic identities and numerical calibration

The exact rotation family describes the leading ultraviolet response. The
finite feature-scale propagator retains the remainder from the ultraviolet
construction. The amplitude formula is proved exactly for the rotation family,
while its substitution into finite-scale numerical data is an estimator with
that remainder.

The harmonic representation and mean used in equation (69) are proved for
arbitrary nonzero rows. `physical_harmonic_envelope_rate` connects them to the
actual finite-preparation physical response with an error bounded by C/t.
The phase is fixed at each observation scale, and the relative amplitude is the
same physical row invariant used in Theorem 2.

`physical_feature_polynomial_remainder` bounds the exact normalized kick error
by C(|g|+g²)/t. Its denominator is bounded below by one quarter of the physical
row mass. `Inflation.Cosmology.equation66_error` gives C_G|g|/t uniformly for
|g|≤G. Both statements use the same correlated BD covariance of W and preserve
g=0. These complete specifications are checked independently in
`Tests/FeatureRemainders.lean`.

The benchmark coefficient 0.043 and the reported numerical fit residual retain
their numerical status. The analytic ordered-limit sech law and its uniform
two-scale bound are proved in the [Appendix E construction](AppendixE.md).

The uploaded manuscript is preserved byte for byte. The review also distinguishes
the input error measured from I/2 from the BD-to-vacuum distance, and the finite-turn
channel-output purity from the uninterrupted reference purity. Those additional
manuscript interpretations do not enter as assumptions of the feature identities.

## Independent checks

`Tests/FeatureResponse.lean` writes out the covariance, exact variance, harmonic
row, denominator, amplitude, mean, period and same-BD propositions independently.
It also checks the latest proposition/theorem numbering against the original full
types. Boundary regressions include zero kick, zero amplitude, maximal amplitude,
and an explicit cross-covariance contribution.

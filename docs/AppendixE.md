# Theorem 2 and the Appendix E proof

## Authoritative manuscript and change from the preceding version

The current source is the supplied 28-page manuscript, accompanied by its matching TeX, bibliography, figures, and build script. Its cover date remains October 10, 2026. `paper/source.json` records the exact archive and PDF identities. All supplied manuscript files are preserved byte for byte.

The preceding 26-page collaborator version treated equation (71) as a numerical observation in a finite constant-turn parameter scan. It proved the kick identities and the harmonic envelope algebra, while the value of the normalized late modulation was a fitted relation. The new version states **Theorem 2, Asymptotic modulation law**, and supplies Appendix E as its analytic proof.

| Item | Preceding 26-page source | Current 28-page source |
| :--- | :--- | :--- |
| Equation (71) | Empirical `sech` relation | Ordered double-limit theorem |
| Parameters | Reported finite numerical scan | Every real r different from zero and finite m at least zero |
| Observation and preparation | Large finite feature scale and small finite observation scale | Preparation tends to infinity first, followed by observation tending to zero from above |
| Mass dependence | Numerically absent in the frozen regime | Common connection factor cancels analytically |
| Error description | Finite-scale fit and truncation tests | Separate inverse-preparation and late-power estimates |
| Mathematical source | PDF | Exact matching PDF and TeX bundle |

The new statement is

\[
\lim_{\ell\to0^+}\lim_{t\to\infty}R(r,m,\ell,t)
 =\operatorname{sech}\!\left(\frac{\pi|r|}{2}\right),
\qquad r\ne0,\quad m\ge0.
\]

Here `R` is twice the feature-envelope amplitude computed from the original curvature-field row of `S(ell,t)`. The final-side rotations are retained before selecting that row. The coefficient 0.043 in equation (69) remains a finite-scale numerical fit. The new limiting theorem and the numerical calibration have distinct roles.

## Current formalization result

The **preparation-limit assertion is proved from the actual constant-turn Mukhanov–Sasaki model**. The constructed normalized physical flow exists on the entire positive half-line, and for every fixed `ell > 0` its actual response has an ultraviolet amplitude limit. No Legendre connection or late-projection premise is required for this result.

Appendix E's invariant identities, adjoint differential reduction, residue polynomial, stable-root positivity, exact Gamma-factor cancellation, Fourier differentiation, and ordered-limit reduction have kernel-checked proofs. The complete physical `sech` conclusion awaits construction of the remaining Legendre/Fourier connection and late-projection evidence. This distinction is recorded in `ModulationStatus.json` and enforced by the independent specifications.

Public entries are available after `import Inflation`.

```lean
#check Inflation.Cosmology.theorem2_preparation_limit
#check Inflation.Modulation.connection_ratio
#check Inflation.Modulation.normalized_connection_row_invariant
#check Inflation.Modulation.theorem2_from_analytic_connection
#check Inflation.Cosmology.theorem2Statement
```

`theorem2Statement` is the full source proposition, whose proof remains to be supplied. The conditional theorem takes `AnalyticConnectionEvidence` explicitly. That evidence has no axiom declaration and is not constructed by a placeholder proof.

## E1-E2. The same row invariant

For `w=(a,b,c,d)`, the implementation uses

\[
D=a^2+b^2+c^2+d^2,\qquad
\mathcal A(w)=\frac{\sqrt{(a^2+b^2-c^2-d^2)^2+4(ac+bd)^2}}{D}.
\]

`rowInvariant_formula` identifies this expression with twice the earlier `envelopeAmplitude`. For every nonzero row, `rowInvariant_gram` proves

\[
\mathcal A(w)^2=1-\frac{4(ad-bc)^2}{D^2}.
\]

The invariant lies in `[0,1]`, is invariant under a nonzero real rescaling, and is unchanged by the original common free rotation and beam-splitter preparation rotation. A physical symplectic response gives a nonzero observation row.

`rowInvariant_locally_lipschitz` proves local Lipschitz regularity at every nonzero row, including points where the modulation amplitude is zero. The proof expresses the invariant as the norm of a smooth complex quadratic quotient. It therefore controls the zero-amplitude boundary directly.

## E3-E6. Original adjoint equation and odd coefficient recurrence

The original generator is used with the physical mass `M²=m²+r²`. Its adjoint coordinates are

\[
a'=a/x-b,\quad b'=a-b/x+rd/x,
\quad c'=-ra/x+c/x-(1+M^2/x^2)d,\quad d'=c-d/x.
\]

`original_adjoint_coordinates` verifies these signs in the manuscript phase ordering. `reconstructed_adjoint_hasDerivAt` transports actual derivative hypotheses through

\[
b=a/x-a',\qquad c=d'+d/x
\]

and the two second-order equations in E3. The conserved scalar pairing with the original forward equation is proved by `adjoint_pairing_constant` on the positive half-line.

Eliminating `d` gives exactly

\[
x^2a^{(4)}+2xa^{(3)}+(2x^2+M^2-2)a''+2xa'+(x^2+m^2-2)a=0.
\]

The indicial factor is `n(n-1)[n(n-3)+M²]`. It is strictly positive for real `n>=3` when `r!=0`. The odd coefficient recurrence is unique once its linear coefficient is fixed. A nonzero coefficient sequence has a nonzero linear coefficient, and the normalized cubic coefficient is `-m²/(6M²)`. These coefficient identities are proved. Convergence of the actual analytic branch is part of the remaining source construction.

## E7-E11 and E16-E18. Legendre and Fourier steps

The associated-Legendre order `i r` produces the source term `+r²/(1-xi²)`. The endpoint indicial polynomial is `4 alpha²+r²`, with roots `+i r/2` and `-i r/2`. Their difference is nonintegral for every real nonzero r.

`fourier_kernel_polynomial` verifies the polynomial obtained by two integrations by parts in the weighted Legendre equation. `fourier_moment_polynomial` identifies the resulting fourth-order Fourier operator. `transformed_operator_identity` and `fourier_adjoint_reconstruction` recover the original adjoint equations from that operator.

`FourierDifferentiation.lean` defines the actual complex Fourier integral on `[-1,1]`. For every integrable endpoint function, each fixed derivative moment is integrable and differentiable under the integral sign. Its derivative is the next Fourier moment. The bound is the L1 norm of the same endpoint function. The real sine transform is the corresponding odd-imaginary specialization.

The endpoint indices and differentiated integral operations are proved independently of the yet-to-be-constructed normalized Legendre solution. The source's Frobenius series, endpoint boundary estimates, nonzero connection coefficient, sine-transform identification, and Watson expansion with the required differentiated remainder are remaining analytic obligations.

For external comparison, the source endpoint indices agree with NIST DLMF §14.2, and the Fourier endpoint method follows the framework of DLMF §2.3(iv). These references support the mathematical review and are not imported Lean axioms. The complex endpoint powers and derivative remainders in this manuscript require their own checked specialization.

## E12-E15 and E28. Physical late-time residue

`original_late_rescaling` proves the exact transformation of the physical generator under

\[
z=(xq_\zeta,x^2p_\zeta,xq_s,x^2p_s),\qquad xz'=(K_0+x^2K_2)z.
\]

`residue_characteristic` computes the actual matrix determinant as

\[
\det(\lambda I-K_0)=\lambda(\lambda-3)(\lambda^2-3\lambda+M^2).
\]

The derivative at zero is `-3 M²`. The nonzero r hypothesis gives `M²>0`, so the zero characteristic root is simple. Every entropy quadratic root has positive real part. The repeated root at `M²=9/4` is included explicitly.

The gap

\[
\delta=\frac32-\operatorname{Re}\sqrt{\frac94-M^2}
\]

is identified with `decayGap`, and `0<delta<=3/2` is proved. These algebraic spectral facts are the inputs to the source's late projection argument. Construction of its stable-semigroup estimate, variation-of-constants bound, nonzero late functional, and physical scaled-row limit remains separate work.

## E20-E24. Exact connection-factor cancellation

The implementation retains the manuscript's Gamma-valued expressions

\[
C_-=-\frac{c\,\Gamma(1+ir/2)}{r}e^{\pi r/4},\qquad
C_+=\frac{\overline c\,\Gamma(1-ir/2)}{r}e^{-\pi r/4}.
\]

For `c!=0` and `r!=0`, Gamma conjugation and its nonvanishing in the positive real half-plane prove

\[
\frac{|C_-|}{|C_+|}=e^{\pi r/2}.
\]

This holds for either sign of r. The exact leading Coulomb row has

\[
D=8(P^2+Q^2),\qquad ad-bc=4(P^2-Q^2),
\quad P=|C_+|,\ Q=|C_-|.
\]

Its invariant is therefore

\[
\frac{2PQ}{P^2+Q^2}
=\operatorname{sech}(\pi|r|/2).
\]

Both phases, the nonzero common endpoint factor c, and the nonzero real normalization cancel. `normalized_connection_row_invariant` proves this identity. The remaining identification is that these coefficients and remainder estimates belong to the actual normalized physical adjoint solution.

## E25-E29. Same physical flow and order of limits

`normalized_physical_flow_exists` discharges the UV hypotheses from the concrete r,m coefficients and constructs W globally on `x>0`. The raw initial-value problem independently determines `S(x,t)=W(x)W(t)^(-1)`.

The normalized preparation factor tends to the identity. Both right preparation rotations cancel from the invariant, giving the completed inner limit

\[
\lim_{t\to\infty}R(r,m,\ell,t)=\mathcal A(e_q^T W(\ell)),\qquad\ell>0.
\]

`AnalyticConnectionEvidence` explicitly names the remaining ingredients: a nonzero physical late row L, its scaled-row limit, a nonzero endpoint coefficient, a nonzero normalization, and the two E23 Gram limits of the same adjoint row `L W(t)^(-1)`. Given that evidence, `theorem2_from_analytic_connection` proves the entire ordered `sech` limit by uniqueness of the UV limit and continuity at L.

`two_scale_error_transfer` proves the Lipschitz transfer of a physical row error into the invariant error, retaining separate UV and late contributions. The model-specific inverse-preparation rate, late-row rate, and uniform two-scale assembly in E29 remain to be connected. The completed target does not identify the limits in the reverse order or take them simultaneously.

## Proof status and next construction units

The current result completes the first assertion of Theorem 2 and verifies its algebraic, spectral, Gamma, Fourier-differentiation, and ordered-limit reduction components. Full physical equation (71) and the model-specific bound (E29) remain open verification units in this repository.

The next units are a convergent odd Legendre solution and its endpoint expansions, the rigorously differentiated Fourier/Watson connection coefficients, and the actual late projection with its quantitative rate. Completing these units supplies `AnalyticConnectionEvidence` from r,m and discharges `AsymptoticModulationTheorem2` without an additional connection-data hypothesis.

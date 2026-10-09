# Proof blueprint for Theorems 1 and 2 of the latest PDF

## Source and verification boundary

The authoritative source is the user-uploaded `main (3).pdf`, 21 pages, SHA-256
`9a1dd2d94e8b6fdf31a9c1073a3e967e9fed25a81308749589e4af66bea011ef`.
Its title is *No Unique Quantum-to-Classical Transition: Inflationary Perturbations as Quantum Channels*.
Theorem 1 is on page 6. Theorem 2 is on page 8 and contains Eqs. (45)–(47), including identification with the unique coupled Bunch–Davies covariance. Appendix A, pages 14–15, supplies the Gaussian criteria. Appendix B, pages 15–17, supplies the UV proof.

Repository source inspected at `IKEDAKAZUKI/Inflation`, branch `formalize/unified-manuscript`, commit `216f75e5451e9dc735e04358d14f23c464180568`.
This document develops an analytic proof and a formalization plan. It is not a new Lean verification receipt. Lean and lake were not available in the review container. No new Lean proof was compiled, no CI was started, and neither the repository nor the manuscript was edited.

The previous numerical-certification targets are outside this task. Existing numerical proofs should remain intact.

## 1. The exact acceptance target

Preserve the actual all-input, all-reference meaning of entanglement breaking in Theorem 1. Preserve the general profile `r(x) → r∞ ≠ 0` in Theorem 2. The exact tails in Eq. (B5), the multiplier condition in Eq. (B14), the same raw generator and the same subsystem split must remain visible.

Theorem 2 requires, for every fixed positive final scale x and fixed physical one-mode Gaussian environment covariance E, constants independent of the preparation scale t such that, eventually as t tends to infinity,

\[
|\tau(x,t e^T)-\tau(x,t)|+|\det Y(x,t e^T)-\det Y(x,t)|
\le C\epsilon_{\rm UV}(t),\qquad T=2\pi/|r_\infty|.
\]

For preparation covariances with

\[
\|\Sigma(t)-I_4/2\|_2\le\epsilon_{\rm in}(t)\to0,
\]

it also requires

\[
\|S(x,t)\Sigma(t)S(x,t)^T-\sigma_{\rm BD}(x)\|_2
\le C_\sigma[\epsilon_{\rm UV}(t)+\epsilon_{\rm in}(t)].
\]

The regular-stratum assertion for the invariant y must be included. The same W and the same S must underlie all these conclusions.

The joint preparation family Σ(t) and the fixed channel environment E are independent data in this comparison. They share the propagator. Do not require `block22(Σ(t))=E` or product preparation for every joint covariance. A fixed non-vacuum E with that extra constraint would obstruct Σ(t)→I₄/2 and could make the intended comparison empty.

The assumptions implicit in “symplectic dynamics” need a stated mathematical interpretation. A suitable implementation is a locally integrable raw real Hamiltonian generator on `(0,∞)`, locally absolutely continuous fundamental solutions, and the differential equation almost everywhere. On a smooth background this agrees with the pointwise classical equation. This is an explicit regularity interpretation of the source, not a claim that all this terminology appears in the PDF.

## 2. Theorem 1

In the source convention, physicality includes `Y ≥ 0` and

\[
y=\sqrt{\det Y}\ge |1-\tau|/2.
\]

For `τ ≤ 0`, elementary algebra gives

\[
|1-\tau|=1+|\tau|.
\]

The established Gaussian EB sufficiency theorem therefore applies to the same actual channel. In Lean, use `actual_phase_conjugating_eb` and the all-reference form `original_nonpositive_response_all_reference_separable` from `Mukanov/Bosonic/ActualPhaseConjugatingEB.lean`.

The conclusion must quantify over arbitrary reference systems and arbitrary density inputs. It must retain `τ=0`, including both zero response and nonzero rank-one response. A scalar definition of EB by the threshold would only certify the algebraic layer and would not by itself certify the source's operational meaning.

The finite-positive-energy equivalence in Eq. (36) is a separate analytic supporting result before Theorem 2. It should be exported from the existing all-rank source-output results. No specific numerical energy or nonzero uniform detection margin is required.

## 3. Exact tail interface

Write `K_o=K_osc^rot` and `K_r=K_rem^rot`. On an ultraviolet half-line define

\[
P(z)=\lim_{R\to\infty}\int_z^R K_o(u)\,du,
\]

\[
\epsilon_o(t)=\sup_{z\ge t}\|P(z)\|_2,
\qquad
\epsilon_r(t)=\int_t^\infty\|K_{\rm rem}(u)\|_2\,du,
\]

\[
\epsilon_t(t)=\int_t^\infty\frac{|r(u)-r_\infty|}{u}\,du,
\qquad e(t)=\epsilon_o(t)+\epsilon_r(t),
\qquad\epsilon_{\rm UV}(t)=e(t)+\epsilon_t(t).
\]

These are the literal source definitions in Eq. (B5). The oscillatory integral is a conditional improper integral, implemented as a limit of finite interval integrals. Do not replace it by an unrestricted Bochner integral over a half-line unless absolute integrability has actually been proved. Mathlib's Bochner integral is totalized to zero outside its integrable domain.

The exact-tail adapter should prove nonnegativity, antitonicity and finiteness on the eventual domain. A supremum over `z ≥ t` has a nonempty indexing set. Its boundedness must be supplied before using real `sSup` lemmas. Local absolute continuity of P follows from local integrability of K_o and existence of its improper integral. Thus P is bounded on finite compact intervals. A vanishing tail supplies boundedness on the remaining half-line.

In the inspected source, `UVKernelData` takes the three epsilons as fields, and `UVHypotheses` gives upper-envelope conditions. This is a useful reusable theorem. To recover the PDF bound, instantiate those fields with the exact tails above, or prove an upper comparison of the library envelope by a constant times the PDF tail. The reverse comparison alone is insufficient.

The PDF assumes only `ε_UV → 0`. Since the three exact summands are nonnegative, their separate convergence to zero is derived by squeezing. Do not add it as a genuinely stronger source assumption.

## 4. Normalize at infinity through an integrable equation

Set

\[
\Theta(x)=\frac12\int_{x_*}^{x}\frac{r(u)}u\,du,
\qquad B(x)=\exp(\Theta(x)K_{\rm BS}),
\qquad Q(x)=U_0(x)B(x).
\]

Use B for the dressing only in this blueprint. In the manuscript the environment-response block of S is also called B, so a Lean implementation should use distinct names.

The exact factor order is Q=U_0 B. Orthogonality and symplecticity of U_0 and B hold in the source's spectral norm. Differentiation on the UV domain gives the dressed generator K_o+K_r and cancels the resonant term with the sign in Eq. (B9).

Because `ε_o(t) → 0`, choose a tail cutoff a such that `‖P(t)‖ ≤ 1/2` for t≥a. Then I−P(t) is invertible and its inverse norm is at most 2. Define

\[
L=(I-P)^{-1}\bigl[-K_oP+K_r(I-P)\bigr].
\]

Keep this multiplication order. Matrices K_o and P need not commute. Eq. (B14) and the source estimate (B17) yield

\[
\|L(u)\|_2\le2g_K(u)+3\|K_r(u)\|_2,
\]

\[
\eta(t):=\int_t^\infty\|L(u)\|_2\,du
\le(2c_K+3)e(t).
\]

Thus L is genuinely integrable on the UV half-line. The normalized Volterra equation

\[
Z_\infty(x)=I-\int_x^\infty L(u)Z_\infty(u)\,du
\]

has the existing constructed solution. Its Volterra-series bounds give

\[
\|Z_\infty(x)-I\|_2\le e^{\eta(x)}-1,
\qquad \|Z_\infty(x)\|_2\le e^{\eta(x)}.
\]

Define F=(I−P)Z∞. Since P′=−K_o almost everywhere,

\[
\begin{aligned}
F'&=K_o Z_\infty+(I-P)L Z_\infty\\
&=K_o Z_\infty-K_oPZ_\infty+K_r(I-P)Z_\infty\\
&=(K_o+K_r)F.
\end{aligned}
\]

For sufficiently large t, `η(t) ≤ 1`, so

\[
\|F(t)-I\|_2
\le e\,\epsilon_o(t)+e\eta(t)
\le e(2c_K+4)e(t).
\]

After increasing the cutoff, a Neumann inverse bound gives

\[
\|F(t)^{-1}-I\|_2\le D e(t)
\]

for one constant D≥1 independent of t. Universal constants such as 1/2 in these estimates are analytic constants, not benchmark-dependent numerical certificates.

Since the dressed generator is Hamiltonian, F^TΩ_4F is constant almost everywhere and hence constant on finite intervals. Its limit at infinity is Ω_4. Therefore F is symplectic. Restore W=QF on the tail and extend W by the original raw ODE to the positive physical domain. This extension uses local raw-coefficient integrability and exact IVP uniqueness, with no condition at x=0.

Define

\[
S(x,t)=W(x)W(t)^{-1}.
\]

Prove its raw ODE, S(t,t)=I, and its composition law. If the manuscript propagator is represented independently, use IVP uniqueness to identify it with this S. The existing general construction `uv_L1_global_state_channel` provides much of this chain.

The improper equation (B23) can be obtained from finite-interval integration of F′=(K_o+K_r)F, followed by F(R)→I. There is no need to impose absolute integrability of `(K_o+K_r)F` merely to state that equation.

## 5. Independent BD boundary problem

Theorem 2 on page 8 contains the BD identification as part of its conclusion. In Appendix B, the discussion leading to Eqs. (B32)–(B38) starts with modes of the explicit MS generator (38). For the general r(x) theorem, export the same normalized boundary construction at general UV regularity.

Define an independent predicate on a complex 4×2 matrix-valued function M. It should state local absolute continuity, the original raw mode equation

\[
M'(x)=G_{\rm raw}(x)M(x)\quad\text{a.e.},
\]

and the dressed positive-frequency boundary condition

\[
Q(x)^{-1}M(x)\longrightarrow F_+,
\qquad
F_+=\frac1{\sqrt2}
\begin{pmatrix}1&0\\-i&0\\0&1\\0&-i\end{pmatrix}.
\]

The predicate must not assume `M=WF_+`, `Re(MM†)=WW^T/2`, or covariance convergence. Those are conclusions.

### Existence

Take M=WF_+. Its ODE and boundary condition follow from those of W. Also,

\[
M^\dagger\Omega_4M=-iI_2,
\qquad M^T\Omega_4M=0
\]

follow from W's symplecticity and the fixed F_+ algebra. This supplies the source normalization (B32).

### Uniqueness

For an arbitrary independent candidate M, use the existing real-linear realification map. In `(q_S,p_S,q_E,p_E)` order it places the scaled real columns and the negative scaled imaginary columns in the corresponding mode-first order. The existing identities are

\[
\mathcal R(AM)=A\mathcal R(M),
\qquad\mathcal R(F_+)=I_4,
\qquad\mathcal R(M)F_+=M
\]

for real A, with the appropriate complexification in Lean. The last identity is `modes_reconstruct`.

The realification R=R(M) satisfies the same raw a.e. ODE as W and the same dressed normalization. Apply `uv_L1_normalized_global_unique` to obtain R=W on the positive domain. Hence M=WF_+.

An equivalent explanation is that `W^T Ω_4 R` is constant, and its limit in the dressed frame is Ω_4. Comparing it to `W^T Ω_4 W=Ω_4` gives R=W. This avoids a new differentiation theorem for an unbounded Hilbert-space generator.

The inspected `PositiveFrequencyBoundary` uses pointwise derivatives. Provide an AC/a.e. version for the general theorem and a compatibility result for smooth MS coefficients. Reuse the existing real-linear maps and normalized uniqueness theorem.

It now follows, as a theorem rather than a definition of the independent candidate, that

\[
\sigma_{\rm BD}(x)=\operatorname{Re}(M(x)M(x)^\dagger)
=\frac12W(x)W(x)^T=\sigma_\infty(x).
\]

Modes are unique after the stated boundary frame is fixed. A constant unitary change of positive-frequency columns preserves their covariance. These two notions of uniqueness should not be confused.

The same-mode identity S(x,t)M(t)=M(x) immediately yields Eq. (48).

## 6. Quantitative covariance estimate

Let H_t=F(t)^{-1} and write

\[
Q(t)^T\Sigma(t)Q(t)=I_4/2+\Delta_t,
\qquad\|\Delta_t\|_2\le\epsilon_{\rm in}(t).
\]

For a fixed final x, write w=‖W(x)‖_2. The exact factorization is

\[
\sigma(x,t)=W(x)H_t(I_4/2+\Delta_t)H_t^TW(x)^T.
\]

Subtracting σ_BD(x)=W(x)W(x)^T/2 gives

\[
\begin{aligned}
\|\sigma(x,t)-\sigma_{\rm BD}(x)\|_2
&\le w^2\left[\tfrac12\|H_tH_t^T-I\|_2+
                  \|H_t\|_2^2\epsilon_{\rm in}(t)\right]\\
&\le w^2\left[\tfrac12\|H_t-I\|_2(\|H_t\|_2+1)+
                  \|H_t\|_2^2\epsilon_{\rm in}(t)\right].
\end{aligned}
\]

On the common eventual tail, choose `‖H_t−I‖≤1`, so `‖H_t‖≤2`. Therefore

\[
\|\sigma(x,t)-\sigma_{\rm BD}(x)\|_2
\le w^2\left[\frac32 D e(t)+4\epsilon_{\rm in}(t)\right].
\]

For example,

\[
C_\sigma=w^2\max\{3D/2,4\}
\]

proves Eq. (47). It is independent of the preparation scale. This establishes covariance convergence, which is exactly the manuscript's convergence claim. A trace-norm convergence theorem for arbitrary density operators is not required by Theorem 2.

## 7. Quantitative invariant periodicity

Let t_+=t exp(T). Because r∞≠0 and t>0, T>0 and t_+≥t. The exact phase increment satisfies

\[
\left|\Theta(t_+)-\Theta(t)-\pi\operatorname{sgn}(r_\infty)\right|
\le\frac12\int_t^{t_+}\frac{|r(u)-r_\infty|}{u}\,du
\le\frac12\epsilon_t(t).
\]

Since `K_BS^2=−I_4`,

\[
\exp[\pi\operatorname{sgn}(r_\infty)K_{\rm BS}]=-I_4.
\]

The relevant approximate relation is antiperiodicity after removing the local input free rotation. Define

\[
\mathcal S_x(t)=S(x,t)U_0(t)=W(x)H_t B(t)^{-1}.
\]

Orthogonal rotation Lipschitz bounds, the two inverse-F bounds, and antitonicity of the exact tails give

\[
\|\mathcal S_x(t_+)+\mathcal S_x(t)\|_2
\le w\left[2D e(t)+\frac12\epsilon_t(t)\right].
\]

Also `‖S_x(t)‖, ‖S_x(t_+)‖ ≤ 2w`. For real 2×2 matrices,

\[
|\det A-\det C|\le(\|A\|_2+\|C\|_2)\|A-C\|_2.
\]

Use C equal to the negative of the second response block. Its determinant is unchanged. Removing the input free rotation also preserves the response determinant. Consequently,

\[
|\tau(x,t_+)-\tau(x,t)|\le8Dw^2\epsilon_{\rm UV}(t).
\]

This proof does not assert closeness of the unstripped raw propagators. Their free ultraviolet rotations need not approach the same phase.

### Noise determinant and y

Let E be the fixed physical one-mode environment covariance, e_E=det E, and ν_E=√e_E. The symplectic block identity in the manuscript gives

\[
\det Y(x,t)=e_E[1-\tau(x,t)]^2,
\qquad y(x,t)=\nu_E|1-\tau(x,t)|.
\]

On the same tail `|τ|≤4w²`. Thus

\[
|\Delta_T\det Y|\le2e_E(1+4w^2)|\Delta_T\tau|,
\qquad |\Delta_T y|\le\nu_E|\Delta_T\tau|.
\]

A valid preparation-independent constant in Eq. (45) is

\[
C=8Dw^2\left[1+2e_E(1+4w^2)\right].
\]

For the sum involving y, use `8Dw²(1+ν_E)`. The exact one-environment identity proves a stronger y statement than the source's regular-stratum restriction. Derive the stated restricted conclusion from it. A generic multi-environment claim would require a different argument.

Alternatively, on a regular stratum with detY≥δ>0,

\[
|\sqrt a-\sqrt b|=\frac{|a-b|}{\sqrt a+\sqrt b}
\le\frac{|a-b|}{2\sqrt\delta}.
\]

For an anisotropic fixed environment, multiplying the environment-response block by a local input rotation need not preserve the full matrix Y. It does preserve detY. Do not accidentally introduce a full-noise-matrix equality while proving an invariant statement.

## 8. Analytic corollaries and uniform scope

The nonconstant response separation in Eq. (49) and Eqs. (B39)–(B42) is an analytic corollary for constant-coupling MS coefficients. It chooses a finite final scale x with `‖F(x)−I‖<1/2` before taking the preparation limit. The determinant gap follows from `(1−d)^2−d^2=1−2d>0`. No certificate for x=10 is needed. Do not strengthen this to nonconvergence at every final scale or for every generator allowed by the general theorem.

Appendix B also claims compact-parameter uniformity when its assumptions hold uniformly. To report this stronger scope, make uniform tail smallness and a common finite-interval generator bound explicit, or derive them from the relevant continuity and compactness assumptions. A bare assertion that the parameter set is compact does not itself bound an arbitrary parameter-dependent generator. The fixed-final, fixed-background conclusion of the numbered Theorem 2 is the primary completion target.

The retained-environment extension in Eqs. (50)–(52) is separate from the fixed-environment theorem. Preserve the preparation dependence of the same BD entropy marginal when exporting it. It can be an additional analytic corollary.

## 9. Recommended proof units and acceptance record

Suggested new names, not statements claimed to exist or compile:

- `LatestPDFTailDefinitions` and `LatestPDFTailAdapter` for Eq. (B5) and (B14).
- `GeneralUVPositiveFrequency` for an independent AC/a.e. boundary problem and existence/uniqueness.
- `LatestPDFTheorem2` for a literal combined theorem with the same W, S, τ, Y and σ_BD.
- `LatestPDFCoreSpec` for independent complete statement types and the PDF equation mapping.

Inspect existing equivalents before adding duplicates. Keep the existing analytic and numerical results. Avoid a large all-results import merely to extract a small fact.

Completion requires a source-matched build of the core target, full quantified type inspection, and axiom-dependency inspection. Rechecking exported proofs is a separate recorded verification step. Preserve the current Lean/mathlib pins and distinguish existing local receipts from new verification.

A completion record should have separate fields for `latest_pdf_theorem1_complete`, `latest_pdf_theorem2_complete`, `supporting_analytic_corollaries_complete`, and `full_paper_complete`. Only the first two are the primary requested target. None are marked newly verified by this review.

## References used in this review

1. User PDF, pages 6–8 and Appendix A–B, pages 14–17. Equation numbers above refer exclusively to that PDF.
2. Inspected repository files at the pinned commit:
   `Mukanov/Persistent/UVStateChannel.lean`,
   `Mukanov/Persistent/L1UVCompletion.lean`,
   `Mukanov/Persistent/UVStateChannelCompletion.lean`,
   `Mukanov/MS/PositiveFrequency.lean`,
   `Mukanov/Bosonic/ActualPhaseConjugatingEB.lean`.
3. Lean Language Reference, “Validating a Lean Proof”. Consulted for the distinction between a checked proof, axiom dependencies, and the meaning of the formal statement.
4. Mathlib documentation, `Mathlib.MeasureTheory.Integral.Bochner.Basic`. Consulted for the definition of the total Bochner integral and `MeasureTheory.integral_undef`.

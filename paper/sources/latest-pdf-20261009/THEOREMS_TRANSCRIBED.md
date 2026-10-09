# Authoritative latest-PDF theorem transcription

Source is the attached 21-page PDF with SHA-256
`9a1dd2d94e8b6fdf31a9c1073a3e967e9fed25a81308749589e4af66bea011ef`.
Title: *No Unique Quantum-to-Classical Transition: Inflationary Perturbations as Quantum Channels*.
Authors: Kazuki Ikeda and Yaron Oz.
The PDF is preserved byte for byte. No matching TeX source has been obtained.
Prose below is transcribed from the PDF. Mathematical layout is normalized to LaTeX.

## Theorem 1, PDF page 6

Let $\Phi=(X,Y)$ be a physical one-mode Gaussian channel and let $\tau=\det X$.
If $\tau\leq0$, then $\Phi$ is entanglement breaking.

Proof. For $\tau\leq0$, $|1-\tau|=1+|\tau|$, so the complete-positivity and
entanglement-breaking bounds in Eq. (29) coincide.

## Theorem 2, PDF page 8

Consider the symplectic dynamics with the local free rotations specified above.
Assume that $r(x)\to r_\infty\neq0$ and that the beam splitter term in Eq. (44)
is the only nonintegrable resonant contribution. Assume also that
$\epsilon_{\rm UV}(x_0)\to0$ and that the integrability bound in Eq. (B14) holds.
At fixed final $x$, the response determinant $\tau$ is asymptotically
$T$-periodic in $\ln x_0$. For a fixed environment, the channel invariants are
also asymptotically $T$-periodic and

$$
|\tau(x;x_0e^T)-\tau(x;x_0)|+
|\det Y(x;x_0e^T)-\det Y(x;x_0)|\leq C\epsilon_{\rm UV}(x_0). \tag{45}
$$

On compact subsets of a regular rank stratum, the bound also holds with
$\det Y$ replaced by $y=\sqrt{\det Y}$. If

$$
\left\|\sigma_{\rm in}(x_0)-\frac{I_4}{2}\right\|_2
\leq\epsilon_{\rm in}(x_0),\qquad \epsilon_{\rm in}(x_0)\to0, \tag{46}
$$

then the evolved covariances
$\sigma(x;x_0)=S(x,x_0)\sigma_{\rm in}(x_0)S(x,x_0)^T$ converge to the unique
coupled Bunch-Davies covariance $\sigma_\infty(x)=\sigma_{\rm BD}(x)$. Moreover,

$$
\|\sigma(x;x_0)-\sigma_\infty(x)\|_2\leq
C_\sigma[\epsilon_{\rm UV}(x_0)+\epsilon_{\rm in}(x_0)]. \tag{47}
$$

The constants $C$ and $C_\sigma$ are independent of $x_0$ for fixed final $x$
and fixed background parameters.

## Required definitions, PDF pages 7 and 15

$T=2\pi/|r_\infty|$, $G_0=-\Omega_4$, and
$U_0'=G_0U_0$, $U_0(x_*)=I_4$.

$$
\widetilde G(x)=U_0(x)^{-1}[G_{\rm raw}(x)-G_0]U_0(x)
=\frac{r(x)}{2x}K_{\rm BS}+\frac{K_{\rm osc}(x)}x+K_{\rm rem}(x).
$$

$$
\Theta(u)=\frac12\int_{x_*}^u\frac{r(v)}v\,dv,\qquad
U_{\rm BS}(u)=e^{+\Theta(u)K_{\rm BS}},\qquad
K_{\rm osc}^{\rm rot}(u)=\frac1u U_{\rm BS}(u)^{-1}K_{\rm osc}(u)U_{\rm BS}(u).
$$

The oscillatory improper integral is interpreted as a limit of finite-interval
integrals, as explained in Appendix B.

$$
P_{\rm rot}(Z)=\lim_{R\to\infty}\int_Z^R K_{\rm osc}^{\rm rot}(u)\,du,\quad
\epsilon_{\rm osc}(t)=\sup_{Z\geq t}\|P_{\rm rot}(Z)\|_2,
$$
$$
\epsilon_{\rm rem}(t)=\int_t^\infty\|K_{\rm rem}(u)\|_2\,du,\quad
\epsilon_{\rm turn}(t)=\int_t^\infty\frac{|r(u)-r_\infty|}u\,du,\quad
\epsilon_{\rm UV}=\epsilon_{\rm osc}+\epsilon_{\rm rem}+\epsilon_{\rm turn}. \tag{B5}
$$

With $K_{\rm rem}^{\rm rot}=U_{\rm BS}^{-1}K_{\rm rem}U_{\rm BS}$,

$$
\|P_{\rm rot}(u)\|_2
(\|K_{\rm osc}^{\rm rot}(u)\|_2+\|K_{\rm rem}^{\rm rot}(u)\|_2)\leq g_K(u),
\qquad
\int_t^\infty g_K(u)\,du\leq c_K[\epsilon_{\rm osc}(t)+\epsilon_{\rm rem}(t)]. \tag{B14}
$$

The nonnegative envelope $g_K$ is integrable on the positive half-line of the
estimate. The PDF's discussion of uniform compact parameter families is
separate from the fixed-background, fixed-final-$x$ theorem statements.

## Formal interpretation and preserved scope

The implementation makes the local regularity of “symplectic dynamics”
explicit: locally integrable raw Hamiltonian coefficients on $x>0$, locally
absolutely continuous solutions, and the ODE almost everywhere. Conditional
oscillatory tails retain genuine finite-interval integrability. Separate
nonnegative-tail convergence and monotonicity are derived.

The BD predicate contains only the original raw mode equation, local absolute
continuity, and $[U_0(x)U_{\rm BS}(x)]^{-1}M(x)\to F_+$. It contains no proposed
fundamental matrix or covariance. These are identified after existence and
uniqueness have been proved. The covariance preparation family and fixed
channel environment remain independent data sharing the same propagator.

No numerical result, integer-order Hankel result, covariant-background
completion, or phase-fixed Schrödinger generator is asserted by this transcription.

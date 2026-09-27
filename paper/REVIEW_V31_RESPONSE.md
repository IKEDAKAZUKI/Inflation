# Review v31 — actual characteristic uniqueness and a strong quadrature test-family bridge

## Starting point and what is new

The supplied external review v20 assessed v29 (`5cbef6ae61209396f69f9f2268769b09916494ec`).
The live branch was already v30, `f8bb918278488844a56c6ec4cca491b6026ce058`.
This update therefore retains, rather than reimplements, v30's actual exponential
vectors, totality, displacement unitary and strong continuity, Weyl convention,
the same infinite-Kraus pure-loss all-input characteristic action, and physical-time
CP-divisibility results. The exact-head v30 integration was Actions #40,
run 36313123574; its existing 2,077-target audit was downloaded and revalidated.
That historical run is NOT verification of the present changes.

The central new result is **constructive injectivity of the original Weyl
characteristic transform on every complex trace-class operator**. This removes
the characteristic-uniqueness obligation identified separately from general
Gaussian realization. A second result connects the constructed Weyl group's
strong derivative to the original quadrature coefficient graphs on an explicitly
proved Hilbert-dense coherent-product test family. This second result is not a
claim of maximal-domain equality or essential self-adjointness.

## 1. Strong derivatives in the original Fock space

`ExponentialDerivative.lean` first proves an exact Hilbert-norm remainder identity,

\[
\|e(z)-|0\rangle-z|1\rangle\|^2=e^{|z|^2}-1-|z|^2.
\]

It uses a norm estimate, not unlicensed termwise vector differentiation, to
construct the strong complex derivative at zero. The same displacement operators
transport that result to every amplitude. Its Fock coefficients are

\[
(e'(z))_m=\frac{m z^{m-1}}{\sqrt{m!}}.
\]

`ExponentialLadder.lean` then proves the original creation/annihilation coefficient
identities and derivative inner products. No division by the amplitude is used,
so the vacuum and zero amplitudes remain included.

`ExponentialProducts.lean` reuses the old bounded tensor insertions and proves
Hilbert-space density of the span of all coherent products in the original
two-mode Fock space. `ExponentialQuadratures.lean` constructs all four old
quadrature images for those vectors. Image existence is a conclusion, not a
field or an added domain hypothesis.

`DisplacementGenerator.lean` proves the actual real strong derivative of the
same displacement group and the linearity/density of its differentiability
domain. `WeylQuadratureCore.lean` connects the old Weyl convention to the old
system q/p coefficient graphs:

\[
\left.\frac{d}{dt}(W(t\xi)\otimes I)e(z)\otimes e(w)\right|_{t=0}
=i(\xi_q q+\xi_p p)e(z)\otimes e(w).
\]

**Scope:** the named “core” lemmas establish a Hilbert-dense test family and
strong derivatives there. They do **not** establish density in a graph norm,
identify maximal closed generator domains, or prove essential self-adjointness.
The acceptance matrix keeps that stronger obligation open.

## 2. Constructive Weyl inversion, rather than a moment-law shortcut

`ComplexPlaneGaussian.lean` proves the integrability and value of the actual
complex plane Gaussian integral, with arbitrary complex linear terms and
positive real quadratic coefficient. `WeylGaussianIntegral.lean` uses the same
bounded displacement operators to prove, for arbitrary complex z,w,

\[
\int_{\mathbb C}e^{-|\alpha|^2/2-\bar w\alpha+z\bar\alpha+\bar w z}
 D(\alpha)\,d^2\alpha=\pi |e(z)\rangle\langle e(w)|.
\]

The displayed operator identity is constructed by **Hilbert-valued integration
for each vector**, followed by a proved boundedness estimate. No Bochner integral
into the bounded-operator norm topology, and no operator-norm continuity of the
Weyl representation, is assumed. Absolute integrability is proved before the
integral is used. The dyads are genuinely off diagonal; coherent density
operators alone are not used as an unproved completeness assumption.

`TraceCharacteristicContinuity.lean` proves continuity and the uniform bound
\(|\operatorname{Tr}(TD(\alpha))|\le\|T\|_1\) for every complex trace-class T.
`CharacteristicUniqueness.lean` connects the strong-vector integral to trace
pairing through the already proved trace-norm density. It reconstructs every
exponential matrix coefficient from the characteristic function and proves

\[
\boxed{
\big[\forall\xi,\ \operatorname{Tr}(T W(\xi))=
\operatorname{Tr}(S W(\xi))\big]\quad\Longrightarrow\quad T=S .}
\]

This is the literal manuscript trace order and the original Fock representation.
There is **no positivity, trace-one, finite-energy, Gaussianity, centering, or
finite-rank premise** on T or S. In particular, first and second moments have
not been substituted for the full characteristic function.

This resolves a necessary identification step underlying
`eq:channel_characteristic_definition`, `eq:ms_channel_characteristic`, and the
actual-map composition step associated with `eq:qsi_semigroup_matrices`. It does
not itself construct the general map appearing in those manuscript equations.

## 3. Equality of entire channels and a same-Kraus calibration

`ChannelCharacteristicUniqueness.lean` proves that the local map determines
**all** of a `FockChannel`'s reference extensions. It uses complex polarization
of the existing product action, followed by the existing matrix-unit
trace-norm density. Tensor uniqueness is not supplied as a new assumption.
Combining it with the previous result yields equality of whole actual channels
from their full-input Weyl actions.

`PureLossComposition.lean` applies this identification to the original
infinite-Kraus pure-loss maps:

\[
\Phi_\eta\circ\Phi_\theta=\Phi_{\eta\theta},\qquad
0\le\eta,\theta\le1,
\]

including equality of every reference extension on every joint trace-class
input. It also proves that the whole channel at eta=1 is the identity.
Both endpoints are included; the proof never divides by a transmission
parameter. This is an actual channel-composition result, not just a covariance
matrix identity. **It is a calibration, not a replacement of the general MS/QSI
model by pure loss.**

## 4. Independent specifications and fail-closed verification

`ReviewV31Spec.lean` contains seven independently stated propositions for the
strong derivative, the old quadrature test-family connection, strong-vector
dyad reconstruction, all-input characteristic reconstruction and uniqueness,
all-reference channel uniqueness, and same-Kraus reference composition.
There are 13 new rooted modules and 103 new named audit targets. These counts
include definitions, lemmas and contracts; they are not 103 independent paper
theorems and do not represent a completion percentage.

The fixed 1,971-target old audit and 106-target v30 audit are unchanged. A third
mandatory block adds the 103 new targets, so integrated verification now requires
**all 2,180 targets in one Lean load**. The two original audit validator functions
are unchanged. All old guards are retained, with 50 new audit-mutation checks
and 36 new scope/preservation checks. The exact v30 receipt protects 394 of its
401 source inputs byte for byte; only the same seven enumerated integration and
documentation paths are exempted. The manuscript, preparation, retained
entropy convention, original mathematics, dependency pins and production
workflow are protected.

`verification/review-v31-local/RESULT.json` and the associated raw logs record
what was actually checked locally. The targeted verifier freshly recompiles
all 13 new modules in import order and kernel-audits all 103 new targets. It
explicitly distinguishes reused pinned dependencies, the historical v30 CI,
and a future full integration. It does not label a targeted run as `lake build`
of the entire library, as an all-2,180-target local audit, or as hosted CI.

The unchanged production workflow still requires the full library build, all
old and new guards and the complete fixed-target audit, with exact-head
checkout, a single Ubuntu job, project-only cache and a 30-minute limit.
Ordinary push/synchronize does not start the heavy workflow. This session made
no new Actions request and accessed no monetary billing records.

## 5. Remaining full-paper obligations

The following are **not** completed by this update: maximal quadrature/generator
domain identification; general Gaussian states and implementing unitaries;
the actual general MS/QSI maps with the same retained entropy marginal;
output finite moment domain and covariance identification as conclusions;
normalized Gaussian measurement and preparation including the nonzero rank-one
response at det X=0; equality of that measure-and-prepare map to the same
actual channel; all-reference Gaussian EB sufficiency and the general
exact-zero/EB/time-set/extended-clock equivalence; quantitative Williamson
negativity; general positive energy-coordinate transformations; integer Hankel
continuation; full finite-turn action/geometry/Hessian/jets; the original ODE
interval enclosures, root counts, interval purity, quoted values and figures.

The general actual-output covariance premise therefore remains a genuine
remaining obligation. The original manuscript and its 179 equation labels /
222 registered claims are unchanged. Historical v30 acceptance files remain
frozen as historical records; v31 records characteristic uniqueness as newly
closed without rewriting that earlier snapshot.

## Publication status

The source update and local evidence are prepared against exact base
`f8bb918278488844a56c6ec4cca491b6026ce058`. No remote write, merge, visibility
change or new-head CI success is implied by the local artifact. Use the local
commit/patch and final session receipt to distinguish the delivered changes
from the live GitHub head. The complete paper formalization remains unfinished.

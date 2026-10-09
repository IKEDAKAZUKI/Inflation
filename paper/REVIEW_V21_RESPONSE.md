# Review v14 response — release v21

## 1. The baseline was newer than the attachment

The reviewed attachment targeted v19 `e8d64332467739b475b7103f95511ed8bc53f640`.
The branch actually found was v20 `da754d78bcb213ac87c48fd1f8073112fbd4d0d3`.
That source had 979 fixed audit targets, 169 project modules, and the actual Hankel
and cross-resolvent results already implemented. Its PR description had a stale,
different target count. The latest hosted run was cancelled, not successful.

This task first rebuilt that exact local source and passed all 979 fixed audit
targets using only propext, Classical.choice and Quot.sound. It did not label
the attached external rational calculations as Lean proofs, nor infer success
from the stale PR body. The current source was used as the baseline.

## 2. Preserve the completed Hankel/resolvent and probability results

The canonical first-kind Hankel amplitudes are built from the actual
Gamma/regularized-hypergeometric construction on the relevant noninteger chart.
Analytic signed normalization, phase-free moments and the source point's exact
interval membership feed the existing six-field certificate and original
ENNReal clock orderings. A nonempty open neighborhood is in the original
(mu,sigma_c) domain, not an independent interior ball of diffusion entries.
The global integer-order chart extension remains outside the completed scope.

The original cross-noise integral is equal to the A+lambda I resolvent for all
three source protocols, with physical invertibility, sqrt(mu), correct product
order and no commutation requirement on D. Numerical values of arbitrary source
covariances remain separate from this closed-form identity.

The previous source 2x2 Bures formula, singular/coincident-time cases, all-finite-J
three-protocol laws, Gaussian replacement, same-noise covariance, actual slow
upper-certified clock and established MS/BD results are preserved unchanged.

## 3. Original local-L1/locally-AC generality

The new `Analysis/L1Hamiltonian` module proves the actual Volterra series is
absolutely continuous on every finite interval and satisfies its original L1
matrix ODE almost everywhere. The conditional improper primitive uses finite
intervals and its actual improper limit; the oscillatory kernel is not required
to be absolutely integrable at infinity. Entrywise integral arguments are linked
to standard absolute continuity in the original finite matrix norm.

The product pairing of two locally AC Hamiltonian solutions has derivative zero
almost everywhere and is constant at all points. This supplies normalized
symplecticity and uniqueness without requiring continuous coefficients. For the
global extension, a countable increasing cover of the positive half-line uses
finite indicator cutoffs of the actual locally-L1 raw coefficient. Normalized
Volterra solutions agree at a common anchor and on overlaps. The a.e. exceptional
sets are handled through a countable intersection. The result is one global W
that retains the same UV tail; no extension through x=0 is asserted.

`Persistent/L1UVCompletion` derives the accumulated turn's local AC and a.e.
derivative, restores the original raw frame, and constructs the normalized
source solution. Required tail smallness, coefficient measurability and the
transformed Hamiltonian relation are consequences of the source hypotheses,
not independent assumptions about the desired solution.

`uv_L1_global_state_channel` and the independent
`PaperSpecV21.originalTheoremTwoL1_checked` take standard local-L1 raw data and an
a.e. Hamiltonian identity. Their conclusions include one globally locally-AC W,
its actual a.e. raw ODE, pointwise symplecticity, the original frame normalization,
actual quantum covariance, the quantitative initialization/state limit and
fixed-environment channel invariant periodicity. The previously proved
one-environment noise-amplitude estimate also applies. The uniqueness theorem
covers all normalized locally AC solutions, not just the chosen construction.

This closes U01's original fixed-final-time/fixed-parameter regularity gap.
It does not claim that pointwise convergence plus compactness establishes the
appendix's separate common compact-family uniform estimate.

## 4. Actual retained BD environment, not a fixed replacement

`Persistent/RetainedEnvironment` starts from the independently specified global
BD mode family and the SAME global MS propagator. The environment at t is the
actual entropy marginal of the mode covariance at t. Its physicality and the
same-W matrix-CP dilation are retained. The original physical coefficient is
massRatio^2+r^2.

The canonical ultraviolet covariance tail gives nu_E(t)-1/2=O(1/t). Composing
with the period shift and using its positive dilation yields

    epsilon_E(t)=|nu_E(t exp(T))-nu_E(t)|=O(1/t).

Using the exact one-environment determinant identity, but with the two DIFFERENT
preparation marginals, gives

    |delta tau|+|delta y| <= C [epsilon_UV(t)+epsilon_E(t)].

Thus the source retained-environment periodicity follows with the actual
varying marginal, including singular noise. No fixed matrix is substituted.
An auxiliary zero-noise specialization extracts a response-only estimate from
an existing theorem; it is not the environment of the retained-channel theorem.
The independent `actualRetainedEnvironment_checked` contract quantifies the
actual mode family, its uniqueness, physicality, variation and source bound.

U02's retained-environment component is therefore proved. Its common uniform
compact-parameter propagation and independent sharper complex oscillatory
boundary-term remainder remain explicitly pending.

## 5. Proof organization, guards and verification

The additions contain 75 named theorems/lemmas. All 979 old targets remain in the
fixed manifest, now 1054 targets. The initial unpublished 12-file development layout
was bundled into three logical production modules plus one independent source
specification to avoid repeatedly importing long dependency chains. No mathematical
declaration was removed or weakened. Old declaration names/statements, both source
snapshots, references and Lean/mathlib pins are unchanged.

Seven new regression guards reject loss of the exact baseline, duplicate audit
targets, continuous-coefficient substitution, discarded environment variation and
the wrong physical mass. They are source-integrity gates, not mathematical proofs.
The existing certificate regeneration, proof-escape, source/version, import and
full-manifest checks are retained. Both the local and hosted workflows now run 42 guard tests. The hosted
workflow also includes the three source-version tests; no mathematical check
is replaced by these textual integrity tests.

Local combined Lean errors, new-target axiom checks, final file builds, the
full-root build and the full manifest audit are recorded distinctly. Source
fingerprints bind the final release evidence. The earlier cancelled CI is not
used to claim exact-head success. Actual hosted status and elapsed timing are
recorded on PR#3 without a second source commit just to edit the report.

## 6. Recovery and bounded CI cost

The unpublished production layout had failed its standalone build because
`Analysis/L1Hamiltonian.lean` did not import `Symplectic/FundamentalEvolution`,
which defines three symplectic lemmas used in its proofs. Those lemmas were
visible in the broad combined workshop, explaining why that diagnostic alone
was insufficient. This revision adds the direct import and proves the needed inverse-symplectic
identity locally, avoiding a dependency on the higher-level UV completion file.
It requires standalone production builds and the root build, followed by the
complete fixed-manifest audit. No theorem hypothesis or conclusion is weakened.

The previous hosted run #31 was cancelled after its 20-minute ceiling. Its raw
log contains no Lean error before cancellation, but it did not complete the
library or audit and is not reported as a success. The new workflow preserves
all targets and source checks, allows one bounded 30-minute cold run, and caches
only project artifacts under `.lake/build`, never dependency packages or the
whole `.lake` directory. Pinned mathlib distribution caching remains separate.

One authorized workflow-only commit precedes the batched proof push. Neither
ordinary push starts Actions. Only one exact-head integration run is requested
after local proof checks. Subsequent PR metadata records the actual result
without another source commit. Actual elapsed time and cache size are reported
from evidence, not predicted; no account billing data is accessed.

## 7. Completion boundary

Full-paper completion remains false. Actual bosonic states, POVMs and normal
channels, all-reference EB and TMSV operator semantics, common compact-parameter
uniformity, the independent sharp oscillatory tail, integer-order Hankel
continuation, finite-turn action/geometry/jets, and validated source numerical
figures remain distinct. The Gaussian matrix threshold is T_G, not operator N_EB.

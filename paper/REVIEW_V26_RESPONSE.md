# Response to external review v17 — implementation v26

## Baseline and source identity

The supplied review evaluated v24. At the start of this update the requested
GitHub branch already contained v25, commit
`cdf0c3038bd8e696d2c1da940bc09873aa45afe0`, with exact-head hosted run #35 successful.
We therefore preserved that published work and advanced its remaining
operator/separability obligations. A separate clone and project build copy
were used; earlier uncommitted worktrees were not edited.

The requested Drive manuscript was fetched and its bytes compared with the
tracked Drive snapshot. SHA256 is
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
The canonical aligned source remains at
`1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`.
No manuscript version, bibliography, quoted parameter or numerical value was
silently replaced.

## Review items now connected

The review's EB-sign route required full trace-norm-closed separability,
bounded finite-ket witnesses and the existing Jordan criterion. v26 implements
that route. It first constructs literal product Hilbert vectors and reference
conjugation, then defines separability by a real convex hull followed by
trace-norm closure. Independent contracts repeat the product-coordinate and
closure specifications rather than merely naming the implementation predicate.

The finite-rank bounded witness is

```
W_s = sum_{a,b in s} conjugate(v_a) v_b |b_S,a_R><a_S,b_R|.
```

For any existing bounded PT operator S the exact finite-coefficient identity
is `Tr(W_s rho) = <v_s,S v_s>`. Product states give nonnegative values. The
bounded trace pairing extends this inequality through the full separable
closed convex hull. Taking the ordinary Hilbert-space finite-ket limit gives
S >= 0. A trace-class hypothesis on S is needed only when taking its actual
logarithmic CFC trace norm. This is precisely why no globally continuous
partial-transpose map and no convergence of approximate PT operators is
needed. No unsupported PPT-to-separability statement is inferred.

## General positive-density expansion is not a separable decomposition

For each positive trace-class rho, `CFC.sqrt rho` gives actual l2 columns u_i.
Their rank-one sum converges in the existing CFC trace-norm Banach space to
rho. For trace-one rho, sum_i norm(u_i)^2 = 1. A closed-convex HasSum lemma,
with zero-weight columns handled explicitly, proves density of convex pure
mixtures in all states. These pure vectors can be entangled. This result is
not a claim that every separable state has a countable product decomposition.

Actual left/right pure-factor Hilbert embeddings induce bounded trace-class
sandwich maps. Their norm-one cases preserve trace. The positive expansion and
continuity prove that an arbitrary mixed density tensor a pure factor is
separable, including an infinite-dimensional mixed reference marginal.

## Actual all-reference pure-loss EB and same-source zero criterion

The zero-transmission channel output is proved, as a literal operator identity
on **every trace-class input**, to be vacuum tensor its compressed reference
marginal. The marginal of a density input is positive and trace one. Its
separability follows from the mixed-product result, with no finite-rank,
Gaussian, or purity assumption on the input/reference.

At any positive transmission the source TMSV n>0 has the previously proved
actual NPT output, now proved not to lie in the full closed separable set.
Thus the constructed pure-loss channel is all-input/all-reference EB iff eta=0.
For the same source TMSV at every n>0, an existing self-adjoint trace-one
trace-class output PT is supplied and its actual log trace norm is zero iff
that channel is EB. The equivalence is not just a covariance threshold.

For a time-parametrized pure-loss family, zero-logarithmic-norm and EB threshold
sets agree before taking infima. This assertion has no finite-onset existence
claim and is not substituted for the manuscript's general Gaussian clocks.

## Local channel composition and EB post-processing

The local-channel interface carries actual bounded complex-linear trace-class
maps, actual positive trace-preserving extensions at every reference type, and
literal product compatibility on arbitrary local trace-class inputs. It does
not carry a separability-preservation or EB-preservation assumption.

The latter properties follow from product action and trace-norm closure.
Composition is actual composition of all maps; both EB pre-processing and
post-processing stability are derived. EB followed by non-EB rules out an
intermediate local-channel factorization. To avoid a vacuous abstract package,
the concrete noisy pure-loss family instantiates the interface. Its local map
is extracted using an actual one-dimensional reference isometry, all reference
maps equal the already constructed pure-loss channel, and product compatibility
is proved from its convergent Kraus coefficient series for every trace-class
input. The v25 Heisenberg duality/CP/normality results remain independently
available and unchanged.

The general MS/QSI Gaussian implementation and the source's numerical
finite-turn EB revival still need their own actual-channel and numerical
certificates. They are not completed merely by this generic post-processing
lemma or by the concrete reset/loss example.

## Scope deliberately not promoted

`prop:finite_energy_eb` and the general Gaussian PPT/separability prose remain
pending. Mixed-output quadrature Hilbert-Schmidt images and the X,Y/Weyl action
remain to be constructed, including for the pure-loss example. General
Gaussian measure-and-prepare must handle the singular rank-one layer
`det X=0, rank X=1`; vacuum reset alone is not that construction. Quantitative
spectral negativity and arbitrary positive h_S energy coordinates also remain.

The integer Hankel continuation, finite-turn action/geometry/jets, and actual
ODE/roots/purity/negativity/figures remain as listed in the acceptance matrix.
The source values (epsilon=1e-4, r0=1.2, m_bare/H=0.5,
N_on=-2.5, N_off=1.5, w=0.3, x_i=250, x_Lambda=20, N_f=6,
roots about -0.28 and 1, final log negativity about 0.07 for n=0.2) are not
newly certified by this release and are not replaced by nearby simulations.

The completed sharp actual MS matrix-tail proof is retained. The source's
single-integration-by-parts prose needs its second-step clarification, and
the literal finite-frequency expansion is separately tracked; neither issue
invalidates or downgrades the completed sharp matrix estimate.

## Verification and publication

120 new named audit targets in 9 modules supplement all 1528 retained targets
for a fixed 1648-target audit. Six independent source contracts and 20 new
mutation regressions protect full closure, actual product coordinates, the PT
domain, source n, noisy map identity, all-reference scope, and the absence of
begged separability/EB interface fields. Full-paper/general-Gaussian/numerical
scope cannot be promoted by the acceptance matrix guards.

The release command is

```
python3 scripts/verify_release.py --output verification/review-v26-release
```

Only a successful immutable-source full run is release evidence. It records
the full incremental library build, all 135 guard tests, all source/coverage
checks, all 228 reachable project modules/230 escape-checked Lean files, and
every fixed axiom target. All source hashes are compared with final Git blobs.
The allowed kernel dependencies remain propext, Classical.choice and Quot.sound.
Dependency/project caches are reused; no clean/cold rebuild is claimed.

The existing workflow is unchanged: no heavy ordinary-push or synchronize
trigger, one Ubuntu job, exact-head checkout, project-only cache, concurrency
protection and 30-minute upper bound. One consolidated push and at most one
new exact-head hosted request are intended. Actual hosted status must be
reported separately; v25 run #35 is not v26 evidence. No billing record was
accessed and no monetary cost is asserted. PR #3 is not merged automatically.

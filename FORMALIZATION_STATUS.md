# Formalization status — Review v21

**Full-paper formalization is not complete.** This is the current authoritative
scope record. Review-v20 status and older mixed coverage prose are archived in
`paper/history/`; prior successful results are not reclassified as outstanding.
The 12 review-v14 acceptance conditions remain in `paper/REVIEW_V21_ACCEPTANCE.json`.

## Baseline actually found and verified

This update starts from branch commit
`da754d78bcb213ac87c48fd1f8073112fbd4d0d3`, not the older v19 commit in the
attached review. At this exact baseline the repository has **979** fixed audit
targets and 169 project modules. The PR description's different target count
was stale and is not verification evidence. The associated run #31 was cancelled;
it is not described as a successful exact-head integration result.

Before adding these proofs, this task completed a local full-library build and
an exact-source 979/979-target audit, allowing only propext, Classical.choice and
Quot.sound. Raw baseline logs are retained with this release. Existing Hankel,
resolvent, Bures, finite-observation, MS and BD results are preserved.

## New original local-L1 / locally-AC theorem

`Analysis/L1Hamiltonian.lean` proves local absolute continuity and the a.e. ODE
for the actual pre-existing Volterra series. The source conditional improper
primitive is handled without imposing absolute integrability of its oscillatory
kernel at infinity. A countable finite-interval cover provides its a.e. derivative.
Absolute continuity is the standard mathlib property in the actual matrix norm,
not an entrywise proxy with an unproved norm bridge.

The Hamiltonian pairing of two locally AC solutions is absolutely continuous
and has derivative zero almost everywhere. Thus the pairing is constant at every
point, and infinity normalization yields pointwise symplecticity and uniqueness.
For merely locally-L1 raw coefficients, finite cutoffs give globally-integrable
Volterra systems. Their normalized solutions are matched at a common positive
anchor and glued on a countable increasing cover of x>0. This constructs one
locally AC global W with the same given UV tail and an a.e. raw equation. The
singular endpoint x=0 is not extended or normalized artificially.

`Persistent/L1UVCompletion.lean` restores the original integrated turn and
free/beam-splitter frame at locally AC regularity. Its a.e. frame derivative is
derived from the original coefficient decomposition. Required tail smallness,
rotated-coefficient measurability and transformed Hamiltonian structure are all
derived from the original data, not supplied as conclusion-level assumptions.

The source-facing theorem `uv_L1_global_state_channel` takes UVHypotheses,
standard `LocallyIntegrableOn` raw coefficients on x>0 and an a.e. Hamiltonian
identity. It constructs the same W and proves the actual state bound and limit,
fixed-environment response/noise-determinant periodicity and matrix-CP dilation.
There is no `Continuous` or `ContinuousOn` coefficient hypothesis. The companion
`uv_L1_normalized_global_unique` compares ALL locally AC normalized solutions,
not only the selected patch construction. Previously proved one-environment
noise-amplitude inequalities continue to apply to the same symplectic flow.

This closes the original fixed-final-time/fixed-parameter local-L1/AC regularity
condition. It does not automatically prove the appendix's stronger common
compact-parameter envelope/cutoff/propagator assertion. That remains distinct.

## New actual retained-BD-environment periodicity

`Persistent/RetainedEnvironment.lean` uses the actual entropy block of the
independently specified global BD modes. It is not replaced by the vacuum,
a fixed mixed matrix, or a product initial reference trajectory. The physical
constant-turn coefficient remains massRatio^2+r^2.

The actual BD covariance tail implies

    nu_E(t)-1/2 = O(1/t),
    epsilon_E(t) = |nu_E(t exp(T))-nu_E(t)| = O(1/t).

For the same global W and its two distinct preparation-dependent entropy
marginals, the source bound is proved:

    |tau(t exp(T))-tau(t)| + |y(t exp(T))-y(t)|
       <= C [epsilon_UV(t)+epsilon_E(t)].

The actual periodic limit follows. No positive lower bound on det(Y), no pure
entropy marginal and no constant-environment substitution is needed. A zero-noise
auxiliary specialization is used only to extract an existing response-only bound;
it is not used as the retained-environment model. The final independent contract
quantifies the actual BD mode family, its uniqueness, the same W, physicality,
noise variation and the original physical mass convention.

## Preserved actual Hankel and cross-resolvent completion

The v20 canonical Gamma/regularized-hypergeometric construction supplies the
source noninteger first-kind Hankel amplitudes, analytic signed Wronskian -1/2,
phase-free moments and proved membership of the ACTUAL source benchmark in the
previously certified normalized s,q box. Gamma interval proofs use its actual
integral and proven analytic tails, not the unformalized external Stirling script.
The original ENNReal clock theorem is instantiated by that same diffusion,
giving Nacc(1)<=0.1<T_G<0.3<=Nacc(10). Joint continuity and the fixed-time strict
certificate give a nonempty open neighborhood in the ORIGINAL (mu,sigma_c)
parameter plane. The local noninteger chart contains the source benchmark;
an integer-order extension over the full mass range remains unproved.

The original three-protocol cross-noise integral equals its A+lambda I resolvent
with the correct sqrt(mu) factor and product order. Physical invertibility is
derived; D need not commute with the drift. Oriented integral identities extend
to all real times, but probability and CP applications retain nonnegative time.
These completed claims are not recreated from the attached external diagnostics.

The source 2x2 PSD Bures identity, all finite-J three-protocol laws and bounds,
coincident-time normalization, original slow clock, global concrete MS/BD
solutions and all earlier audit targets remain unchanged.

## Current remaining manuscript obligations

1. Actual bosonic Hilbert-space states, Gaussian POVMs, normal CPTP channels,
   all-reference trace-norm-closed separability, and TMSV partial-transpose,
   trace-norm and negativity semantics. Only after that bridge identify the
   Gaussian matrix zero T_G with operator-level N_EB.
2. A common compact-parameter/final-time uniform theorem with common envelopes,
   cutoffs and finite-interval propagation bounds; and the independently stated
   sharp complex oscillatory boundary term with its uniform inverse-square
   remainder. Pointwise convergence plus compactness is not used as a shortcut.
3. Canonical integer-order Hankel continuation over the full original mass
   range, rather than defining it everywhere by a noninteger sine denominator.
4. Finite-turn covariant action/metric, connection/Hessian, turn/entropy mass,
   smooth global completion with preserved jets, and their dynamical identities.
5. Validated actual ODE and all source numerical/figure claims: root counts and
   uniqueness, all-interval purity, quoted onset/probe/TMSV/negativity values.
   The already proved benchmark clock inequalities do not certify every number.

The newly proved local-L1/AC theorem and actual retained-environment periodicity
are removed from this pending list, not silently left as historical obligations.
The remaining operator and uniformity layers are not hidden behind a build count.

## Verification, provenance and cost

There are three new production modules and an independent source specification,
containing **75 new named theorems/lemmas**. All 979 previous audit targets remain;
the full fixed manifest is **1054**. The source graph has **173 project modules**.
The recovered unpublished proof layout was already bundled by logical layer.
Its standalone L1 build had stopped on missing imports; this revision explicitly
imports the existing symplectic evolution lemmas and checks the production modules
individually and through the root. No statement or mathematical premise is weakened.
Original-layout timing is not used as evidence of the present build result.

The canonical manuscript SHA256 is
`1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`.
The requested Drive snapshot SHA256 is
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
Both sources, bibliography and Lean/mathlib pins are unchanged. The latest Drive
metadata still identifies the manuscript last modified on 2026-09-10.

Seven new negative/positive integrity tests reject baseline loss, duplicate
targets, substitution of continuous coefficients, zero environment variation or
the wrong physical mass. They are not substitutes for the independent Lean
specifications. Existing certificate, source, import and escape guards remain.
The local immutable records and raw build/audit logs are in
`verification/review-v21-release/`; final exact-head hosted status is recorded
separately on PR#3. A cancelled older run is never used as evidence for a new head.

The previous exact-head run #31 stopped at its 20-minute cold-build ceiling.
The updated workflow retains one Ubuntu job, explicit head checkout, distribution
cache and every verification gate, adds a project-only `.lake/build` cache, and
allows a bounded 30-minute cold run. It never archives all of `.lake` or dependency
packages. The three source-version guard tests now run in hosted CI as well,
giving 42 local and 42 hosted guard tests. Ordinary pushes still do not run CI.
The workflow-only commit is `99b54aac3ec415e5bdc8525680723e1ef3f67607`; proof changes
are then batched in a non-force push, followed by one requested exact-head run.
Actual elapsed time is read from that run, not predicted. Billing is not accessed.
Counts are not completion percentages; cached mathlib is not a source rebuild.

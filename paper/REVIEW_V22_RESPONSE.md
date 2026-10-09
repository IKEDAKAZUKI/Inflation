# Response to attached review v14 — implementation release v22

The attached review describes v19. The actual starting HEAD was v21
875aaa1f3f9fe060c9d65dc1bd6d56a7de330c40, with successful exact-head run #32.
The actual Hankel input, source resolvent, original local-L1 theorem and retained
BD environment were already implemented and are preserved byte-for-byte in
their existing Lean modules. They are not reconstructed from external numerical
diagnostics or mislabeled as new work here.

This release addresses the two distinct analytic obligations left in U02:
the signed sharp source oscillatory tail, and common parameter/final-time
state/channel bounds. The implementation, explicit hypotheses and current
remaining boundaries are documented in FORMALIZATION_STATUS.md. Source-facing
independent contracts are in Mukanov/Paper/ReviewV22Spec.lean.

## Implemented proof chain

1. A complete-space conditional-integral FTC and two integrations by parts
   construct the actual complex tail. Positive-real complex powers are
   identified with the original phase expression. Both signs share one
   explicit inverse-square remainder constant, with no unproved absolute
   integrability of the oscillatory 1/u kernel.
2. Common coefficient envelopes give one normalization cutoff before choosing
   a parameter. Existing actual Volterra solutions retain local-AC regularity,
   a.e. raw equations, pointwise symplecticity and original normalization.
3. Finite-interval raw L1 norm bounds yield actual propagator norm bounds by
   cutoff Volterra construction and initial-value uniqueness. No bound on the
   unknown solution is assumed as a substitute for this derivation.
4. The same global W gives uniform raw covariance and response/noise-invariant
   bounds. Normalized uniqueness identifies the channel's auxiliary solution
   with the state's solution. One final independent theorem provides common
   constants and cutoff, and explicit epsilon-uniform convergence, for both.

## Scope not silently promoted

The general uniform result has explicit common analytic inputs. Discharging
those inputs for every claimed concrete compact family, reducing every actual
MS oscillatory matrix entry to the printed complex kernels, and uniformly
upgrading the actual varying retained-BD environment remain separate tasks.
The existing retained-environment pointwise result remains valid and unchanged.
This release does not assert actual bosonic normal-channel/all-reference EB or
TMSV operator semantics, integer-order Hankel continuation everywhere, full
finite-turn geometry, or all numerical/figure claims. Full-paper completion
remains false and T_G is not identified with operator N_EB.

## Audit and publication contract

There are 36 new named results, with all 1054 previous audit targets retained
and a total of 1090 targets. Nine regression tests are added to the 42 previous
guards; the existing workflow executes all of them without new workflow edits.
The full release verifier records input hashes, source provenance, 179 equation
labels, 158 claims, complete build and allowlisted axiom results in
verification/review-v22-release/. Editor diagnostics alone are not publication
proof, and a previous successful hosted run is not a new exact-head result.

Ordinary pushes do not trigger Actions. Publication is one batched fast-forward
after local verification; at most one new exact-head integration run is requested.
The one-job 30-minute workflow, project-only cache and all gates are unchanged.
Billing records are not read and no currency cost is invented.

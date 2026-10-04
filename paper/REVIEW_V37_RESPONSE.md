# Review v37 response to external review v28

## Constructed one-mode implementing unitaries

The balanced passive transformation is an actual unitary on the original two-mode Fock space. Its action follows from the original exponential-vector Gram kernel and totality. The corresponding bounded Weyl relation is proved on every vector.

A finite word of the existing two-mode squeezing unitary, balanced mixing and ancillary quarter phases implements a diagonal transformation on the system and the identity on the ancillary mode. A joint unitary commuting with the ancillary Weyl algebra preserves the ancillary vacuum subspace. The proof uses the established strong generator on the original coherent core, identifies the zero-annihilation subspace, and extends the bounded intertwining identity by density. The inverse unitary preserves the same subspace. Compression is therefore proved to be an isometry with a two-sided inverse before it is packaged as a one-mode unitary.

Positive diagonal squeezers cover every d>0. The inverse branch includes d<1 and the identity endpoint d=1 is retained. Complex Bogoliubov coefficients and unit-modulus phases then construct a one-mode Fock unitary for every real 2 by 2 matrix with determinant one. The vanishing anomalous coefficient is handled explicitly. The independent specification receives a matrix and its determinant condition, and concludes existence of a unitary with the full Weyl law. It receives no implementer or conjugacy hypothesis.

## Original anisotropic QSI channel and its semigroup

The v36 CFC matrices L,R are now implemented by actual one-mode Fock unitaries. Their genuine channels surround the already constructed loss-amplifier core. The resulting qsiImplementedChannel uses the original qsiXMatrix and qsiNoise. Its law is

    Tr[C_N(T) W(xi)] = exp(-xi^T Y(N) xi / 2) Tr[T W(X(N)^T xi)].

The input T is an arbitrary complex trace-class operator. Positivity, trace one, Gaussianity, purity and finite energy are absent from this identity's hypotheses. The original model inputs are the drift mass, symmetric diffusion, nonnegative time and microscopic CP matrix. At time zero the construction uses the actual identity channel and never inverts the zero noise matrix.

The original response and noise matrix composition identities feed the unrestricted Weyl law. Characteristic injectivity gives equality of the complete channel structures, including every reference extension. Consequently the same physical family is CP divisible, and the logarithmic trace norm of its original source TMSV partial transpose is antitone on nonnegative time. An exact zero persists. The proof never assumes a scalar composition law for sqrt(det Y(N)).

## General mixed-input moment bridge

The original prepared dilation now acts on an arbitrary mixed system-reference density through the actual CFC square-root columns of that density and of the environment. The reference index type is arbitrary at the purification layer. Square summability and absolute trace-norm summability justify rearrangement of the original Kraus columns. Their rank-one sum is the original reference-extended channel output. Their column operator supplies a rectangular Hilbert-Schmidt factor, and the output equals that factor times its adjoint.

For a finite-energy mixed system plus one bosonic reference and a finite-energy environment, all four first-quadrature images of this factor are constructed. The reference remains a spectator. Complex raw cross-Gram terms retain the products of generally nonzero means. Their cancellation occurs only after centering. Finite output energy is derived before the next channel's moment theorem is applied.

The moment composition theorem therefore applies through input Gaussian unitary, loss, amplification and output Gaussian unitary even when intermediate states are mixed. It yields the full original X,Y covariance for qsiImplementedChannel on arbitrary finite-energy mixed system-reference inputs. Gaussianity and output moments are never supplied as extra final premises.

## Same source output, actual partial transpose and original energy convention

The source-facing QSI theorem concludes finite energy and HasFockCovariance for the same C.sourceTMSVOutput, with all entries of the original tmsvOutputCovariance. Its original positive number-basis energy series has weight m+r+1. The existing conditional actual_positive_pt_implies_gaussian_threshold theorem is preserved, and receives its output energy and covariance from the constructed map. A positive original polynomial witness implies actual NPT, positive actual logarithmic PT trace norm, and non-EB of that same channel. Only the necessary zero-to-threshold direction is asserted until general EB sufficiency is proved.

The manuscript's QSI energy coordinates require an additional fixed preparation. The original qsiHamiltonianScale maps z=(sqrt(mu)Q,P/sqrt(mu)) into physical Q,P. An actual one-mode Fock unitary implements it. For the resulting density, the patch Hamiltonian expectation is defined by the original positive quadratic form (mu^2 Q^2+P^2)/2 on its square-root quadrature images. Its excitation above mu/2 is proved to equal n*mu.

qsiEnergyInputChannel is the raw original QSI channel preceded by that fixed input preparation. Its output is literally the raw map applied to the prepared density. The source covariance uses X(N)*S_H and the unchanged Y(N). The polynomial witness is unchanged because det S_H=1. The prepared-input family is not assigned the raw QSI semigroup or identity-at-zero law.

## Original Hankel benchmark and an actual operational nonimplication

The canonical functions at mu=1/5 and sigma_c=1/10 supply the original shell diffusion and its microscopic CP proof. No free diffusion, Wronskian, finite-time CP or assumed numerical enclosure enters the final benchmark channel theorem.

The previously verified source certificate supplies a witness margin at least 29/10 at N=1/10. Monotonicity of the original matrix witness retains this margin on 0<=N<=1/10. The actual constructed channel therefore has positive source-output logarithmic PT norm for every n>0 throughout that interval.

At N=1/10, the true worst-input slow stochastic discrepancy over the observation window [1/10,15], for n=1, is at most 1/1000. Its certified accuracy onset is at most 1/10. The energy-aligned diagnostic uses the same ratio n=1, actual input excitation 1/5 above ground energy 1/10, and positive actual logarithmic PT norm of the raw QSI output on that prepared input. The same raw channel is non-EB. This supplies an original-source stochastic-accuracy-with-entanglement-transmission result. An actual EB-first result and equality of exact-zero and EB clocks still require Gaussian EB sufficiency.

## Verification design and provenance

An unpublished v37 mathematical worktree was recovered at the v36 parent. Its original directory remains unchanged. A separate worktree records the recovery inventory and preserves the earlier development receipts. A failed canonical moment rewrite was repaired. Current source-proof errors and timeouts have distinct raw logs and receipts. Refactoring the general source witness into an abstract channel lemma avoids unnecessary expansion of large implementing-unitary definitions without changing the theorem hypotheses.

The candidate contains 33 new Lean modules and 14 independently stated source propositions. Its 90 explicitly maintained additional audit targets are selected mathematical milestones, propositions and proofs. They are not a count of every new declaration. All 2,680 previous fixed targets remain mandatory, giving 2,770 targets in nine generations. Every new module enters the root import graph. Every new source is included in proof-escape checks, and the new root audit file is required by an additive scanner. The original scanner and its regression fixtures remain byte-identical.

The original 31 guard suites, v36 receipt, old mathematics, manuscript and workflow files remain protected. New guard suites cover nine-generation completeness, fixed specification and energy-convention changes, unsupported scope promotions, and the new required audit source. Only propext, Classical.choice and Quot.sound are permitted by the dependency audit. This is not an independent replay of imported proof terms using a second kernel implementation.

The complete local procedure uses a fresh output directory:

    python3 scripts/verify_v37_local.py --output verification/review-v37-final-local

It freshly recompiles all 33 new modules with the unchanged checked runner, performs a full incremental lake build, executes all guard suites, and checks the complete nine-generation audit. It records every child exit status, raw log, source hash and before/after dependency revision. The final receipt must be consulted for actual outcomes. Reproduction uses another new directory. Build cache reuse is explicit. Failed receipts are never replaced by successful ones.

## Remaining original-paper obligations

Full-paper formalization remains incomplete. The remaining work includes general MS implementing dynamics and the original reference evolution, construction of its same retained environmental state on the original preparation surfaces, normalized measure-and-prepare including nonzero rank-one X, general all-reference Gaussian EB sufficiency, exact-zero/EB time-set equality and extended-infimum clocks, quantitative Williamson logarithmic negativity, general positive h_S energy coordinates, any remaining maximal individual generator-domain obligations, integer Hankel continuation, complete finite-turn action/geometry/jets, and the original ODE/root-count/whole-interval-purity/numerical-value/figure certificates.

The v36 acceptance matrix is historical and remains unchanged. The new acceptance matrix distinguishes the now implemented QSI bridges from these remaining obligations. No completion percentage is inferred from module, test or audit counts.

## Publication and Actions cost

Development and local verification precede a single guarded non-force push to the existing PR branch. The production and legacy maintenance workflows and dependency pins are unchanged. One necessary exact-head hosted integration is intended. Its actual run, attempt, status and duration belong to the separate publication record in PR #3. Main, private visibility and sharing are preserved. No monetary billing claim is made without billing records.

# Review v36 response to external review v27

## Original reduced output and its actual moment domain

The original `preparedDilation` is preserved. Its reference extension on a pure joint input has explicit Kraus columns indexed by the environmental square-root column and the traced environmental basis index. Their trace-norm rank-one sum is the same output. Their squared norms sum to the squared norm of the original input. These columns construct an actual rectangular Hilbert--Schmidt factor whose product with its adjoint equals that output. Arbitrary reference index types are allowed at this factorization layer.

The one-mode environment domain uses summability of `(k+1) rho[k,k]`. This is a moment-domain condition. The original oscillator energy conventions remain unchanged. The actual CFC square-root quadrature images are constructed by square-summable rows. For the TMSV input, system and reference quadrature images are constructed after inserting the environment, applying U on S,E, and tracing E. The reference R remains a spectator. Parseval and absolute summability justify the Gram interchanges. Finite energy of the reduced output is proved before evaluating its moments.

For an actual unitary U with its bounded Weyl law and an actual finite-energy environmental density, write A,B for the system response blocks, v=n+1/2, c=sqrt(n(n+1)), Z=diag(1,-1). The same source output has mean `(B d_E,0)` and covariance `[[v A A^T+B V_E B^T,c A Z],[c Z A^T,v I]]`. All sixteen entries equal the existing `tmsvOutputCovariance` function in the original intrinsic covariance graph. The output factor, moment domain and covariance are conclusions. Environmental Gaussianity is unnecessary for this moment theorem.

The actual marginal of a finite-energy reference density has finite one-mode energy. Its original retained-environment channel has the same conclusions. No reference state, preparation surface or retained density is replaced. Constructing the original general MS/QSI unitary and reference evolution remains an input-construction obligation.

## Constructed amplifier, with parameter-only hypotheses

The original `vacuumAmplifier` uses the already constructed squeezing unitary and its proved Weyl and graph laws. For every `0 <= lambda < 1` and `n > 0`, set `g=1/(1-lambda^2)`. The same output has system variance `g(n+1)-1/2`, reference variance `n+1/2`, and cross covariance `sqrt(g)*sqrt(n(n+1))*Z`. Its original positive spectral energy series sums to `(g+1)n+g`. Its root-free witness is `4g`, so the actual source-output PT fails positivity, its actual logarithmic trace norm is positive, and this same amplifier is not entanglement breaking. The independent amplifier propositions receive only lambda, its physical range and n>0. Zero squeezing is included.

## Actual canonical loss-amplifier and original QSI matrices

For `tau >= 0` and the scalar CP inequality `y >= |1-tau|/2`, define `G=y+(1+tau)/2`, `eta=tau/G` and `lambda_G=sqrt(1-1/G)`. The proofs give `G>=1`, `0<=eta<=1`, `0<=lambda_G<1`, `sqrt(eta)*squeezingScale(lambda_G)=sqrt(tau)`, and `(1-eta)G+(G-1)=2y`. No division by zero or exclusion of the identity endpoint is used.

`canonicalLossAmplifier` is the original pure-loss Kraus channel followed by the original vacuum-amplifier dilation. The unrestricted all-input law is

```
Tr[C_{tau,y}(T) W(xi)] = exp(-y ||xi||^2/2) Tr[T W(sqrt(tau) xi)].
```

It holds for every complex trace-class T, with no state, positivity, Gaussianity or energy restriction. Characteristic uniqueness proves equality of the complete channel structures, including arbitrary reference extensions. Literal composition has parameters `tau=tau2*tau1`, `y=y2+tau2*y1`; its CP bound is derived from the original bounds. The zero-noise unit-transmission channel is the actual identity.

For the manuscript's exact `qsiXMatrix mu N` and `qsiNoise mu N D`, the microscopic condition `(qsiInfinitesimalCP D).PosSemidef` implies the finite-time scalar CP bound using the existing matrix-valued CP integral theorem. It therefore constructs an actual isotropic canonical core for `tau=exp(-3N)` and `y=sqrt(det Y)`. At N=0 this core is the identity. For N>0 the original noise Y is proved positive definite, so the original source data construct

```
L = Y^(1/2) / sqrt(y),      R = L^(-1) X / sqrt(tau).
```

The CFC matrix square root supplies L, rather than an assumed factorization. The proofs establish positivity of L, determinant one and the symplectic identity for L,R, and the exact identities `L*(sqrt(tau)I)*R=X` and `L*(yI)*L^T=Y`.

This closes the parameter conversion, actual isotropic core and matrix canonicalization stages of the review's QSI route. Actual one-mode Gaussian conjugating Hilbert unitaries have not yet been constructed. The canonical core is not identified with the original anisotropic QSI channel. Its scalar composition rule does not prove the original anisotropic QSI semigroup law. These distinctions are executable acceptance guards.

## Verification and recovery provenance

Nineteen new modules contain 199 declared targets, including definitions, helper lemmas and twelve independently stated propositions. The original seven v36 propositions were retained unchanged when the five canonical-core propositions were added. All 2,481 published v35 targets are preserved, requiring 2,680 targets in the full eight-generation audit. Old-only or new-only logs fail.

The v35 checked compiler runner and structured guard counter remain unchanged. All 500 frozen v35 inputs are protected except seven explicit integration/documentation files. The 28 old guard suites are byte-identical. New suites audit the v36 target blocks, prevent scope/premise/endpoint mutations and execute the actual proof-escape scanner on isolated fixtures.

An unpublished v36 candidate was recovered from the authorized local worktree. Its historical verification stopped after its new modules compiled because `Path("AxiomAuditV35.lean", "AxiomAuditV36.lean")` incorrectly joined two filenames. The failed receipt remains byte-identical at `verification/review-v36-local/RESULT.json`, SHA-256 `5da83d207727e4ddc2900ce41da6dfb9881552357a4595d44864f3f1fd317d99`. A separate worktree preserves that candidate. The repaired scanner uses separate Paths. Its new 29-test suite checks every root audit file, missing roots, forbidden executable tokens, nested modules, comments/strings and the original joined-Path regression.

Current development failures and successful retries have separate raw logs and checked-runner receipts in `verification/review-v36-development`. Final local verification uses a new immutable directory, not an overwritten failed receipt:

```sh
python3 scripts/verify_v36_local.py --output verification/review-v36-verified-local
```

This recompiles all nineteen new modules with the checked runner, verifies pinned dependencies and source immutability, performs a full incremental library build, executes every guard suite and validates all eight audit generations. The final receipt gives the executed suite counts and outcomes. Reproduction requires another new output directory. Build-cache reuse is explicit; a cold dependency rebuild is not claimed. `#print axioms` reports dependency axioms; it does not independently replay every imported proof term with an alternative kernel checker.

## Remaining original-paper obligations

Full-paper formalization remains incomplete. General Gaussian implementing unitaries, original MS/QSI reference evolution on the original preparation surfaces, general positive h_S coordinates, normalized measure-and-prepare including nonzero rank-one response, general EB/exact-zero/time-set/clock equivalence, quantitative Williamson negativity, maximal individual generator domains, integer Hankel, full finite-turn action/geometry/jets, and the original ODE/root-count/whole-interval-purity/numerical/figure certificates remain unfinished. Existing pure-loss, TMSV, PT, MS and stochastic results are preserved.

`actual_positive_pt_implies_gaussian_threshold` is unchanged. The new prepared-source theorem constructs its energy and covariance premises for a supplied actual dilation and bounded Weyl law. Constructing the original general MS/QSI implementing dynamics is still separate. No completion percentage is inferred from declaration counts.

## Publication and cost controls

The production and legacy maintenance workflows, dependency pins, original manuscript and old proof targets are unchanged. The Drive manuscript SHA-256 is `9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`, matching the preserved Drive source snapshot. Development and final local checks precede a batched non-force publication. One necessary exact-head hosted integration is intended. Its actual run ID, attempt, outcome and any failure belong to the later publication record in PR #3. No monetary cost is claimed without billing evidence.

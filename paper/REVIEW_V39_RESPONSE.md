# Review v39: original normalized measure-and-prepare and actual QSI clocks

The supplied external review targets v37. The checked live parent was v38, `32b164fed1d7c9bb64958a05674247f8af1cd5e1`, with successful hosted Lean run #47. The v38 source proofs and every historical audit and guard are retained. An unpublished mathematical draft was recovered into a separate worktree, leaving its original directory unchanged. Its development receipts remain historical evidence; the new release requires fresh compilation.

## Constructed mathematics

The original coherent analysis representative is identified with the normalized coherent overlap for every Fock vector. Square-integrable Kraus frames produce a continuous trace-class map only after the integral trace norm has been bounded by the original input trace norm. Countable nuclear support justifies the Bochner series even for uncountable reference index types. The same amplified Kraus operators act on every reference. Normalized continuous mixtures are proved to lie in the original trace-norm closed convex set of separable states.

The selective instrument is positive on every reference, countably additive in trace norm, and nonselectively trace preserving. Its outcome trace equals the original v38 coherent effect pairing. Actual nonnegative weights and actual positive trace-one prepared densities then give the original full complex-input state-weighted output integral.

For k = |det X| and y = sqrt(det Y), the construction uses nu = y/(1+k), preparation gain G = nu+1/2 and measurement transmission eta = 1/G. Loss, coherent measurement, coherent preparation and amplification are actual channels. The identity sqrt(eta)*sqrt(G)=1 retains the original response. Output and input symplectic unitaries reconstruct X and Y. A negative determinant appears only in the classical outcome reflection; both implementing symplectic matrices still have determinant one.

`original_split_prepared_weyl` identifies each constructed prepared state's covariance with Y_P = Y/(1+k). `original_split_measurement_weyl` identifies the actual outcome distribution's Fourier noise with Y_M = k Y/(1+k), with the original X in its input characteristic. Thus the two summands belong to the actual output integral. They are not merely a feasible covariance decomposition. Equality at y=(1+k)/2 is included.

Full complex-input characteristic uniqueness identifies every reference extension with the original Gaussian channel. Consequently the original invertible map is entanglement breaking at the threshold. The X=0 case is separately implemented as an actual Gaussian reset, with input-output identity C(T)=Tr(T) C(vacuum) and all-reference EB. The nonzero rank-one case has not been promoted to completion.

For the original anisotropic QSI maps, scalar threshold, operator-level EB, and the same finite-energy source output's exact-zero logarithmic PT norm are equivalent. The Hamiltonian input-prepared output is compared with the same raw channel's EB property. Equality of physical event sets is proved before taking their extended nonnegative-real infima. Empty sets give infinity. Original light-field drift and microscopic CP also supply the finite threshold root and actual EB upper ray.

The original Hankel benchmark now proves the two operational directions using the actual channels: stochastic accuracy at N=1/10 while the channel is not EB, and actual EB at N=3/10 while the true source discrepancy for energy ratio 10 exceeds 1/1000. The EB-first probe uses n=10, excitation 2 above ground energy 1/10, and the corresponding actual energy-prepared output has zero logarithmic PT norm. The physical EB clock lies strictly between the two certified stochastic onsets.

## Fixed verification scope

There are 28 new Lean modules and 21 separately stated source propositions. The new audit block has 233 selected named targets, preserving all 2,873 earlier targets for a total of 3106. These include definitions and helper lemmas and do not measure paper-completion percentages. All 36 previous guard suites and the two new suites are mandatory. The source freeze, protected parent inventory, fixed manifests, independent statements and fail-closed parser are checked before the release audit.

Run `python3 scripts/verify_v39_local.py --output verification/review-v39-final-local` from the repository with its pinned Lean and dependencies. Every new module is recompiled, followed by the complete project build, all guards and all eleven audit generations. The runner records exit codes, timeouts, source hashes, output installation, dependency pins and structured guard execution counts. A fresh output path is required for every attempt. Publication and matching-head hosted CI are recorded separately in PR #3; an earlier receipt is never edited to claim a later push or CI result. The dependency audit is not an independent alternative-kernel replay.

## Remaining original-paper obligations

The nonzero rank-one response still needs its actual sharp quadrature measurement and original-channel identification. General all-rank Gaussian equivalence and quantitative Williamson output formulas are not claimed by the invertible sufficiency theorem. General MS two-mode implementers and actual reference dynamics, BD/finite-surface densities and retained marginals, general positive h_S preparation and energy bounds, remaining maximal domains, integer Hankel orders, finite-turn geometry/jets, and the remaining original ODE, root, purity and numerical/figure certificates remain explicit obligations. `full_paper_complete` remains false.

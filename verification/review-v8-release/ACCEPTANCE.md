# Review-v8 bridge acceptance map

The sources are the user-provided 2026-09-14 21:35:18 feedback and its
`mathematical_bridges.md`, retrieved from Library. The separate linked ZIP and
its claimed fifteen-item checklist were not available in the retrieved evidence. The canonical
179-equation manuscript and bibliography are unchanged.

Attached feedback: `貼り付けたマークダウン（1）(20260914-213518).md`,
22,482 bytes, SHA-256
`793bf35700aa8a5cddfd70efc543f412c2da0586dd59e1ad2622e5428ba2bbca`.

| Requested connection | Implemented result and scope |
| --- | --- |
| Same F for normalization and quantitative estimates | `uv_canonical_quantitative_construction` fixes the explicit `dressedFundamental`, including both forward and inverse linear tail bounds. |
| Cutoff independence | `dressedFundamental_cutoff_independent` and `normalized_fundamental_unique`. |
| Restore the original frame | `uv_rawFrame_hasDerivAt` derives the gauge identity using actual free and beam-splitter rotations and the phase derivative. |
| Match the raw coefficient | `uv_rawGenerator_eq_of_interaction_definition` identifies the reconstructed coefficient whenever the manuscript interaction-picture definition holds. Concrete MS discharge remains open. |
| Same U,F,input covariance in the state bound | `restoredFlow_covariance_identity` and `uv_canonical_raw_state` construct the rotated input error and apply the existing covariance theorem. |
| Construct finite evolution, including the join | `finite_interval_fundamental` and `hamiltonian_fundamental_extend`, with continuous coefficients, overlap uniqueness, and a local-equality derivative proof at the join. |
| Every positive final scale | `uv_canonical_raw_state_positive_scale` constructs the extended raw solution and quantitative state convergence under explicit raw-coefficient regularity. |
| Independence of finite extension | `raw_extensions_agree` on the common physical domain. |
| Preserve the fixed mixed environment | `paper_dilation_noise_difference_bounds` uses the same PSD one-mode environment for both actual dilation noise matrices. It includes the amplitude bound at rank changes. |
| CI storage cost | Whole-.lake GitHub cache disabled; mathlib cache retrieval, exact-head checkout, full axiom set and single combined audit retained. |

## Not accepted as complete

The full `UVStateChannelConclusion` and paper Theorem 2 remain pending. The
phase-integral one-period bound, local free-rotation determinant invariance,
response determinant continuity and their final channel estimate are not
claimed by the noise continuity helper. Concrete MS kernel conditions,
parameter-uniform estimates and positive-frequency BD identification remain
separate. Theorem 3 needs actual distinct response subsequence limits.

Actual bosonic state/POVM/normal-channel construction, arbitrary-reference EB
with trace-norm-closed separability, QSI actual noise CP/semigroup and stochastic
couplings, and finite-turn geometric and validated numerical certificates are
not claimed complete. None is replaced by a weaker scalar definition.

See `RESULT.json` for actual frozen-source verification results. This map does
not certify a run before that record reports all checks passed.

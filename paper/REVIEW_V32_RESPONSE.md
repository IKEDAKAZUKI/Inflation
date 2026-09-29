# Review v32: joint Weyl separation and the actual retained-environment dilation

This update responds to external review v22. Full-paper formalization remains
incomplete. It imports the existing local v31 history without reimplementing its
13 modules, then adds seven modules and seven independently stated specifications.
The manuscript, original preparation conventions, dependency pins, and production
workflow are unchanged.

## Baseline and preserved results

The live branch was read at v30 `f8bb918278488844a56c6ec4cca491b6026ce058`.
Its exact-head Actions run 36313123574, attempt 1, run number 40, succeeded.
That success is historical v30 evidence, not evidence for v31 or this update.
The imported v31 commit is `d336fdba5c6b1a0a2ab77f0ea5aea2ed0a09b71f`, with tree
`d99e417600841d3df0189057efac1b62517bd9d0`. Its original receipt is retained
byte for byte, SHA256
`af0d039f11d8dd8a9bc51c5396c414c2b3fcc9af60c7ee690f6ca4a2806549d1`.
All 424 source inputs and 25 stored logs were checked against that receipt.
The new guard protects 417 old inputs byte for byte; the seven allowed old changes
are integration scripts, the root import, README, and FORMALIZATION_STATUS.
All v31 mathematical sources remain unchanged.

## Constructed connections

### Joint Weyl injectivity on the original two-mode trace class

For arbitrary complex trace-class T and S on the same Fock space, equality of
all literal joint pairings Tr[T(W(xi) tensor W(zeta))] implies T=S. No positivity,
normalization, Gaussianity, finite-energy, or finite-rank premise is used.
A bounded weighted partial trace first reduces the reference observable to the
proved one-mode characteristic function. Reference-block duality and the existing
matrix-unit density then recover every original coefficient.

The joint displacement-dyad reconstruction includes an explicit real integrable
majorant and actual scalar trace/integral identity. It reuses the proven strong
one-mode integral rather than assuming operator-norm Bochner measurability of the
Weyl family. The joint law is connected to the SAME C.tensor and SAME sourceTMSVOutput.
A local characteristic law is a legitimate hypothesis about an existing C;
its original Gaussian-model existence is not inferred from that hypothesis.

### Actual all-reference dilation machinery

Coefficient reindexing constructs actual Hilbert-space unitaries. Rectangular
amplification constructs V tensor I for an actual Hilbert isometry V. Its channel
and the actual partial-trace channel have positive trace-preserving extensions
for every reference index type. Product compatibility is proved on the same maps.

For an arbitrary actual mixed density sigma, the columns of its positive CFC square
root give an operator-norm absolutely summable series of trace-class insertion maps.
The sum is proved positive and trace preserving, also on every reference extension.
The tensor trace pairing identifies the inserted factor as sigma itself. No pure
vacuum replacement, Gaussian-output field, covariance premise, or EB field is used.

Given an ACTUAL implementing Hilbert unitary U and ACTUAL reference density rhoRef,
the retained entropy state is the actual marginal Tr_S rhoRef. Composition constructs
C(T) = Tr_E[U(T tensor Tr_S rhoRef)U*] as an actual all-reference FockChannel.
The supplied U is not a formal matrix or an unspecified channel placeholder.

For the actual unitary observable-intertwining identity with A and B, the same
constructed map satisfies, for every complex trace-class T,

    chi_C(T)(xi) = chi_T(A^T xi) chi_sigma(B^T xi).

Its action on the SAME source TMSV has the corresponding joint characteristic law.
The construction permits arbitrary environment index types; only the one-mode
Weyl-law specialization uses a single entropy Fock mode. It does not restrict all
Gaussian channels to one environment mode.

## Exact boundary of this update

The original general Gaussian implementing unitary and original Gaussian reference
evolution have NOT been constructed from the manuscript's symplectic/ODE data here.
They remain inputs to the dilation theorem. Their observable intertwining is also
a dynamical hypothesis; the theorem derives the output law from it and the actual
mixed-state preparation. Thus this is a genuine operator-level construction layer,
not a completed general Gaussian MS/QSI model.

In particular, `actual_positive_pt_implies_gaussian_threshold` and its valid he/hV
premises are unchanged. Finite output energy, the original same-output covariance,
and the Gaussian characteristic function of the original retained marginal remain
to be constructed. This update does not rename or declare these premises solved.
The joint source-TMSV characteristic function is transported, not evaluated as a
closed Gaussian expression in this update. The optional finite-Schmidt-filter
all-reference separability characterization
was not implemented, and no non-Gaussian PPT-to-EB implication is asserted.

Other open obligations remain explicit in REVIEW_V32_ACCEPTANCE.json: normalized
measure-and-prepare including nonzero rank-one response and a quadrature PVM;
exact-zero/EB set and extended-infimum clock equality; quantitative Williamson
negativity; general positive h_S energy coordinates; maximal generator domains;
integer Hankel continuation; full finite-turn action/geometry/jets; and the original
validated ODE, total root count, interval purity, quoted numbers and figures.

## Additive verification

The complete fixed audit requires 1,971 legacy + 106 v30 + 103 v31 + 102 v32 targets,
2,282 in one combined audit. All older source validators and target sets remain.
Old-only and three-generation successes are rejected as v32 evidence. The new scope
guard freezes all seven independent propositions and explicit incomplete obligations.
Sixty audit mutations and 34 scope/preservation mutations are added to the existing
400 guard cases. Declaration and test counts are not paper-completion percentages.

Targeted local compilation, source hashes, integration build, and hosted exact-head
results are recorded separately. A `#print axioms` dependency audit is not an independent
replay of imported proof terms. The unchanged Lean 4.33.1 and pinned mathlib revision
are used throughout. The final execution receipt and PR #3 identify exactly which
checks actually ran and which remained pending.

## Cost and transport record

The existing production workflow remains byte-identical: exact head, one Ubuntu
job, project-only cache, concurrency, pipefail, all guards/targets, 30-minute cap,
and no heavy ordinary-push or synchronize trigger.

Maintenance PR #7 was closed without merge after cache-only run 36510018213,
attempt 1, failed at the exact cache lookup. The fail-on-cache-miss guard stopped
before compilation or artifact export. It was not rerun. This transport failure
is retained and is not proof evidence. The already available pinned compiler and
mathlib archive were used locally instead. Temporary transfer copies are private
and distinct from the original manuscript folder. No billing records were accessed.

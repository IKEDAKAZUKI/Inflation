# Inflation — Lean 4 formalization

Lean 4 formalization of the formalization-aligned Mukhanov–Sasaki / Gaussian-channel manuscript.

The canonical formalization-aligned input for this branch is the byte-for-byte snapshot `paper/manuscript/main.tex`: **179 distinct `eq:` labels**, SHA-256 `1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`. CI hashes and parses the source directly against `COVERAGE.md`; the exact `paper/manuscript/references.bib` is also pinned by `paper/REFERENCES_SHA256`. `paper/versions/` preserves the exact aligned-179 and submission-164 source snapshots separately; label count alone is never treated as a version identifier.

## Current architecture

The formalization uses the manuscript's mode-first phase-space order `(q_S,p_S,q_E,p_E)` with mathlib-native matrices. Algebraic helper results are separated from paper-facing semantic closure. Scalar CP/EB inequalities and TMSV threshold algebra are not presented as substitutes for semantic entanglement breaking, and Theorem 2 is not declared proved until the dressing–Volterra–covariance/response chain is actually closed.

See `FORMALIZATION_STATUS.md`, `COVERAGE.md`, and `paper/CLAIMS.yaml` for the exact state. The claim registry covers theorem, proposition, corollary, lemma, prose-mathematical, numerical, and figure claims in addition to labeled equations.

## CI cost policy

The expensive GitHub Actions job runs only when a draft PR is explicitly marked **ready for review** (or by manual dispatch). Ordinary branch pushes, draft synchronization, and PR reopening do not trigger the build. Superseded runs are cancelled, mathlib dependencies are cached, and the workflow performs one build plus coverage/proof-escape/allowlisted-axiom checks.

## Review-v9 state/channel integration

`ChannelPeriodicity.lean` and `UVStateChannelCompletion.lean` connect the
actual phase integral, local free-rotation removal, sharp determinant bound
and fixed-environment noise estimate to the canonical Volterra construction.
The continuous-coefficient variant now returns `UVStateChannelConclusion`
for the same constructed raw flow and general initialization family.
Independent specifications require a common threshold and uncertainty transport.
Concrete MS/BD identification, locally-integrable generality, uniformity and
operator-level quantum-channel semantics are still separate obligations.

Mathlib's precompiled cache remains enabled. Whole-.lake GitHub cache saving
is disabled. Ordinary pushes still do not trigger expensive CI.

The actual QSI noise integral also satisfies the derived composition law.
`NoiseCP.lean` derives its finite-time CP integral and nonnegative-time matrix
positivity from the microscopic diffusion defect. This is separate from the
Hankel diffusion and normal bosonic-channel constructions.

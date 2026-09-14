# Frozen-source verification

Verified source commit: `85e80a201e942c88e35ebca84da2ad7279ee27ba`.
Verification completed at 2026-09-14 20:54:12 UTC.

`RESULT.json` records all ten checks with exit code zero, `passed: true`, and
`source_unchanged: true`. `COMMITTED_INPUTS.json` records the additional check
that all 95 fingerprinted inputs match the exact committed Git blobs.

The library build reaches all 69 project modules. The fixed axiom audit checks
214 of 214 declarations and permits only `propext`, `Classical.choice`, and
`Quot.sound`. Ten axiom-guard tests and eight claim-guard tests pass.
The source escape scan covers 71 Lean files. The registry has 74 claims and
179 of 179 canonical equation labels; these counts do not mean full-paper proof.

Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
were used with the existing compiled dependency cache. This is an incremental
build, not a clean-machine build. Every command and its output is retained here.
The original manuscript and bibliography byte hashes are unchanged.

The evidence-only publication commit preserves the verified proof/configuration
inputs. Earlier development runs, including a run invalidated by an intervening
source correction, are not presented as this frozen-source verification.

The formalization remains incomplete at the full-paper level. See
`FORMALIZATION_STATUS.md` for the remaining bosonic EB, concrete MS/BD,
parameter-uniform, stochastic, and validated-numerical obligations.

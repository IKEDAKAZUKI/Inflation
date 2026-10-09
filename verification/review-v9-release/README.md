# Review-v9 frozen-source verification

Verified source commit: `366ecebde7f705f918edb45d17c19a8e7dd82492`.
Verification completed at `2026-09-15T04:00:11.163874+00:00`.

All ten checks have exit code zero. RESULT.json records `passed: true` and
`source_unchanged: true`. All 105 fingerprinted inputs were
compared with both the working files and the exact committed Git blobs.

The full library build reaches 79 modules. The fixed axiom audit checks
330 declarations, allowing only propext, Classical.choice and Quot.sound.
The ten axiom-guard and eight claim-guard tests pass. The registry tracks
92 claims and 179 canonical equation labels; these are not completion percentages.

Lean: `leanprover/lean4:v4.33.1`.
Mathlib commit: `0df444a360eaa60ab8c11dca51a86af692955474`.
The local build reuses the compiled dependency cache; it is not a clean-machine
or source-only dependency build. Complete command outputs are retained here.
The canonical manuscript and bibliography hashes are unchanged.

The publication commit adds evidence only. Its proof/configuration inputs
must match this frozen-source record. Earlier development failures are not
represented as this final release verification.

See ACCEPTANCE.md and FORMALIZATION_STATUS.md for the precise scope and remaining full-paper proof obligations. GitHub CI is recorded separately on the PR.

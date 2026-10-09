# v42 exact-source verification continuation

This note records a failed verification attempt rather than replacing it.
Read the final continuation receipt for the eventual release result.

## The preserved r2 failure

`../review-v42-final-local-r2/RESULT.json` has SHA-256
`266cd8b96ad168a04babad319c0946b85040569fc9fa51d3cd1b587b64e31f76`.
Its 22 fresh Lean compilation stages, six static checks, and full `lake build`
succeeded. The mandatory guard stage then stopped at
`test_success_atomically_replaces_output` in the unchanged
`scripts/test_checked_lean_guards.py`.

That test uses a controlled stand-in compiler, not the Lean theorem compiler.
The expected-success invocation returned 124 at its existing five-second
child-process deadline. This is a recorded orchestration-test failure; it is
not relabeled as a successful suite. The failure log and failed overall receipt
remain unchanged in the r2 directory.

The same original 12-test script was subsequently run unchanged and returned
exit code zero, with `Ran 12 tests in 2.972s` and `OK`. The captured log is
`unchanged_checked_lean_guard_recheck.log`. This diagnostic recheck alone is
NOT the release verification.

## Required continuation checks

`continue_verification.py` first requires the complete source inventory and
tracked dependency state to equal r2. It independently checks all 22 successful
per-module compiler receipts, their before/after source hashes, compiler-log
hashes, successful exits and verified-output flags. Those compiler executions
are explicitly attributed to r2, not described as newly executed by r3.

The continuation then executes all six static checks again, a full `lake build`,
ALL 47 unchanged guard suites, complete audit preparation, the complete Lean
axiom audit and its full fixed-target validator. No suite, assertion, timeout,
proof source, dependency pin or workflow is weakened or removed.

The r3 receipt records 22 reused successful fresh-compilation stages and
11 newly executed verification stages. It preserves the failed antecedent's
path and hash, each compiler-evidence path and hash, and this continuation
script's own hash. Source/dependency identity is checked again after execution.
Only a successful complete `../review-v42-final-local-r3/RESULT.json`, followed
by matching-head hosted CI, can establish the release verification result.

The repository's original `scripts/verify_v42_local.py` remains unchanged and
can still reproduce the ordinary complete verification on a fresh output path.
Neither the original r1 receipt nor the failed r2 receipt is overwritten.

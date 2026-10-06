# Preserved r3 scanner-test timeout and r4 continuation

The r3 continuation passed all six static checks, full lake build, and all
47 guard suites (2,019 executions). Audit preparation runs several guards
again. During that repeated pass, `test_reject_escape_in_source_08` in the
unchanged `test_proof_escape_scan_guards.py` raised `TimeoutExpired` for the
scanner subprocess at its unchanged ten-second limit. Its entire failed r3
receipt and logs are preserved; r3 is not represented as a successful release.

The same original 29-test scanner suite subsequently passed without modification
in 1.360 seconds. Its captured output is `unchanged_proof_escape_guard_recheck.log`.
The timeout's underlying scheduling cause has not been established. The r4
verification command uses `caffeinate -i -s` only for its process lifetime to
prevent idle system sleep. No test deadline or assertion is changed.

The r4 continuation verifies both failed antecedents, retains the source-identical
22 successful fresh compilations from r2, and executes all six static checks,
full build, all 47 guards, full audit preparation, Lean audit, and complete audit
validator again. The final r4 receipt, not this note or a diagnostic recheck,
determines success. The r3 failure SHA-256 is
`a6f399a7ad368aa6fc888aafc684e94f913ba9432f1df68325af2ab461c456cb`.

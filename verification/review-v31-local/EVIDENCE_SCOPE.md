# Evidence scope

RESULT.json and the fresh_* / new_target_kernel_audit logs are the final v31
local run. All 13 new modules were freshly compiled in import order; all 103 new
targets passed the fixed allowlist audit. All 424 source inputs were unchanged.
The dependencies were already built, pinned and verified; this is NOT a fresh
full-library build or an all-2180-target local audit. The full combined audit is
configured and static-tested, but it was not executed in this session.

The historical-v30-CI40-audit.zip is the ORIGINAL artifact 10929806724 from
run 36313123574, on exact head f8bb918278488844a56c6ec4cca491b6026ce058. Its SHA256 is
5f6dff1c5ccd40224a483a953c9fc7c696181bbbff5f6d18939fa8644d2f799a.
It was validated with the unchanged v30 validator for 2077 targets; that prior
success is not represented as v31 hosted CI. The review-v20 finite-algebra log
contains 66 exact finite checks, not infinite-dimensional analytical proofs.

Development attempts (including corrected compiler errors and a memory-pressure
cancellation of an initial parallel import) are kept separately in the delivery's
development_logs.tar.gz. They are not used in the successful final run receipt.
No new Actions request, remote push, merge, or visibility change occurred.

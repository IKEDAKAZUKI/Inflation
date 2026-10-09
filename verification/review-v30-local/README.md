# Local verification evidence

RESULT.json and SUMMARY.json distinguish the fresh new-module/kernel checks
from the separately recorded full hosted integration. The fixed new 106
axiom targets passed; the old 1,971-target local audit was not rerun.

raw-evidence.tar.gz contains the 15 raw local audit source/log files not
published loose in this directory. Together with the six loose receipt and
provenance files, these are all 21 original local evidence files covered
by SUMMARY.json. Extract the archive into a separate directory to inspect
new_target_kernel_audit.log, NewTargetAudit.lean and all static-test logs.
Every original log byte and line wrap is retained and SHA256-checked.

Archive SHA256: `8e69529009852df422030ec4bb74e16bffe1610d5f3d184bbab0edd836255938`

Verify committed source provenance without re-running Lean:

```sh
python3 verification/review-v30-local/verify_snapshot.py HEAD
```

This losslessly reconstructs all 401 verification inputs from the hash-frozen
v29 receipt and the v30 delta. It does not substitute for kernel verification.
The complete targeted check was rerun after the final README correction.

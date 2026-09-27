#!/usr/bin/env python3
"""All old, v30 and v31 fixed targets/specs, mandatory, in one Lean load."""
from pathlib import Path
import subprocess, sys
from v31_audit import validate_sources
from check_v30_contracts import check as check_v30
from check_v31_contracts import check
check_v30(Path.cwd())
check(Path.cwd())
for test in ("test_v30_audit_guards.py", "test_v30_contract_guards.py", "test_v31_audit_guards.py", "test_v31_contract_guards.py"):
    subprocess.run([sys.executable, "scripts/"+test], check=True)
old, v30, new = validate_sources(Path.cwd())
parts = ["import Mukanov\n"]
for name in ["Main.lean", "GeneratedClaimAudit.lean", "AxiomAudit.lean", "AxiomAuditV30.lean", "AxiomAuditV31.lean"]:
    parts.append("\n".join(line for line in Path(name).read_text().splitlines()
                            if not line.startswith("import ")))
Path("GeneratedReleaseAudit.lean").write_text("\n\n".join(parts) + "\n")
print(f"Prepared one combined name/claim/axiom audit: {len(old)} old + {len(v30)} v30 + {len(new)} v31 targets")

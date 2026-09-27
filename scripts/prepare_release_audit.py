#!/usr/bin/env python3
"""All old and v30 fixed targets/specs, mandatory, in one Lean load."""
from pathlib import Path
import subprocess, sys
from v30_audit import validate_sources
from check_v30_contracts import check
check(Path.cwd())
for test in ("test_v30_audit_guards.py", "test_v30_contract_guards.py"):
    subprocess.run([sys.executable, "scripts/"+test], check=True)
old, new = validate_sources(Path.cwd())
parts = ["import Mukanov\n"]
for name in ["Main.lean", "GeneratedClaimAudit.lean", "AxiomAudit.lean", "AxiomAuditV30.lean"]:
    parts.append("\n".join(line for line in Path(name).read_text().splitlines()
                            if not line.startswith("import ")))
Path("GeneratedReleaseAudit.lean").write_text("\n\n".join(parts) + "\n")
print(f"Prepared one combined name/claim/axiom audit: {len(old)} old + {len(new)} v30 targets")

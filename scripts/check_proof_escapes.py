#!/usr/bin/env python3
"""Reject executable proof escapes; comments and explanatory text are ignored."""
from pathlib import Path
import re
from audit_common import lean_code
paths = sorted(Path("Mukanov").rglob("*.lean")) + [Path("Mukanov.lean"), Path("Main.lean"), Path("AxiomAudit.lean"), Path("AxiomAuditV30.lean"), Path("AxiomAuditV31.lean"), Path("AxiomAuditV32.lean"), Path("AxiomAuditV33.lean"), Path("AxiomAuditV34.lean"), Path("AxiomAuditV35.lean"), Path("AxiomAuditV36.lean")]
bad = []
for p in paths:
    code = lean_code(p.read_text())
    for m in re.finditer(r"(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)", code):
        bad.append(f"{p}:{code[:m.start()].count(chr(10))+1}: {m[0]}")
if bad: raise SystemExit("Forbidden proof escape:\n" + "\n".join(bad))
print(f"proof-escape audit OK: {len(paths)} Lean source files")

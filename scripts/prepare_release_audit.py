#!/usr/bin/env python3
"""Check names, independent compiled specs, and every axiom target in one Lean load."""
from pathlib import Path
import json
from check_axioms import validate_source
validate_source(Path("AxiomAudit.lean").read_text(),
                set(json.loads(Path("paper/AXIOM_TARGETS.json").read_text())))
parts = ["import Mukanov\n"]
for name in ["Main.lean", "GeneratedClaimAudit.lean", "AxiomAudit.lean"]:
    parts.append("\n".join(line for line in Path(name).read_text().splitlines()
                            if not line.startswith("import ")))
Path("GeneratedReleaseAudit.lean").write_text("\n\n".join(parts) + "\n")
print("Prepared combined name/claim/axiom audit; PaperSpec is in the library import closure")

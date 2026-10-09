#!/usr/bin/env python3
"""Run the unchanged complete old scanner, plus the required new audit source."""
from pathlib import Path
import re,subprocess,sys
from audit_common import lean_code

def check_extra(root: Path) -> int:
    p=root/'AxiomAuditV37.lean'
    if not p.is_file():raise ValueError('Required v37 audit source is missing')
    code=lean_code(p.read_text())
    m=re.search(r"(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)",code)
    if m:raise ValueError('Forbidden executable proof escape in '+p.name+': '+m[0])
    return 1

def main() -> int:
    root=Path.cwd()
    subprocess.run([sys.executable,'scripts/check_proof_escapes.py'],cwd=root,check=True)
    print('Additive v37 proof-escape scan OK:',check_extra(root),'required audit source')
    return 0
if __name__=='__main__':raise SystemExit(main())

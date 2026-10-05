#!/usr/bin/env python3
"""Add the required v39 audit root to the unchanged earlier complete scanner."""
from pathlib import Path
import re,subprocess,sys
from audit_common import lean_code

def check_extra(root: Path) -> int:
    p=root/'AxiomAuditV39.lean'
    if not p.is_file():
        raise ValueError('Required v39 audit source is missing')
    code=lean_code(p.read_text())
    m=re.search(r"(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)",code)
    if m:
        raise ValueError('Forbidden executable proof escape in '+p.name+': '+m[0])
    return 1

if __name__=='__main__':
    subprocess.run([sys.executable,'scripts/check_v38_proof_escapes.py'],check=True)
    print('Additive v39 proof-escape scan OK:',check_extra(Path.cwd()),'required audit source')

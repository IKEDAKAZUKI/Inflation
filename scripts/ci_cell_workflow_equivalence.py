#!/usr/bin/env python3
"""A single opt-in full certificate replay with every protected check retained."""
from pathlib import Path
import hashlib,json
PARENT_WORKFLOW_SHA='84ba221a8bc637758ff40e067b50c3abe8f7a5031e4351f90532ebdda59e6a90'
LABEL='lean-cell-certificate'

def render(original: str) -> str:
    if hashlib.sha256(original.encode()).hexdigest()!=PARENT_WORKFLOW_SHA:
        raise ValueError('Protected v45 disk-safe workflow changed')
    replacements=[('name: Lean verification (disk-safe)\n','name: Lean finite-cell certificate\n'),
        ("github.event.label.name == 'lean-disk-safe'", "github.event.label.name == 'lean-cell-certificate'"),
        ('timeout-minutes: 30','timeout-minutes: 90'),
        ('python3 scripts/check_v45_contracts.py','python3 scripts/check_v46_contracts.py')]
    text=original
    for old,new in replacements:
        if text.count(old)!=1:raise ValueError('Expected exactly one preserved workflow anchor: '+old)
        text=text.replace(old,new,1)
    return text

def check(root: Path) -> dict:
    parent=root/'.github/workflows/lean-disk-safe.yml'
    child=root/'.github/workflows/lean-cell-certificate.yml'
    if not child.is_file() or child.is_symlink() or child.read_text()!=render(parent.read_text()):
        raise ValueError('The full finite-cell replay must retain every earlier proof check')
    return {'parent_workflow_byte_preserved':True,'all_previous_checks_retained':True,
        'activation_label':LABEL,'automatic_push_runs':False,'one_job':True,
        'timeout_minutes':90,'permission_scope':'contents: read','developer_machine_cleanup_allowed':False}

if __name__=='__main__':print(json.dumps(check(Path.cwd()),indent=2))

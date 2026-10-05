"""Explicit additive suite inventory preserves the unchanged v39 38-suite contract."""
from pathlib import Path
import json

def suites(root):
    d=json.loads((root/'paper/REVIEW_V40_GUARD_SUITES.json').read_text())
    old=sorted('scripts/'+p.name for p in (root/'scripts').glob('test_*guards.py'))
    extra=['scripts/test_v40_audit.py','scripts/test_v40_contracts.py','scripts/test_v40_original_scope.py']
    if len(old)!=38 or d['preserved']!=old or d['additional']!=extra or d['all']!=old+extra:
        raise ValueError('Every original guard and every new guard is mandatory')
    if len(set(d['all']))!=41 or any(not (root/n).is_file() for n in d['all']):
        raise ValueError('Guard inventory is missing, duplicated or unresolved')
    return d['all']

def suite_args(root):
    return [item for name in suites(root) for item in ['--suite',name]]

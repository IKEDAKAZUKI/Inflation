from pathlib import Path
import json
from v44_guard_suites import suites as previous

def suites(root):
    old=previous(root)
    extra=['scripts/test_v45_audit.py', 'scripts/test_v45_contracts.py', 'scripts/test_v45_original_scope.py', 'scripts/test_ci_runner_disk.py']
    data=json.loads((root/'paper/REVIEW_V45_GUARD_SUITES.json').read_text())
    if len(old)!=53 or data['preserved']!=old or data['additional']!=extra or data['all']!=old+extra:
        raise ValueError('Every previous suite and all four additive suites are mandatory')
    if len(set(data['all']))!=57 or any(not (root/n).is_file() for n in data['all']):
        raise ValueError('A mandatory guard suite is missing or duplicated')
    return data['all']
def suite_args(root):return [v for n in suites(root) for v in ['--suite',n]]

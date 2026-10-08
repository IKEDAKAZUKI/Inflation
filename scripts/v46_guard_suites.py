from pathlib import Path
import json
from v45_guard_suites import suites as previous

def suites(root):
    old=previous(root)
    extra=['scripts/test_v46_audit.py', 'scripts/test_v46_contracts.py', 'scripts/test_v46_original_scope.py', 'scripts/test_v46_certificate_data.py']
    data=json.loads((root/'paper/REVIEW_V46_GUARD_SUITES.json').read_text())
    if len(old)!=57 or data['preserved']!=old or data['additional']!=extra or data['all']!=old+extra:
        raise ValueError('All prior suites and four additive certificate suites are mandatory')
    if len(set(data['all']))!=61 or any(not (root/n).is_file() for n in data['all']):raise ValueError('Incomplete guard inventory')
    return data['all']
def suite_args(root):return [v for n in suites(root) for v in ['--suite',n]]

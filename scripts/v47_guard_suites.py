from pathlib import Path
import json
from v46_guard_suites import suites as previous
EXTRA=['scripts/test_v47_audit.py', 'scripts/test_v47_contracts.py', 'scripts/test_v47_original_scope.py', 'scripts/test_v47_observation_data.py']
def suites(root):
    old=previous(root)
    data=json.loads((root/'paper/REVIEW_V47_GUARD_SUITES.json').read_text())
    if len(old)!=61 or data!={'preserved':old,'additional':EXTRA,'all':old+EXTRA}:
        raise ValueError('All earlier and all four new suites are required')
    if len(set(data['all']))!=65 or any(not (root/n).is_file() for n in data['all']):raise ValueError('Incomplete guard inventory')
    return data['all']
def suite_args(root):return [v for n in suites(root) for v in ['--suite',n]]

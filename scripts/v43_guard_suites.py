"""Preserve every previous suite and add exactly the three v43 suites."""
from pathlib import Path
import json
from v42_guard_suites import suites as previous

def suites(root):
    old=previous(root)
    extra=['scripts/test_v43_audit.py','scripts/test_v43_contracts.py','scripts/test_v43_original_scope.py']
    d=json.loads((root/'paper/REVIEW_V43_GUARD_SUITES.json').read_text())
    if len(old)!=47 or d['preserved']!=old or d['additional']!=extra or d['all']!=old+extra:
        raise ValueError('All 47 previous and all three new suites are mandatory')
    if len(set(d['all']))!=50 or any(not (root/n).is_file() for n in d['all']):
        raise ValueError('Missing, duplicate or unresolved guard suite')
    return d['all']

def suite_args(root):return [x for n in suites(root) for x in ['--suite',n]]

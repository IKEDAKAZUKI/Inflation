"""Preserve every previous suite and add exactly the three v44 suites."""
from pathlib import Path
import json
from v43_guard_suites import suites as previous

def suites(root):
    old=previous(root)
    extra=['scripts/test_v44_audit.py','scripts/test_v44_contracts.py','scripts/test_v44_original_scope.py']
    d=json.loads((root/'paper/REVIEW_V44_GUARD_SUITES.json').read_text())
    if len(old)!=50 or d['preserved']!=old or d['additional']!=extra or d['all']!=old+extra:
        raise ValueError('All 50 previous and all three new suites are mandatory')
    if len(set(d['all']))!=53 or any(not (root/n).is_file() for n in d['all']):
        raise ValueError('Missing, duplicate or unresolved guard suite')
    return d['all']

def suite_args(root):return [x for n in suites(root) for x in ['--suite',n]]

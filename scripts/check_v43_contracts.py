#!/usr/bin/env python3
"""Fixed v43 original-operator scope, with the entire v42 parent preserved."""
from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from v43_audit import validate_new_sources,validate_sources
from v43_original_scope import validate_literals
from v43_guard_suites import suites
from check_v43_proof_escapes import check_extra
FROZEN_SHA='19987062db151372451705fc78e4d593946a546a009e8833a62b5532f73254f0'
PARENT_SHA='9e5d9411f6ded456e1fd90204d2f9d62ec4d3e2a917121561453ce0774f22731'
COUNTS=(1971, 106, 103, 102, 103, 55, 41, 199, 90, 103, 233, 412, 102, 276, 351)

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_candidate(root):
    f=root/'paper/REVIEW_V43_FROZEN.json'
    if not f.is_file() or f.is_symlink() or sha(f)!=FROZEN_SHA:
        raise ValueError('Independently fixed v43 contract changed')
    for n,want in json.loads(f.read_text()).items():
        p=root/n
        if not p.is_file() or p.is_symlink() or sha(p)!=want:raise ValueError('Fixed v43 source changed: '+n)
    modules=json.loads((root/'paper/REVIEW_V43_MODULES.json').read_text())
    if len(modules)!=29 or len(set(modules))!=29:raise ValueError('All 29 new modules are required')
    rooted=lean_code((root/'Mukanov.lean').read_text())
    for n in modules:
        code=lean_code((root/n).read_text())
        if re.search(r'(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)',code):raise ValueError('Proof escape in '+n)
        if 'import '+n[:-5].replace('/','.') not in rooted:raise ValueError('Unrooted original-source module: '+n)
    literal=validate_literals(root)
    if literal!=46:raise ValueError('All 46 independent propositions are mandatory')
    names=validate_new_sources(root);check_extra(root)
    acc=json.loads((root/'paper/REVIEW_V43_ACCEPTANCE.json').read_text())
    for k in ['full_paper_complete','counts_are_paper_completion_percentages',
        'axiom_audit_is_independent_alternative_kernel_replay','output_moments_assumed','output_spectrum_assumed',
        'general_implementer_assumed','global_trace_class_PT_boundedness_assumed','rank_restriction_added',
        'spectral_gap_or_simple_frequency_assumed','subvacuum_signed_operator_treated_as_positive',
        'selected_pointwise_frame_continuity_claimed','Theorem2_state_limit_promoted_to_trace_norm','certified_paper_figures_claimed']:
        if acc[k] is not False:raise ValueError('Unsupported scope promotion or premise: '+k)
    for k in ['quantitative_log_negativity_formula_claimed','general_two_mode_implementer_claimed','operator_purity_formula_claimed','actual_reference_marginal_purity_formula_claimed']:
        if acc[k] is not True:raise ValueError('Verified original obligation removed: '+k)
    if any(v is not False for v in acc['remaining_original_obligations'].values()):raise ValueError('Remaining obligation promoted')
    if any(v is not True for v in acc['implemented_original_obligations'].values()):raise ValueError('Implemented obligation weakened')
    if acc['new_modules']!=29 or acc['independent_propositions']!=46 or tuple(acc['audit_counts'])!=COUNTS:raise ValueError('Scope inventory changed')
    return {'new_modules':29,'independent_propositions':literal,'new_targets':len(names),
        'preserved_targets':3896,'total_targets':sum(COUNTS),'full_paper_complete':False}

def check(root):
    from check_v42_contracts import check as previous
    previous(root)
    p=root/'paper/REVIEW_V43_PARENT_INPUTS.json'
    if sha(p)!=PARENT_SHA:raise ValueError('Protected v42 parent inventory changed')
    d=json.loads(p.read_text())
    if d['parent_commit']!='06931740cbb4e594e249d26fd3deb12cb36a8b2a':raise ValueError('Wrong v42 parent')
    for n,want in d['files'].items():
        p=root/n
        if not p.is_file() or p.is_symlink() or sha(p)!=want:raise ValueError('Protected v42 parent changed: '+n)
    result=check_candidate(root)
    if tuple(map(len,validate_sources(root)))!=COUNTS:raise ValueError('Fixed audit generation changed')
    if len(suites(root))!=50:raise ValueError('All 50 guard suites are mandatory')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ['AxiomAuditV43.lean','check_v43_contracts','validate_v43_sources(',
        'check_v43_proof_escapes.py','v43_suites(Path.cwd())']:
        if token not in release:raise ValueError('Required additive integration missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    for token in ['validate_v43_sources(','validate_v43_combined(','validate_v42_combined(']:
        if token not in checker:raise ValueError('Required complete audit validation missing: '+token)
    return result
if __name__=='__main__':print(json.dumps(check(Path.cwd()),indent=2))

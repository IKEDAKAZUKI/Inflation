#!/usr/bin/env python3
"""Require the original h_S scope and the byte-preserved v40 parent."""
from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from v41_audit import validate_new_sources,validate_sources
from v41_original_scope import validate_literals
from v41_guard_suites import suites
from check_v41_proof_escapes import check_extra
FROZEN_SHA='910820d76d6592b09eab7e1bcb63e38d229ecc378cb9239efc296a7d4d141d82'
PARENT_SHA='47dbf1dd26cd2648ff4bcfbbf95176d04d621f09fcd49f10f98737a701c9bf63'
COUNTS=(1971,106,103,102,103,55,41,199,90,103,233,412,102)

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_candidate(root):
    freeze=root/'paper/REVIEW_V41_FROZEN.json'
    if not freeze.is_file() or freeze.is_symlink() or sha(freeze)!=FROZEN_SHA:
        raise ValueError('The independently frozen v41 contract changed')
    for name,expected in json.loads(freeze.read_text()).items():
        p=root/name
        if not p.is_file() or p.is_symlink() or sha(p)!=expected:
            raise ValueError('Fixed v41 source missing or changed: '+name)
    modules=json.loads((root/'paper/REVIEW_V41_MODULES.json').read_text())
    if len(modules)!=8 or len(set(modules))!=8:raise ValueError('All eight new modules are mandatory')
    rooted=lean_code((root/'Mukanov.lean').read_text())
    for n in modules:
        code=lean_code((root/n).read_text())
        if re.search(r'(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)',code):
            raise ValueError('Forbidden executable proof escape: '+n)
        if 'import '+n[:-5].replace('/','.') not in rooted:
            raise ValueError('Original-source proof module not rooted: '+n)
    spec=lean_code((root/'Mukanov/Paper/ReviewV41Spec.lean').read_text())
    count=len(re.findall(r'^def Original\w+ : Prop :=',spec,re.M))
    if count!=18:raise ValueError('Every independently stated proposition is mandatory')
    literals=validate_literals(root);names=validate_new_sources(root);check_extra(root)
    acc=json.loads((root/'paper/REVIEW_V41_ACCEPTANCE.json').read_text())
    for key in ['full_paper_complete','counts_are_paper_completion_percentages',
      'axiom_audit_is_independent_alternative_kernel_replay','zero_budget_probe_equivalence_claimed',
      'positive_uniform_log_negativity_margin_claimed','quantitative_log_negativity_formula_claimed',
      'singular_original_output_moments_assumed','diagonal_hamiltonian_assumed']:
        if acc[key] is not False:raise ValueError('Unsupported promotion or assumption: '+key)
    if any(v is not False for v in acc['remaining_original_obligations'].values()):
        raise ValueError('Unproved original obligation promoted')
    if any(v is not True for v in acc['implemented_original_obligations'].values()):
        raise ValueError('Fixed implemented obligation changed')
    if acc['new_modules']!=8 or acc['independent_propositions']!=18 or tuple(acc['audit_counts'])!=COUNTS:
        raise ValueError('Required mathematical scope changed')
    if 'finite total two-mode Fock-energy domain' not in acc['domain_scope']:
        raise ValueError('The proved energy domain must remain explicit')
    return {'new_modules':8,'independent_propositions':count,'new_targets':len(names),
      'preserved_targets':3518,'total_targets':3620,'literal_contracts':literals,'full_paper_complete':False}

def check(root):
    from check_v40_contracts import check as previous
    previous(root)
    p=root/'paper/REVIEW_V41_PARENT_INPUTS.json'
    if sha(p)!=PARENT_SHA:raise ValueError('Protected v40 parent inventory changed')
    d=json.loads(p.read_text())
    if d['parent_commit']!='7ab919627ecc906faa348ef5ea5414408bbd5869':raise ValueError('Wrong v40 parent')
    for n,expected in d['files'].items():
        p=root/n
        if not p.is_file() or p.is_symlink() or sha(p)!=expected:
            raise ValueError('Protected v40 parent changed: '+n)
    result=check_candidate(root)
    if tuple(map(len,validate_sources(root)))!=COUNTS:raise ValueError('Fixed audit generation changed')
    if len(suites(root))!=44:raise ValueError('All 44 guard suites are required')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ['AxiomAuditV41.lean','check_v41_contracts','validate_v41_sources(',
       'check_v41_proof_escapes.py','v41_suites(Path.cwd())']:
        if token not in release:raise ValueError('Required v41 integration missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    for token in ['validate_v41_sources(', 'validate_v41_combined(', 'validate_v40_combined(']:
        if token not in checker:raise ValueError('The full thirteenth audit generation must run')
    return result
if __name__=='__main__':print(json.dumps(check(Path.cwd()),indent=2))

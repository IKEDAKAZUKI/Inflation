#!/usr/bin/env python3
"""Require the original all-rank/signed/PT scope and byte-preserved v41 parent."""
from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from v42_audit import validate_new_sources,validate_sources
from v42_original_scope import validate_literals
from v42_guard_suites import suites
from check_v42_proof_escapes import check_extra
FROZEN_SHA='ef24c8edcbd84316d22015fedc3baa3c0344d271d25fda9cff528d78ede7fc73'
PARENT_SHA='5ef7d54bfd912e103e1d1977a03a2812022a0f640cf93f13483025005b1936ac'
COUNTS=(1971,106,103,102,103,55,41,199,90,103,233,412,102,276)

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_candidate(root):
    f=root/'paper/REVIEW_V42_FROZEN.json'
    if not f.is_file() or f.is_symlink() or sha(f)!=FROZEN_SHA:
        raise ValueError('The independently frozen v42 source contract changed')
    for n,expected in json.loads(f.read_text()).items():
        p=root/n
        if not p.is_file() or p.is_symlink() or sha(p)!=expected:
            raise ValueError('Fixed v42 source missing or changed: '+n)
    modules=json.loads((root/'paper/REVIEW_V42_MODULES.json').read_text())
    if len(modules)!=22 or len(set(modules))!=22:raise ValueError('All 22 new modules are mandatory')
    rooted=lean_code((root/'Mukanov.lean').read_text())
    for n in modules:
        code=lean_code((root/n).read_text())
        if re.search(r'(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)',code):
            raise ValueError('Executable proof escape in '+n)
        if 'import '+n[:-5].replace('/','.') not in rooted:
            raise ValueError('New original-source proof module is not rooted: '+n)
    paths=['Mukanov/Paper/ReviewV42Spec.lean','Mukanov/Paper/ReviewV42OperationalSpec.lean']
    count=sum(len(re.findall(r'^def Original\w+ : Prop :=',lean_code((root/p).read_text()),re.M)) for p in paths)
    if count!=33:raise ValueError('All 33 independent propositions are mandatory')
    literals=validate_literals(root);names=validate_new_sources(root);check_extra(root)
    acc=json.loads((root/'paper/REVIEW_V42_ACCEPTANCE.json').read_text())
    for k in ['full_paper_complete','counts_are_paper_completion_percentages',
      'axiom_audit_is_independent_alternative_kernel_replay','output_moments_assumed',
      'unbounded_output_moment_limit_assumed','global_trace_class_PT_boundedness_assumed',
      'subvacuum_signed_operator_treated_as_positive','rank_restriction_added',
      'quantitative_log_negativity_formula_claimed','general_two_mode_implementer_claimed',
      'literal_global_PVM_domain_equivalence_claimed']:
        if acc[k] is not False:raise ValueError('Unsupported scope promotion or assumption: '+k)
    if any(v is not False for v in acc['remaining_original_obligations'].values()):
        raise ValueError('A remaining original obligation was promoted without proof')
    if any(v is not True for v in acc['implemented_original_obligations'].values()):
        raise ValueError('Fixed implemented obligation changed')
    if acc['new_modules']!=22 or acc['independent_propositions']!=33 or tuple(acc['audit_counts'])!=COUNTS:
        raise ValueError('The complete fixed mathematical scope changed')
    if acc['external_review_mapping']['M3']['status']!='proved':raise ValueError('Original mixed-output moment law must be retained')
    if acc['external_review_mapping']['W2']['status']!='remaining_general_construction':
        raise ValueError('The explicit QND family is distinct from the general remaining implementer')
    if 'finite total two-mode Fock-energy domain' not in acc['domain_scope']:
        raise ValueError('The original input domain must remain explicit')
    return {'new_modules':22,'independent_propositions':count,'new_targets':len(names),
      'preserved_targets':3620,'total_targets':3896,'literal_contracts':literals,'full_paper_complete':False}

def check(root):
    from check_v41_contracts import check as previous
    previous(root)
    p=root/'paper/REVIEW_V42_PARENT_INPUTS.json'
    if sha(p)!=PARENT_SHA:raise ValueError('Protected v41 parent inventory changed')
    d=json.loads(p.read_text())
    if d['parent_commit']!='3d5b5782606b019e7c29561924447e884dee36fa':raise ValueError('Wrong v41 parent')
    for n,expected in d['files'].items():
        p=root/n
        if not p.is_file() or p.is_symlink() or sha(p)!=expected:
            raise ValueError('Protected v41 parent changed: '+n)
    result=check_candidate(root)
    if tuple(map(len,validate_sources(root)))!=COUNTS:raise ValueError('Fixed audit generation changed')
    if len(suites(root))!=47:raise ValueError('All 47 guard suites must be retained')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ['AxiomAuditV42.lean','check_v42_contracts','validate_v42_sources(',
      'check_v42_proof_escapes.py','v42_suites(Path.cwd())']:
        if token not in release:raise ValueError('Required v42 integration missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    for token in ['validate_v42_sources(', 'validate_v42_combined(', 'validate_v41_combined(']:
        if token not in checker:raise ValueError('The full fourteenth audit generation must run')
    return result
if __name__=='__main__':print(json.dumps(check(Path.cwd()),indent=2))

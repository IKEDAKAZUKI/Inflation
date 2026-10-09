#!/usr/bin/env python3
"""Mandatory original-source scope and byte-preserved v39 parent."""
from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from v40_audit import validate_new_sources,validate_sources
from v40_original_scope import validate_literals
from v40_guard_suites import suites
from check_v40_proof_escapes import check_extra
FROZEN_SHA='4bb0fe8971d3af1f20041302ce5816b21617966b91d56ef5e0c1cb60d962112e'
PARENT_SHA='64576855535bca66c44f9f80f6c86f0c214d1a83782e632c1f2ba6e0a36f126d'
COUNTS=(1971, 106, 103, 102, 103, 55, 41, 199, 90, 103, 233, 412)

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def check_candidate(root):
    freeze=root/'paper/REVIEW_V40_FROZEN.json'
    if not freeze.is_file() or freeze.is_symlink() or sha(freeze)!=FROZEN_SHA:
        raise ValueError('The independently frozen v40 contract changed')
    for name,expected in json.loads(freeze.read_text()).items():
        p=root/name
        if not p.is_file() or p.is_symlink() or sha(p)!=expected:
            raise ValueError('Fixed v40 source missing or changed: '+name)
    modules=json.loads((root/'paper/REVIEW_V40_MODULES.json').read_text())
    if len(modules)!=40 or len(set(modules))!=40:
        raise ValueError('All forty new Lean modules are mandatory')
    rooted=lean_code((root/'Mukanov.lean').read_text())
    for name in modules:
        code=lean_code((root/name).read_text())
        if re.search(r"(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)",code):
            raise ValueError('Forbidden proof escape in '+name)
        if 'import '+name[:-5].replace('/','.') not in rooted:
            raise ValueError('Original-source proof module is not rooted: '+name)
    specpaths=['Mukanov/Paper/ReviewV40Spec.lean','Mukanov/Paper/ReviewV40OperationalSpec.lean']
    n=sum(len(re.findall(r'^def Original\w+ : Prop :=',lean_code((root/p).read_text()),re.M)) for p in specpaths)
    if n!=41:raise ValueError('Independent original statements changed')
    literals=validate_literals(root)
    fixed=validate_new_sources(root)
    check_extra(root)
    acc=json.loads((root/'paper/REVIEW_V40_ACCEPTANCE.json').read_text())
    for flag in ['full_paper_complete','counts_are_paper_completion_percentages',
        'axiom_audit_is_independent_alternative_kernel_replay','bounded_L2_point_evaluation_assumed',
        'output_moment_limit_assumed','quantitative_log_negativity_formula_claimed']:
        if acc[flag] is not False:raise ValueError('Unsupported scope promotion: '+flag)
    if any(v is not False for v in acc['remaining_original_obligations'].values()):
        raise ValueError('An original remaining construction was promoted without proof')
    if any(v is not True for v in acc['implemented_original_obligations'].values()):
        raise ValueError('A fixed implemented obligation changed')
    if acc['external_review_mapping']['R8']['status']!='operator_zero_equivalence_proved_with_explicit_remaining_moment_scope':
        raise ValueError('Operator zero proof and original moment scope must be distinguished')
    return {'new_modules':40,'independent_propositions':n,'new_targets':len(fixed),
        'preserved_targets':3106,'total_targets':3518,'literal_contracts':literals,'full_paper_complete':False}

def check(root):
    from check_v39_contracts import check as previous
    previous(root)
    p=root/'paper/REVIEW_V40_PARENT_INPUTS.json'
    if sha(p)!=PARENT_SHA:raise ValueError('Protected parent inventory changed')
    parent=json.loads(p.read_text())
    if parent['parent_commit']!='157bdb92da6403919ddb57712b4d109399fca90d':raise ValueError('Wrong original parent')
    for name,expected in parent['files'].items():
        p=root/name
        if not p.is_file() or p.is_symlink() or sha(p)!=expected:
            raise ValueError('Protected parent file changed: '+name)
    result=check_candidate(root)
    if tuple(map(len,validate_sources(root)))!=COUNTS:
        raise ValueError('A fixed audit generation changed')
    if len(suites(root))!=41:raise ValueError('All 38 old and three new suites are required')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ['AxiomAuditV40.lean','check_v40_contracts','validate_v40_sources',
        'check_v40_proof_escapes.py','guard_report.py','suite_args(Path.cwd())']:
        if token not in release:raise ValueError('Required integration missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    for token in ['validate_v40_sources(', 'validate_v40_combined(']:
        if token not in checker:raise ValueError('The complete twelfth audit generation must run')
    return result

if __name__=='__main__':print(json.dumps(check(Path.cwd()),indent=2))

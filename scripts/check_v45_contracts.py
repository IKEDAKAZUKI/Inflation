from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from v45_audit import validate_new_sources,validate_sources
from v45_guard_suites import suites
from v45_original_scope import validate_literals
from check_v45_proof_escapes import check_extra
from ci_workflow_equivalence import check as check_workflow
FROZEN_SHA='65ed177b5133a573a11e176db63ab81e1784834286d42b5b145e8e27cbed5f99'
PARENT_SHA='84c030f4abf303f53931046b60841e68788851b00907c41e782ca0691f4ed787'
COUNTS=(1971, 106, 103, 102, 103, 55, 41, 199, 90, 103, 233, 412, 102, 276, 351, 279, 36)
FALSE_FIELDS=['full_paper_complete', 'counts_are_paper_completion_percentages', 'alternative_kernel_replay_claimed', 'numerical_root_brackets_certified', 'numerical_late_negativity_certified', 'whole_interval_purity_sign_certified', 'global_strong_metaplectic_lift_claimed', 'integer_Hankel_continuation_claimed', 'original_geometry_completed', 'Theorem2_hypotheses_modified', 'physical_source_or_environment_changed', 'original_workflow_modified', 'proof_guards_removed', 'residual_envelope_assumed_without_statement', 'developer_machine_cleanup_allowed']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_candidate(root):
    p=root/'paper/REVIEW_V45_FROZEN.json'
    if not p.is_file() or p.is_symlink() or sha(p)!=FROZEN_SHA:
        raise ValueError('The independently fixed v45 source contract has changed')
    for name,want in json.loads(p.read_text()).items():
        f=root/name
        if not f.is_file() or f.is_symlink() or sha(f)!=want:raise ValueError('Fixed source changed: '+name)
    modules=json.loads((root/'paper/REVIEW_V45_MODULES.json').read_text())
    if len(modules)!=4 or len(set(modules))!=4:raise ValueError('Incomplete new proof scope')
    rooted=lean_code((root/'Mukanov.lean').read_text())
    for name in modules:
        code=lean_code((root/name).read_text())
        if re.search(r'(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)',code):raise ValueError('Proof escape')
        if 'import '+name[:-5].replace('/','.') not in rooted:raise ValueError('Unrooted module: '+name)
    literals=validate_literals(root)
    if literals!=10:raise ValueError('All ten original quantified propositions are required')
    names=validate_new_sources(root)
    check_extra(root)
    check_workflow(root)
    acc=json.loads((root/'paper/REVIEW_V45_ACCEPTANCE.json').read_text())
    for key in FALSE_FIELDS:
        if acc[key] is not False:raise ValueError('Unsupported premise or completion claim: '+key)
    if any(v is not True for v in acc['implemented_original_obligations'].values()):raise ValueError('Implemented scope removed')
    if any(v is not False for v in acc['remaining_original_obligations'].values()):raise ValueError('Remaining scope promoted')
    if acc['new_modules']!=4 or acc['independent_propositions']!=10 or tuple(acc['audit_counts'])!=COUNTS:
        raise ValueError('Validation inventory changed')
    return {'new_modules':4,'independent_propositions':literals,'new_targets':len(names),
        'preserved_targets':4526,'total_targets':sum(COUNTS),'full_paper_complete':False}
def check(root):
    from check_v44_contracts import check as previous
    previous(root)
    p=root/'paper/REVIEW_V45_PARENT_INPUTS.json'
    if sha(p)!=PARENT_SHA:raise ValueError('Protected parent inventory changed')
    data=json.loads(p.read_text())
    if data['parent_commit']!='b49296c9161088518c9af00c8c6d3face1cb29be':raise ValueError('Wrong parent')
    for name,want in data['files'].items():
        f=root/name
        if not f.is_file() or f.is_symlink() or sha(f)!=want:raise ValueError('Protected parent changed: '+name)
    result=check_candidate(root)
    if tuple(map(len,validate_sources(root)))!=COUNTS:raise ValueError('Missing fixed audit generation')
    if len(suites(root))!=57:raise ValueError('All 53 previous and four new test suites are mandatory')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ['AxiomAuditV45.lean','check_v45_contracts','validate_v45_sources(',
        'check_v45_proof_escapes.py','v45_suites(Path.cwd())']:
        if token not in release:raise ValueError('Required release check missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    for token in ['validate_v45_sources(','validate_v45_combined(','validate_v44_combined(']:
        if token not in checker:raise ValueError('Required audit validation missing: '+token)
    return result
if __name__=='__main__':print(json.dumps(check(Path.cwd()),indent=2))

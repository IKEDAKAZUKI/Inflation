from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from v44_audit import validate_new_sources,validate_sources
from v44_guard_suites import suites
from v44_original_scope import validate_literals
from check_v44_proof_escapes import check_extra
FROZEN_SHA='79f460c59decd4fca7f2d5a87d2dffccc71a8fc919a19c6096db9fb3ad18dffd'
PARENT_SHA='af5479ea61f1193ad695b55688cd1aff31afa347603d428258a7f01497b19e84'
COUNTS=(1971, 106, 103, 102, 103, 55, 41, 199, 90, 103, 233, 412, 102, 276, 351, 279)
FALSE_FIELDS=['full_paper_complete','counts_are_paper_completion_percentages',
    'alternative_kernel_replay_claimed','nonzero_resonant_tail_assumed',
    'unknown_fundamental_matrix_supplied','unknown_implementer_supplied',
    'output_moments_assumed','output_spectrum_assumed','rank_restriction_added',
    'numerical_roots_certified','whole_interval_purity_sign_certified','rounded_values_certified',
    'general_strong_metaplectic_lift_claimed','quadratic_Schrodinger_domain_claimed',
    'finite_support_squeezing_invariance_assumed','Theorem2_hypotheses_modified',
    'Theorem2_state_limit_promoted_to_trace_norm']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_candidate(root):
    p=root/'paper/REVIEW_V44_FROZEN.json'
    if not p.is_file() or p.is_symlink() or sha(p)!=FROZEN_SHA:raise ValueError('Fixed v44 source contract changed')
    for name,want in json.loads(p.read_text()).items():
        f=root/name
        if not f.is_file() or f.is_symlink() or sha(f)!=want:raise ValueError('Fixed source changed: '+name)
    modules=json.loads((root/'paper/REVIEW_V44_MODULES.json').read_text())
    if len(modules)!=14 or len(set(modules))!=14:raise ValueError('Incomplete new proof scope')
    rooted=lean_code((root/'Mukanov.lean').read_text())
    for name in modules:
        code=lean_code((root/name).read_text())
        if re.search(r'(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)',code):raise ValueError('Executable proof escape')
        if 'import '+name[:-5].replace('/','.') not in rooted:raise ValueError('Unrooted new module: '+name)
    literal=validate_literals(root)
    if literal!=83:raise ValueError('Independent original statements are missing')
    names=validate_new_sources(root)
    check_extra(root)
    acc=json.loads((root/'paper/REVIEW_V44_ACCEPTANCE.json').read_text())
    for key in FALSE_FIELDS:
        if acc[key] is not False:raise ValueError('Unsupported premise or scope promotion: '+key)
    if any(v is not True for v in acc['implemented_original_obligations'].values()):raise ValueError('Implemented scope removed')
    if any(v is not False for v in acc['remaining_original_obligations'].values()):raise ValueError('Remaining scope promoted')
    if acc['new_modules']!=14 or acc['independent_propositions']!=83 or tuple(acc['audit_counts'])!=COUNTS:
        raise ValueError('Fixed validation inventory changed')
    return {'new_modules':14,'independent_propositions':literal,'new_targets':len(names),
        'preserved_targets':4247,'total_targets':sum(COUNTS),'full_paper_complete':False}
def check(root):
    from check_v43_contracts import check as previous
    previous(root)
    p=root/'paper/REVIEW_V44_PARENT_INPUTS.json'
    if sha(p)!=PARENT_SHA:raise ValueError('Protected v43 parent inventory changed')
    data=json.loads(p.read_text())
    if data['parent_commit']!='addecbebaa13fd21abcde5e249ba36a22f383890':raise ValueError('Wrong parent commit')
    for name,want in data['files'].items():
        f=root/name
        if not f.is_file() or f.is_symlink() or sha(f)!=want:raise ValueError('Protected v43 source changed: '+name)
    result=check_candidate(root)
    if tuple(map(len,validate_sources(root)))!=COUNTS:raise ValueError('Mandatory fixed audit scope changed')
    if len(suites(root))!=53:raise ValueError('All previous 50 and three new suites are mandatory')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ['AxiomAuditV44.lean','check_v44_contracts','validate_v44_sources(',
        'check_v44_proof_escapes.py','v44_suites(Path.cwd())']:
        if token not in release:raise ValueError('Missing current release integration: '+token)
    return result
if __name__=='__main__':print(json.dumps(check(Path.cwd()),indent=2))

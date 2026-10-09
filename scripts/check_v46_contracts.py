from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from v46_audit import validate_new_sources,validate_sources
from v46_guard_suites import suites
from v46_original_scope import validate_literals
from check_v46_proof_escapes import check_extra
from finite_turn_certificate_data import check as check_data
from ci_cell_workflow_equivalence import check as check_workflow
FROZEN_SHA='68ab35940c326c30a784702ea5193b6ac5fe5bb245b96769e0603fb5acd64d86'
PARENT_SHA='18a0376be0fada9e199fdbdb8bea900e1066d8bffa367982b30f03816cc2eda1'
COUNTS=(1971, 106, 103, 102, 103, 55, 41, 199, 90, 103, 233, 412, 102, 276, 351, 279, 36, 1738)
FALSE_FIELDS=['full_paper_complete', 'counts_are_paper_completion_percentages', 'alternative_kernel_replay_claimed', 'all_other_roots_excluded', 'whole_interval_purity_monotonicity_certified', 'late_negativity_rounded_value_certified', 'all_figures_certified', 'strong_metaplectic_lift_completed', 'integer_Hankel_completed', 'covariant_geometry_completed', 'Theorem2_hypotheses_modified', 'original_physical_preparation_changed', 'proof_guards_removed', 'developer_machine_cleanup_allowed', 'external_floating_point_output_trusted_as_proof', 'partial_checks_are_full_paper_completion']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_candidate(root):
    manifest=root/'paper/REVIEW_V46_FROZEN.json'
    if not manifest.is_file() or manifest.is_symlink() or sha(manifest)!=FROZEN_SHA:raise ValueError('Fixed certificate contract changed')
    for n,h in json.loads(manifest.read_text()).items():
        p=root/n
        if not p.is_file() or p.is_symlink() or sha(p)!=h:raise ValueError('Fixed source changed: '+n)
    modules=json.loads((root/'paper/REVIEW_V46_MODULES.json').read_text())
    if len(modules)!=67 or len(set(modules))!=67:raise ValueError('Incomplete module inventory')
    rooted=lean_code((root/'Mukanov.lean').read_text())
    for n in modules:
        code=lean_code((root/n).read_text())
        if re.search(r'(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)',code):raise ValueError('Executable proof escape')
        if 'import '+n[:-5].replace('/','.') not in rooted:raise ValueError('Unrooted module: '+n)
    literals=validate_literals(root)
    if literals!=26:raise ValueError('Missing complete original-source proposition')
    names=validate_new_sources(root);check_extra(root)
    data=check_data(root);workflow=check_workflow(root)
    if data['cells']!=618 or data['batches']!=20:raise ValueError('Incomplete numeric certificate')
    acc=json.loads((root/'paper/REVIEW_V46_ACCEPTANCE.json').read_text())
    for k in FALSE_FIELDS:
        if acc[k] is not False:raise ValueError('Unsupported completion or scope promotion: '+k)
    if any(v is not True for v in acc['implemented_original_obligations'].values()):raise ValueError('Implemented scope weakened')
    if any(v is not False for v in acc['remaining_original_obligations'].values()):raise ValueError('Remaining scope silently promoted')
    if acc['new_modules']!=67 or acc['independent_propositions']!=26 or tuple(acc['audit_counts'])!=COUNTS:
        raise ValueError('Validation inventory changed')
    return {'new_modules':len(modules),'independent_propositions':literals,'new_targets':len(names),
        'preserved_targets':4562,'total_targets':sum(COUNTS),'cells':618,'data_batches':20,'full_paper_complete':False}
def check(root):
    from check_v45_contracts import check as previous
    previous(root)
    p=root/'paper/REVIEW_V46_PARENT_INPUTS.json'
    if sha(p)!=PARENT_SHA:raise ValueError('Protected parent inventory changed')
    d=json.loads(p.read_text())
    if d['parent_commit']!='cdc292ece18b3dd6aaba649eac96237e5d1651a3':raise ValueError('Wrong verified predecessor')
    for n,h in d['files'].items():
        p=root/n
        if not p.is_file() or p.is_symlink() or sha(p)!=h:raise ValueError('Protected predecessor file changed: '+n)
    result=check_candidate(root)
    if tuple(map(len,validate_sources(root)))!=COUNTS:raise ValueError('Missing complete audit generation')
    if len(suites(root))!=61:raise ValueError('All previous 57 and four new suites are mandatory')
    text=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ['AxiomAuditV46.lean','check_v46_contracts','validate_v46_sources(',
        'check_v46_proof_escapes.py','v46_suites(Path.cwd())']:
        if token not in text:raise ValueError('Required current release check missing: '+token)
    text=(root/'scripts/check_axioms.py').read_text()
    for token in ['validate_v46_sources(','validate_v46_combined(','validate_v45_combined(']:
        if token not in text:raise ValueError('Required complete audit validation missing: '+token)
    return result
if __name__=='__main__':print(json.dumps(check(Path.cwd()),indent=2))

from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from v47_audit import validate_new_sources,validate_sources
from v47_guard_suites import suites
from v47_original_scope import validate_literals
from check_v47_proof_escapes import check_extra
from integer_observation_data import check as check_data
from check_v47_manuscript import check as check_manuscript
FROZEN_SHA='af2aa999cb1e50758f54ff73518f185c71704de1a599c272de64cd629ef38c11'
PARENT_SHA='74a5b61f4252590afcac56a78be10ce1e7735e3178212c0e0ac77d46b2036844'
COUNTS=(1971, 106, 103, 102, 103, 55, 41, 199, 90, 103, 233, 412, 102, 276, 351, 279, 36, 1738, 670)
FALSE_FIELDS=['full_paper_complete', 'counts_are_paper_completion_percentages', 'alternative_kernel_replay_claimed', 'original_physical_preparation_changed', 'Theorem2_hypotheses_modified', 'proof_guards_removed', 'external_floating_point_output_trusted_as_proof', 'all_figures_certified', 'Hankel_integer_orders_completed', 'regular_metaplectic_lift_completed', 'covariant_action_geometry_completed', 'general_L1_envelope_completed', 'purity_antitone_from_initial_surface_claimed', 'roots_excluded_outside_observation_domain', 'matching_head_hosted_success_claimed', 'new_hosted_run_required_by_publication', 'developer_machine_cleanup_allowed']
MODULE_COUNT=45
PROPOSITION_COUNT=28
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_candidate(root):
    p=root/'paper/REVIEW_V47_FROZEN.json'
    if not p.is_file() or p.is_symlink() or sha(p)!=FROZEN_SHA:raise ValueError('Fixed current-source contract changed')
    for n,h in json.loads(p.read_text()).items():
        f=root/n
        if not f.is_file() or f.is_symlink() or sha(f)!=h:raise ValueError('Fixed source changed: '+n)
    modules=json.loads((root/'paper/REVIEW_V47_MODULES.json').read_text())
    if len(modules)!=MODULE_COUNT or len(set(modules))!=MODULE_COUNT:raise ValueError('Incomplete proof scope')
    rooted=lean_code((root/'Mukanov.lean').read_text())
    for n in modules:
        text=lean_code((root/n).read_text())
        if re.search(r'(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)',text):raise ValueError('Executable proof escape')
        if 'import '+n[:-5].replace('/','.') not in rooted:raise ValueError('Unrooted module: '+n)
    literal=validate_literals(root)
    if literal!=PROPOSITION_COUNT:raise ValueError('Missing full quantified proposition')
    names=validate_new_sources(root);check_extra(root)
    data=check_data(root);check_manuscript(root)
    if data['windows']!=149 or data['batches']!=25:raise ValueError('Incomplete observation interval')
    acc=json.loads((root/'paper/REVIEW_V47_ACCEPTANCE.json').read_text())
    for k in FALSE_FIELDS:
        if acc[k] is not False:raise ValueError('Unsupported premise, completion or CI claim: '+k)
    if any(v is not True for v in acc['implemented_original_obligations'].values()):raise ValueError('Implemented original scope weakened')
    if any(v is not False for v in acc['remaining_original_obligations'].values()):raise ValueError('Remaining scope promoted')
    if acc['new_modules']!=MODULE_COUNT or acc['independent_propositions']!=PROPOSITION_COUNT or tuple(acc['audit_counts'])!=COUNTS:
        raise ValueError('Scope inventory changed')
    if acc['observation_domain']!='Icc (finiteN originalFiniteTurn.epsilon 20) 6':raise ValueError('Observation interval changed')
    return {'new_modules':MODULE_COUNT,'independent_propositions':literal,'new_targets':len(names),
        'preserved_targets':6300,'total_targets':sum(COUNTS),'windows':149,'full_paper_complete':False,'hosted_CI_success_claimed':False}
def check(root):
    from check_v46_contracts import check as previous
    previous(root)
    p=root/'paper/REVIEW_V47_PARENT_INPUTS.json'
    if sha(p)!=PARENT_SHA:raise ValueError('Protected v46 parent inventory changed')
    d=json.loads(p.read_text())
    if d['parent_commit']!='b4d9c967b7ec9c33d25ddd44ff5f3361438d4550':raise ValueError('Wrong current parent')
    for n,h in d['files'].items():
        f=root/n
        if not f.is_file() or f.is_symlink() or sha(f)!=h:raise ValueError('Protected parent changed: '+n)
    result=check_candidate(root)
    if tuple(map(len,validate_sources(root)))!=COUNTS:raise ValueError('Complete 19-generation audit required')
    if len(suites(root))!=65:raise ValueError('All 61 prior and four new suites required')
    t=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ['AxiomAuditV47.lean','check_v47_contracts','validate_v47_sources(',
        'check_v47_proof_escapes.py','v47_suites(Path.cwd())']:
        if token not in t:raise ValueError('Mandatory release check missing: '+token)
    t=(root/'scripts/check_axioms.py').read_text()
    for token in ['validate_v47_sources(','validate_v47_combined(','validate_v46_combined(']:
        if token not in t:raise ValueError('Mandatory audit parser missing: '+token)
    return result
if __name__=='__main__':print(json.dumps(check(Path.cwd()),indent=2))

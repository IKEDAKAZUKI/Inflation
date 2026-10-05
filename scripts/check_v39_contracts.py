#!/usr/bin/env python3
"""Fixed original-source v39 contracts and byte-preserved parent inputs."""
from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from v39_audit import validate_new_sources,validate_sources
from check_v39_proof_escapes import check_extra
FROZEN_SHA='87fad48ea2aedf05d8df3c42e349683aba0b13d84d7eb13e6581f8cc77be1e14'
PARENT_SHA='cde214f6481015d5c6d40b93d8a615274c69ff90d84ea564c5fca8c5fb5e4358'
COUNTS=(1971, 106, 103, 102, 103, 55, 41, 199, 90, 103, 233)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def check_candidate(root):
    frozen_path=root/'paper/REVIEW_V39_FROZEN.json'
    if sha(frozen_path)!=FROZEN_SHA:
        raise ValueError('The independently frozen v39 source contract changed')
    frozen=json.loads(frozen_path.read_text())
    for name,expected in frozen.items():
        p=root/name
        if not p.is_file() or p.is_symlink() or sha(p)!=expected:
            raise ValueError('Fixed v39 input changed or is missing: '+name)
    modules=json.loads((root/'paper/REVIEW_V39_MODULES.json').read_text())
    if len(modules)!=28 or len(set(modules))!=28:
        raise ValueError('All new proof modules are mandatory')
    rooted=lean_code((root/'Mukanov.lean').read_text())
    for name in modules:
        code=lean_code((root/name).read_text())
        if re.search(r"(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)",code):
            raise ValueError('Proof escape in '+name)
        if 'import '+name[:-5].replace('/','.') not in rooted:
            raise ValueError('New proof module is not rooted: '+name)
    fixed=validate_new_sources(root)
    spec=lean_code((root/'Mukanov/Paper/ReviewV39Spec.lean').read_text())
    if len(re.findall(r'^def Original\w+ : Prop :=',spec,re.M))!=21:
        raise ValueError('Independent original-source propositions changed')
    check_extra(root)
    acc=json.loads((root/'paper/REVIEW_V39_ACCEPTANCE.json').read_text())
    if acc['full_paper_complete'] is not False or acc['counts_are_paper_completion_percentages'] is not False:
        raise ValueError('Unsupported completion claim')
    if acc['axiom_audit_is_independent_alternative_kernel_replay'] is not False:
        raise ValueError('Unsupported replay claim')
    if any(v is not False for v in acc['remaining_original_obligations'].values()):
        raise ValueError('A remaining original obligation was promoted without proof')
    if any(v is not True for v in acc['implemented_original_obligations'].values()):
        raise ValueError('A fixed closed proof obligation changed')
    return {'new_modules':28,'independent_propositions':21,'new_targets':len(fixed),
        'preserved_targets':2873,'total_targets':3106,'full_paper_complete':False}

def check(root):
    from check_v38_contracts import check as previous
    previous(root)
    p=root/'paper/REVIEW_V39_PARENT_INPUTS.json'
    if sha(p)!=PARENT_SHA:raise ValueError('Protected parent inventory changed')
    parent=json.loads(p.read_text())
    if parent['parent_commit']!='32b164fed1d7c9bb64958a05674247f8af1cd5e1':raise ValueError('Wrong parent identity')
    for name,expected in parent['files'].items():
        p=root/name
        if not p.is_file() or p.is_symlink() or sha(p)!=expected:
            raise ValueError('Protected parent file changed: '+name)
    result=check_candidate(root)
    if tuple(map(len,validate_sources(root)))!=COUNTS:
        raise ValueError('A fixed audit generation changed')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ('AxiomAuditV39.lean','check_v39_contracts','validate_v39_sources','check_v39_proof_escapes.py','guard_report.py'):
        if token not in release:raise ValueError('Mandatory release check missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    for token in ('validate_v39_sources(', 'validate_v39_combined('):
        if token not in checker:raise ValueError('Eleventh audit generation is not mandatory')
    suites=list((root/'scripts').glob('test_*guards.py'))
    if len(suites)!=38:raise ValueError('All 36 previous and two new suites are required')
    return result

if __name__=='__main__':print(json.dumps(check(Path.cwd()),indent=2))

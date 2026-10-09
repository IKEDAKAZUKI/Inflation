#!/usr/bin/env python3
"""Fixed v38 source contracts and preservation of every protected v37 input."""
from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from v38_audit import validate_new_sources,validate_sources
from check_v38_proof_escapes import check_extra
FROZEN_SHA = 'b1953da32f1ff221859d8210a835f0ab2c09ce3cf83a775339b9442148e62536'
V37_RECEIPT='verification/review-v37-final-local/RESULT.json'
V37_RECEIPT_SHA='a60adb44c99fef6840d49b32b7e080c530f31560e1827aa330f0ad55365300b7'
ALLOWED_OLD_CHANGES={'Mukanov.lean','README.md','FORMALIZATION_STATUS.md',
    'scripts/check_axioms.py','scripts/prepare_release_audit.py'}

def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def check_candidate(root: Path) -> dict:
    frozen_path=root/'paper/REVIEW_V38_FROZEN.json'
    if sha(frozen_path)!=FROZEN_SHA:
        raise ValueError('The independently frozen v38 source contract changed')
    frozen=json.loads(frozen_path.read_text())
    for name,expected in frozen.items():
        p=root/name
        if not p.is_file() or p.is_symlink() or sha(p)!=expected:
            raise ValueError('Fixed v38 input changed or is missing: '+name)
    modules=json.loads((root/'paper/REVIEW_V38_MODULES.json').read_text())
    if len(modules)!=11 or len(set(modules))!=11:
        raise ValueError('Expected all eleven new modules')
    for name in modules:
        code=lean_code((root/name).read_text())
        if re.search(r"(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx)(?!\w)",code):
            raise ValueError('Proof escape in '+name)
    fixed=validate_new_sources(root)
    spec=lean_code((root/'Mukanov/Paper/ReviewV38Spec.lean').read_text())
    if len(re.findall(r'^def Original\w+ : Prop :=',spec,re.M))!=10:
        raise ValueError('The ten independent source propositions changed')
    if 'import Mukanov.Paper.ReviewV38Spec' not in lean_code((root/'Mukanov.lean').read_text()):
        raise ValueError('The new independent specification is not rooted')
    check_extra(root)
    acc=json.loads((root/'paper/REVIEW_V38_ACCEPTANCE.json').read_text())
    if acc['full_paper_complete'] is not False or acc['counts_are_paper_completion_percentages'] is not False:
        raise ValueError('Unsupported completion claim')
    if any(v is not False for v in acc['remaining_original_obligations'].values()):
        raise ValueError('A remaining original obligation was promoted without proof')
    return {'new_modules':11,'independent_propositions':10,'new_targets':len(fixed),
        'preserved_targets':2770,'total_targets':2873,'full_paper_complete':False}

def check(root: Path) -> dict:
    from check_v37_contracts import check as check_previous
    check_previous(root)
    receipt=root/V37_RECEIPT
    if sha(receipt)!=V37_RECEIPT_SHA:
        raise ValueError('Immutable v37 receipt changed')
    old=json.loads(receipt.read_text())['source_inputs']
    if len(old)!=577:
        raise ValueError('Protected v37 inventory count changed')
    for name,expected in old.items():
        if name not in ALLOWED_OLD_CHANGES and sha(root/name)!=expected:
            raise ValueError('Protected v37 source changed: '+name)
    result=check_candidate(root)
    if tuple(map(len,validate_sources(root)))!=(1971,106,103,102,103,55,41,199,90,103):
        raise ValueError('A fixed audit generation changed')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ('AxiomAuditV38.lean','check_v38_contracts','validate_v38_sources',
                  'check_v38_proof_escapes.py','guard_report.py'):
        if token not in release:
            raise ValueError('Mandatory release check missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    for token in ('validate_v38_sources(', 'validate_v38_combined('):
        if token not in checker:
            raise ValueError('Complete tenth audit generation is not mandatory')
    return result

if __name__=='__main__':
    print(json.dumps(check(Path.cwd()),indent=2))

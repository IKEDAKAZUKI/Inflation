#!/usr/bin/env python3
"""Additive v33 contracts; preserve all 441 v32 inputs except integration/docs.

These guards freeze statement scope, provenance, all old mathematics and
all audit generations. They are not substitutes for Lean elaboration.
"""
from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from check_v32_contracts import check as check_v32
from v33_audit import validate_sources,V33_BEGIN,V33_END

V32_RECEIPT_SHA = '75f3e156e430aa82b944b21c4da460c524fa588d8d99be022c6f397a5da396ab'
ALLOWED_OLD_CHANGES = {'Mukanov.lean','scripts/check_axioms.py',
    'scripts/prepare_release_audit.py','scripts/check_proof_escapes.py',
    'scripts/verify_release.py','README.md','FORMALIZATION_STATUS.md'}
MODULES = ['Mukanov/Bosonic/TMSVCoherentKernel.lean', 'Mukanov/Bosonic/TMSVGaussianIntegral.lean', 'Mukanov/Bosonic/TMSVCharacteristic.lean', 'Mukanov/Bosonic/CoherentUnitary.lean', 'Mukanov/Bosonic/JointDisplacement.lean', 'Mukanov/Bosonic/SqueezingAlgebra.lean', 'Mukanov/Bosonic/SqueezingUnitary.lean', 'Mukanov/Bosonic/SqueezingWeyl.lean', 'Mukanov/Bosonic/SqueezingChannel.lean', 'Mukanov/Paper/ReviewV33Spec.lean']
TARGET_COUNT = 103
FROZEN_PROPOSITIONS = {'OriginalTMSVCoherentIntegral': '5f9dbf153b796a059f46cc02014f386956d8bbd8673f84ec26a9e0cc33793371', 'OriginalTMSVClosedCharacteristic': 'a3e04bab631882eae33d90755b47f86419f2b65f2dc4f3b85fbba4b889eaaed1', 'OriginalTwoModeSqueezingImplementer': '547dab6f1ba94efddba281927675042f436234291c2e8602e32f0fc2db11ade4', 'OriginalSqueezingAllInputAction': '67cc5f664395a6a2987c855a0b5e4d54ac7c52a723ec6b26565083f63b28b19c', 'OriginalSourcePreparationEnergy': '8f660fa84e7d75ef98f17d322223bd76705c0b26d77282c13ff15281bd3e3678', 'OriginalVacuumAmplifierConstruction': '4f2ea7083ee9e824e5676e1c804857b96a3813352562734ec8008216c9f51df9', 'OriginalAmplifierSourceJointLaw': '527fa9d7867df04a96d76f330009e8ded5b88f35c80acd005d0209c9980fb434'}

PENDING = ('general_gaussian_ms_qsi_realization',
    'general_same_output_covariance_without_premise',
    'normalized_measure_prepare_including_rank_one','general_eb_exact_zero_clock_equivalence',
    'quantitative_williamson_negativity','general_positive_energy_coordinates',
    'maximal_quadrature_generator_domain_identification','integer_hankel_continuation',
    'full_finite_turn_action_geometry_jets','original_ode_roots_interval_purity_numerical_figures',
    'full_paper_formalization')

def digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()

def declared_targets(root: Path) -> set[str]:
    result=set()
    for name in MODULES:
        ns=[]
        for line in lean_code((root/name).read_text()).splitlines():
            s=line.strip()
            if s.startswith('namespace '): ns.append(s.split()[1])
            elif s.startswith('end '):
                if not ns or s.split()[1]!=ns[-1]:
                    raise ValueError('Unexpected namespace close: '+name)
                ns.pop()
            else:
                m=re.match(r'(?:@\[.*?\]\s*)?(?:(?:noncomputable|private|protected)\s+)*(?:def|theorem|lemma|abbrev)\s+([\w]+)',s)
                if m:
                    target='.'.join(ns+[m[1]])
                    if target in result: raise ValueError('Duplicate declaration: '+target)
                    result.add(target)
    return result

def check(root: Path) -> dict:
    check_v32(root)
    raw=(root/'verification/review-v32-local/RESULT.json').read_bytes()
    if digest(raw)!=V32_RECEIPT_SHA: raise ValueError('Frozen v32 receipt changed')
    inputs=json.loads(raw)['source_inputs']
    if len(inputs)!=441: raise ValueError('V32 inventory is not the original 441 inputs')
    protected={p:h for p,h in inputs.items() if p not in ALLOWED_OLD_CHANGES}
    for p,h in protected.items():
        if digest((root/p).read_bytes())!=h:
            raise ValueError('Protected v32 input changed: '+p)
    if json.loads((root/'paper/REVIEW_V33_MODULES.json').read_text())!=MODULES:
        raise ValueError('V33 module set changed')
    old,v30,v31,v32,new=validate_sources(root)
    if (len(old),len(v30),len(v31),len(v32),len(new))!=(1971,106,103,102,TARGET_COUNT):
        raise ValueError('Fixed audit counts changed')
    if new!=declared_targets(root): raise ValueError('V33 declarations differ from fixed targets')
    canonical='import Mukanov\n\n#eval IO.println "'+V33_BEGIN+'"\n'
    canonical+=''.join('#print axioms '+n+'\n' for n in sorted(new))
    canonical+='#eval IO.println "'+V33_END+'"\n'
    if (root/'AxiomAuditV33.lean').read_text()!=canonical:
        raise ValueError('V33 audit is not the fixed print-axioms program')
    spec=(root/'Mukanov/Paper/ReviewV33Spec.lean').read_text()
    props={m[1]:digest(re.sub(r'\s+',' ',lean_code(m[2])).strip().encode())
        for m in re.finditer(r'def (Original\w+) : Prop :=(.*?)\ntheorem ',spec,re.S)}
    if props!=FROZEN_PROPOSITIONS:
        raise ValueError('V33 independent proposition changed or weakened')
    if 'import Mukanov.Paper.ReviewV33Spec' not in lean_code((root/'Mukanov.lean').read_text()):
        raise ValueError('V33 specification is not rooted')
    acc=json.loads((root/'paper/REVIEW_V33_ACCEPTANCE.json').read_text())
    if any(acc.get('completed',{}).get(n) is not False for n in PENDING):
        raise ValueError('Unfinished original-paper obligation marked complete')
    if acc.get('full_paper_complete') is not False:
        raise ValueError('Full-paper completion is unsupported')
    if acc.get('gaussian_implementer_existence')!='explicit_two_mode_squeezer_only':
        raise ValueError('The explicit squeezing family does not establish general Gaussian realization')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ('AxiomAuditV33.lean','check_v33_contracts','validate_v33_sources',
                  'test_v33_audit_guards.py','test_v33_contract_guards.py'):
        if token not in release: raise ValueError('Mandatory v33 release gate missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    if 'validate_v33_combined(' not in checker or 'validate_v33_sources(' not in checker:
        raise ValueError('Mandatory five-generation audit is missing')
    if 'AxiomAuditV33.lean' not in (root/'scripts/check_proof_escapes.py').read_text():
        raise ValueError('V33 proof-escape check missing')
    return {'legacy_targets':len(old),'v30_targets':len(v30),'v31_targets':len(v31),'v32_targets':len(v32),
            'v33_targets':len(new),'total_targets':len(old|v30|v31|v32|new),
            'protected_v32_inputs':len(protected),'independent_propositions':len(props),
            'full_paper_complete':False,'gaussian_implementer_existence':'explicit_two_mode_squeezer_only'}

if __name__=='__main__': print(json.dumps(check(Path.cwd()),indent=2))

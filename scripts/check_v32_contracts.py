#!/usr/bin/env python3
"""Additive v32 contracts; preserve all 424 v31 inputs except integration/docs.

These guards freeze statement scope, provenance, all old mathematics and
all audit generations. They are not substitutes for Lean elaboration.
"""
from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from check_v31_contracts import check as check_v31
from v32_audit import validate_sources,V32_BEGIN,V32_END

V31_RECEIPT_SHA = 'af0d039f11d8dd8a9bc51c5396c414c2b3fcc9af60c7ee690f6ca4a2806549d1'
ALLOWED_OLD_CHANGES = {'Mukanov.lean','scripts/check_axioms.py',
    'scripts/prepare_release_audit.py','scripts/check_proof_escapes.py',
    'scripts/verify_release.py','README.md','FORMALIZATION_STATUS.md'}
MODULES = ['Mukanov/Bosonic/FockReindex.lean', 'Mukanov/Bosonic/TensorObservables.lean', 'Mukanov/Bosonic/JointCharacteristic.lean', 'Mukanov/Bosonic/IsometryChannels.lean', 'Mukanov/Bosonic/DensityPreparation.lean', 'Mukanov/Bosonic/PreparedDilation.lean', 'Mukanov/Paper/ReviewV32Spec.lean']
TARGET_COUNT = 102
FROZEN_PROPOSITIONS = {'OriginalJointWeylInjectivity': 'b303dc825f35c09ec31a10fd1eb5db99e6c24f13b93550d7419e6203f5c39fb0', 'OriginalJointStrongIntegralPairing': 'ccebfc0a709e49561d80d00b2f172d718e139310474059a8e615e401287ed281', 'OriginalJointChannelLaw': '29f8f89c0c4f2dc1b686d6a58ddff4c006540873bb4083eb5eec6c6c174a4072', 'OriginalIsometryAllReferenceChannel': '88133d712d63dcbb3e0ea859ccdee1a55b0ece64e2d4736a07a2e2a6893a3daf', 'OriginalMixedEnvironmentPreparation': 'ab623d618bdf1642e1cb560236081f8933a9c31e7ca5d75c7a5e53b7592fd6b4', 'OriginalRetainedEnvironmentDilation': '58f4b8214685292a8771f1d321bfebd554183e9d7401233eb5abb1565e417351', 'OriginalRetainedSourceTMSVJointLaw': '55a45eb3a5fb7be58e6e5710ccce78b1aae934db878604f3d418f36de1602942'}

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
    check_v31(root)
    raw=(root/'verification/review-v31-local/RESULT.json').read_bytes()
    if digest(raw)!=V31_RECEIPT_SHA: raise ValueError('Frozen v31 receipt changed')
    inputs=json.loads(raw)['source_inputs']
    if len(inputs)!=424: raise ValueError('V31 inventory is not the original 424 inputs')
    protected={p:h for p,h in inputs.items() if p not in ALLOWED_OLD_CHANGES}
    for p,h in protected.items():
        if digest((root/p).read_bytes())!=h:
            raise ValueError('Protected v31 input changed: '+p)
    if json.loads((root/'paper/REVIEW_V32_MODULES.json').read_text())!=MODULES:
        raise ValueError('V32 module set changed')
    old,v30,v31,new=validate_sources(root)
    if (len(old),len(v30),len(v31),len(new))!=(1971,106,103,TARGET_COUNT):
        raise ValueError('Fixed audit counts changed')
    if new!=declared_targets(root): raise ValueError('V32 declarations differ from fixed targets')
    canonical='import Mukanov\n\n#eval IO.println "'+V32_BEGIN+'"\n'
    canonical+=''.join('#print axioms '+n+'\n' for n in sorted(new))
    canonical+='#eval IO.println "'+V32_END+'"\n'
    if (root/'AxiomAuditV32.lean').read_text()!=canonical:
        raise ValueError('V32 audit is not the fixed print-axioms program')
    spec=(root/'Mukanov/Paper/ReviewV32Spec.lean').read_text()
    props={m[1]:digest(re.sub(r'\s+',' ',lean_code(m[2])).strip().encode())
        for m in re.finditer(r'def (Original\w+) : Prop :=(.*?)\ntheorem ',spec,re.S)}
    if props!=FROZEN_PROPOSITIONS:
        raise ValueError('V32 independent proposition changed or weakened')
    if 'import Mukanov.Paper.ReviewV32Spec' not in lean_code((root/'Mukanov.lean').read_text()):
        raise ValueError('V32 specification is not rooted')
    acc=json.loads((root/'paper/REVIEW_V32_ACCEPTANCE.json').read_text())
    if any(acc.get('completed',{}).get(n) is not False for n in PENDING):
        raise ValueError('Unfinished original-paper obligation marked complete')
    if acc.get('full_paper_complete') is not False:
        raise ValueError('Full-paper completion is unsupported')
    if acc.get('gaussian_implementer_existence')!='not_constructed':
        raise ValueError('A supplied actual unitary is not Gaussian implementer existence')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ('AxiomAuditV32.lean','check_v32_contracts','validate_v32_sources',
                  'test_v32_audit_guards.py','test_v32_contract_guards.py'):
        if token not in release: raise ValueError('Mandatory v32 release gate missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    if 'validate_v32_combined(' not in checker or 'validate_v32_sources(' not in checker:
        raise ValueError('Mandatory four-generation audit is missing')
    if 'AxiomAuditV32.lean' not in (root/'scripts/check_proof_escapes.py').read_text():
        raise ValueError('V32 proof-escape check missing')
    return {'legacy_targets':len(old),'v30_targets':len(v30),'v31_targets':len(v31),
            'v32_targets':len(new),'total_targets':len(old|v30|v31|new),
            'protected_v31_inputs':len(protected),'independent_propositions':len(props),
            'full_paper_complete':False,'gaussian_implementer_existence':'not_constructed'}

if __name__=='__main__': print(json.dumps(check(Path.cwd()),indent=2))

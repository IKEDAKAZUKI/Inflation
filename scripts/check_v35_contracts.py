#!/usr/bin/env python3
"""Additive v35 contracts; preserve all 478 v34 inputs except integration/docs.

These guards freeze statement scope, provenance, all old mathematics and
all audit generations. They are not substitutes for Lean elaboration.
"""
from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from check_v34_contracts import check as check_v34
from v35_audit import validate_sources,V35_BEGIN,V35_END

V34_RECEIPT_SHA = 'd86de950d42108c0d798f01cdf0eeea714cfa2aae32f79a307bea64692a57ffe'
ALLOWED_OLD_CHANGES = {'Mukanov.lean','scripts/check_axioms.py',
    'scripts/prepare_release_audit.py','scripts/check_proof_escapes.py',
    'scripts/verify_release.py','README.md','FORMALIZATION_STATUS.md'}
MODULES = ['Mukanov/Bosonic/CommonQuadraturePairing.lean', 'Mukanov/Bosonic/JointWeylFlow.lean', 'Mukanov/Bosonic/WeylCommonDomain.lean', 'Mukanov/Bosonic/WeylGraphRecovery.lean', 'Mukanov/Bosonic/WeylAffineTransport.lean', 'Mukanov/Paper/ReviewV35Spec.lean']
TARGET_COUNT = 41
FROZEN_PROPOSITIONS = {'OriginalCommonDomainStrongDerivative': '42f3aef08ffb71eb7811fc4254dd63847e6b032e036f844adb7e0ea3402eb6f6', 'OriginalCoefficientGraphRecovery': '4862ba5856561b16f4c92daed3f03b2db35cbc0ac19848c002bd654533e34c01', 'OriginalUnitaryWeylGraphTransport': '82103397c4cef08ac1648db7cc5041d2e6ed05e8f08a9fb8f6ec4f9c1e40dc02', 'OriginalUnitaryWeylMixedMoments': '16725145ae2de02a49d189c8998db30ecc61f7a38177cf697224bb95174adef7'}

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
                m=re.match(r'(?:@\[.*?\]\s*)?(?:(?:noncomputable|private|protected)\s+)*(?:def|theorem|lemma|abbrev)\s+([\w.]+)',s)
                if m:
                    target='.'.join(ns+[m[1]])
                    if target in result: raise ValueError('Duplicate declaration: '+target)
                    result.add(target)
    return result

FROZEN_INFRASTRUCTURE = {'scripts/checked_lean.py': '3ff3f0181a591a28744b3aaf3a5227d1509d0b4c1b07c0a5fc84eda5281732d6', 'scripts/guard_report.py': '24a7d5ebe4f2578f33a258328f8a56ee5173d63a7a03fabf420b11ea80ec6f61', 'scripts/test_checked_lean_guards.py': '43d8c86205a62355b9ddd3e352b75cfce4b1c6a5d4f4fdbe3cb41ddd70ca7312', 'scripts/test_guard_report_guards.py': '78eae325980e6a249bd20d16992825458cdcd53df923e01dee3ded537a3d3563'}

def check(root: Path) -> dict:
    check_v34(root)
    for name, expected in FROZEN_INFRASTRUCTURE.items():
        if digest((root/name).read_bytes()) != expected:
            raise ValueError("Checked runner/counting program changed: "+name)
    raw=(root/'verification/review-v34-local/RESULT.json').read_bytes()
    if digest(raw)!=V34_RECEIPT_SHA: raise ValueError('Frozen v34 receipt changed')
    inputs=json.loads(raw)['source_inputs']
    if len(inputs)!=478: raise ValueError('V34 inventory is not the original 478 inputs')
    protected={p:h for p,h in inputs.items() if p not in ALLOWED_OLD_CHANGES}
    for p,h in protected.items():
        if digest((root/p).read_bytes())!=h:
            raise ValueError('Protected v34 input changed: '+p)
    if json.loads((root/'paper/REVIEW_V35_MODULES.json').read_text())!=MODULES:
        raise ValueError('V35 module set changed')
    old,v30,v31,v32,v33,v34,new=validate_sources(root)
    if (len(old),len(v30),len(v31),len(v32),len(v33),len(v34),len(new))!=(1971,106,103,102,103,55,TARGET_COUNT):
        raise ValueError('Fixed audit counts changed')
    if new!=declared_targets(root): raise ValueError('V35 declarations differ from fixed targets')
    canonical='import Mukanov\n\n#eval IO.println "'+V35_BEGIN+'"\n'
    canonical+=''.join('#print axioms '+n+'\n' for n in sorted(new))
    canonical+='#eval IO.println "'+V35_END+'"\n'
    if (root/'AxiomAuditV35.lean').read_text()!=canonical:
        raise ValueError('V35 audit is not the fixed print-axioms program')
    spec=(root/'Mukanov/Paper/ReviewV35Spec.lean').read_text()
    props={m[1]:digest(re.sub(r'\s+',' ',lean_code(m[2])).strip().encode())
        for m in re.finditer(r'def (Original\w+) : Prop :=(.*?)\ntheorem ',spec,re.S)}
    if props!=FROZEN_PROPOSITIONS:
        raise ValueError('V35 independent proposition changed or weakened')
    if 'import Mukanov.Paper.ReviewV35Spec' not in lean_code((root/'Mukanov.lean').read_text()):
        raise ValueError('V35 specification is not rooted')
    acc=json.loads((root/'paper/REVIEW_V35_ACCEPTANCE.json').read_text())
    if any(acc.get('completed',{}).get(n) is not False for n in PENDING):
        raise ValueError('Unfinished original-paper obligation marked complete')
    if acc.get('full_paper_complete') is not False:
        raise ValueError('Full-paper completion is unsupported')
    if acc.get('scope')!='weyl_common_domain_graph_transport':
        raise ValueError('General Gaussian realization is still a separate obligation')
    maintenance=root/'.github/workflows/v33-local-cache-once.yml'
    if digest(maintenance.read_bytes())!='dab0e429f974c763e44c15aabca8320239c1f9a8f4250428e359bd189926be75':
        raise ValueError('Remote maintenance workflow was changed')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ('AxiomAuditV35.lean','check_v35_contracts','validate_v35_sources',
                  'test_v35_audit_guards.py','test_v35_contract_guards.py',
                  'test_checked_lean_guards.py','test_guard_report_guards.py'):
        if token not in release: raise ValueError('Mandatory v35 release gate missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    if 'validate_v35_combined(' not in checker or 'validate_v35_sources(' not in checker:
        raise ValueError('Mandatory seven-generation audit is missing')
    if 'AxiomAuditV35.lean' not in (root/'scripts/check_proof_escapes.py').read_text():
        raise ValueError('V35 proof-escape check missing')
    return {'legacy_targets':len(old),'v30_targets':len(v30),'v31_targets':len(v31),'v32_targets':len(v32),
            'v33_targets':len(v33),'v34_targets':len(v34),'v35_targets':len(new),'total_targets':len(old|v30|v31|v32|v33|v34|new),
            'protected_v34_inputs':len(protected),'independent_propositions':len(props),
            'full_paper_complete':False,'scope':'weyl_common_domain_graph_transport'}

if __name__=='__main__': print(json.dumps(check(Path.cwd()),indent=2))

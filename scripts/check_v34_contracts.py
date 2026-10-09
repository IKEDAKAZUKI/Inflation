#!/usr/bin/env python3
"""Additive v34 contracts; preserve all 461 v33 inputs except integration/docs.

These guards freeze statement scope, provenance, all old mathematics and
all audit generations. They are not substitutes for Lean elaboration.
"""
from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from check_v33_contracts import check as check_v33
from v34_audit import validate_sources,V34_BEGIN,V34_END

V33_RECEIPT_SHA = '8b9d23a5e4ee066651d39e73331ebc62b3e2fb9280a5d708501858dcf7a3f9bd'
ALLOWED_OLD_CHANGES = {'Mukanov.lean','scripts/check_axioms.py',
    'scripts/prepare_release_audit.py','scripts/check_proof_escapes.py',
    'scripts/verify_release.py','README.md','FORMALIZATION_STATUS.md'}
MODULES = ['Mukanov/Bosonic/FiniteEnergyConverse.lean', 'Mukanov/Bosonic/UnitaryQuadratureTransport.lean', 'Mukanov/Bosonic/AffineCovarianceTransport.lean', 'Mukanov/Bosonic/PurificationEnergy.lean', 'Mukanov/Bosonic/PurificationCovariance.lean', 'Mukanov/Bosonic/SameSourceOutputMoments.lean', 'Mukanov/Paper/ReviewV34Spec.lean']
TARGET_COUNT = 55
FROZEN_PROPOSITIONS = {'OriginalEnergyCovarianceDomain': '8c36491046de00bac12d1f5630d991b24feb008ec433e7da5e46b13fd53c15d8', 'OriginalPurificationMoments': 'b95b61868d75828f1d2a67fac0a26e21ff62a7c70f6a1690e0fbc8a0242a9f17', 'OriginalAffineUnitaryMoments': '863fb5f7342a74111aa5d4251365014f992bacdcd3093707c4c11105a5db8aa5', 'OriginalSameSourceOutputMoments': '96abccc1f5d33847047346710c4785c1ca5782c617a1e28ceea0f10fd41070f3'}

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

def check(root: Path) -> dict:
    check_v33(root)
    raw=(root/'verification/review-v33-local/RESULT.json').read_bytes()
    if digest(raw)!=V33_RECEIPT_SHA: raise ValueError('Frozen v33 receipt changed')
    inputs=json.loads(raw)['source_inputs']
    if len(inputs)!=461: raise ValueError('V33 inventory is not the original 461 inputs')
    protected={p:h for p,h in inputs.items() if p not in ALLOWED_OLD_CHANGES}
    for p,h in protected.items():
        if digest((root/p).read_bytes())!=h:
            raise ValueError('Protected v33 input changed: '+p)
    if json.loads((root/'paper/REVIEW_V34_MODULES.json').read_text())!=MODULES:
        raise ValueError('V34 module set changed')
    old,v30,v31,v32,v33,new=validate_sources(root)
    if (len(old),len(v30),len(v31),len(v32),len(v33),len(new))!=(1971,106,103,102,103,TARGET_COUNT):
        raise ValueError('Fixed audit counts changed')
    if new!=declared_targets(root): raise ValueError('V34 declarations differ from fixed targets')
    canonical='import Mukanov\n\n#eval IO.println "'+V34_BEGIN+'"\n'
    canonical+=''.join('#print axioms '+n+'\n' for n in sorted(new))
    canonical+='#eval IO.println "'+V34_END+'"\n'
    if (root/'AxiomAuditV34.lean').read_text()!=canonical:
        raise ValueError('V34 audit is not the fixed print-axioms program')
    spec=(root/'Mukanov/Paper/ReviewV34Spec.lean').read_text()
    props={m[1]:digest(re.sub(r'\s+',' ',lean_code(m[2])).strip().encode())
        for m in re.finditer(r'def (Original\w+) : Prop :=(.*?)\ntheorem ',spec,re.S)}
    if props!=FROZEN_PROPOSITIONS:
        raise ValueError('V34 independent proposition changed or weakened')
    if 'import Mukanov.Paper.ReviewV34Spec' not in lean_code((root/'Mukanov.lean').read_text()):
        raise ValueError('V34 specification is not rooted')
    acc=json.loads((root/'paper/REVIEW_V34_ACCEPTANCE.json').read_text())
    if any(acc.get('completed',{}).get(n) is not False for n in PENDING):
        raise ValueError('Unfinished original-paper obligation marked complete')
    if acc.get('full_paper_complete') is not False:
        raise ValueError('Full-paper completion is unsupported')
    if acc.get('scope')!='actual_factor_and_affine_graph_bridges':
        raise ValueError('General Gaussian realization is still a separate obligation')
    maintenance=root/'.github/workflows/v33-local-cache-once.yml'
    if digest(maintenance.read_bytes())!='dab0e429f974c763e44c15aabca8320239c1f9a8f4250428e359bd189926be75':
        raise ValueError('Remote maintenance workflow was changed')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ('AxiomAuditV34.lean','check_v34_contracts','validate_v34_sources',
                  'test_v34_audit_guards.py','test_v34_contract_guards.py'):
        if token not in release: raise ValueError('Mandatory v34 release gate missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    if 'validate_v34_combined(' not in checker or 'validate_v34_sources(' not in checker:
        raise ValueError('Mandatory six-generation audit is missing')
    if 'AxiomAuditV34.lean' not in (root/'scripts/check_proof_escapes.py').read_text():
        raise ValueError('V34 proof-escape check missing')
    return {'legacy_targets':len(old),'v30_targets':len(v30),'v31_targets':len(v31),'v32_targets':len(v32),
            'v33_targets':len(v33),'v34_targets':len(new),'total_targets':len(old|v30|v31|v32|v33|new),
            'protected_v33_inputs':len(protected),'independent_propositions':len(props),
            'full_paper_complete':False,'scope':'actual_factor_and_affine_graph_bridges'}

if __name__=='__main__': print(json.dumps(check(Path.cwd()),indent=2))

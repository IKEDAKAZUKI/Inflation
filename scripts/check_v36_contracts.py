#!/usr/bin/env python3
"""Additive v36 contracts; preserve all 500 v35 inputs except integration/docs.

These guards freeze statement scope, provenance, all old mathematics and
all audit generations. They are not substitutes for Lean elaboration.
"""
from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
from check_v35_contracts import check as check_v35
from v36_audit import validate_sources,V36_BEGIN,V36_END

V35_RECEIPT_SHA = 'bd772a756d0c156c593a2c96fcec0554024b1d1bac451fd3929d7aa94008e505'
ALLOWED_OLD_CHANGES = {'Mukanov.lean','scripts/check_axioms.py',
    'scripts/prepare_release_audit.py','scripts/check_proof_escapes.py',
    'scripts/verify_release.py','README.md','FORMALIZATION_STATUS.md'}
MODULES = ['Mukanov/Bosonic/ColumnPurification.lean', 'Mukanov/Bosonic/PreparedKrausPurification.lean', 'Mukanov/Bosonic/OneModeMomentDomain.lean', 'Mukanov/Bosonic/PreparedFamilyGram.lean', 'Mukanov/Bosonic/SpectatorQuadratures.lean', 'Mukanov/Bosonic/PreparedOutputFactors.lean', 'Mukanov/Bosonic/PreparedOutputCovariance.lean', 'Mukanov/Bosonic/SqueezingGraph.lean', 'Mukanov/Bosonic/VacuumMomentDomain.lean', 'Mukanov/Bosonic/SpectralMomentEnergy.lean', 'Mukanov/Bosonic/AmplifierOutput.lean', 'Mukanov/Bosonic/RetainedEnvironmentMoments.lean', 'Mukanov/Bosonic/PreparedSourceBridge.lean', 'Mukanov/Bosonic/PreparedPurificationNormalization.lean', 'Mukanov/Bosonic/LossAmplifierParameters.lean', 'Mukanov/Bosonic/LossAmplifierChannel.lean', 'Mukanov/Gaussian/PositiveCanonicalization.lean', 'Mukanov/Bosonic/QSICanonicalCore.lean', 'Mukanov/Paper/ReviewV36Spec.lean']
TARGET_COUNT = 199
FROZEN_PROPOSITIONS = {'OriginalAllReferencePurification': '980809463a4f24a3bbbcc938a7053f66a6df843ec7b4165deedd8366887d018a', 'OriginalPreparedSourceMoments': 'a644f1876238d1a9503ad6096676eda238d6a48ead129f71ac514716a494297d', 'OriginalRetainedReferenceOutput': '6f078b1f7aeb095a9e335981c1d17377052bd2fa1e367a6b4938986cf6970941', 'OriginalAmplifierOutputMoments': '6e39490b6a092c5fc9b34199dffe8c157ac1587c937ffc77bba02039f6c50aa3', 'OriginalAmplifierExactEnergy': '0c639221e5dcbea9270f7ea6067ac8a604893c7b9b9c19d2574270c5048d7d2b', 'OriginalAmplifierEntanglement': 'ded6f6177f7e8a239ff9e64c66238891c9abf2a4bc97ab2224ab9f85586b31ee', 'OriginalPreparedWitness': '129489ff33cfb8e5cddaa8cf0d70933226f82c941a7f055261ff15f029060ffd', 'OriginalCanonicalAllInputLaw': 'cedecc8ed7a868a9e0666b34c9ae1e1eec26dddb173c03f97a840f61ae502e88', 'OriginalCanonicalReferenceComposition': '7ffa4048a2a66d4f3d285b38918476fba9610066cd62d3c52dadd140a3d44bbf', 'OriginalQSICanonicalCoreLaw': 'c9babbb10ad109a53d1a45d88727a9ccb0281733c8a4189d827f1b68fef69acf', 'OriginalQSICanonicalZero': '96df33c5ce94601212ff67d3c1ca3c6475dc6c40b36ea860a9e7ddaa97631ca9', 'OriginalQSICanonicalMatrices': '113c0bd7bd92c56250afa8e7133af158fda0c4115b3789fde19aea8fe80e4d80'}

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

FROZEN_INFRASTRUCTURE = {'scripts/checked_lean.py': '3ff3f0181a591a28744b3aaf3a5227d1509d0b4c1b07c0a5fc84eda5281732d6', 'scripts/guard_report.py': '24a7d5ebe4f2578f33a258328f8a56ee5173d63a7a03fabf420b11ea80ec6f61', 'scripts/test_checked_lean_guards.py': '43d8c86205a62355b9ddd3e352b75cfce4b1c6a5d4f4fdbe3cb41ddd70ca7312', 'scripts/test_guard_report_guards.py': '78eae325980e6a249bd20d16992825458cdcd53df923e01dee3ded537a3d3563', 'scripts/test_proof_escape_scan_guards.py': '55feacbaec9ac024cfa2a7583b12df3dea756eb6b6dd957d1a9029fdad9d081a'}

def check(root: Path) -> dict:
    check_v35(root)
    for name, expected in FROZEN_INFRASTRUCTURE.items():
        if digest((root/name).read_bytes()) != expected:
            raise ValueError("Checked runner/counting program changed: "+name)
    raw=(root/'verification/review-v35-local/RESULT.json').read_bytes()
    if digest(raw)!=V35_RECEIPT_SHA: raise ValueError('Frozen v35 receipt changed')
    inputs=json.loads(raw)['source_inputs']
    if len(inputs)!=500: raise ValueError('V35 inventory is not the original 500 inputs')
    protected={p:h for p,h in inputs.items() if p not in ALLOWED_OLD_CHANGES}
    for p,h in protected.items():
        if digest((root/p).read_bytes())!=h:
            raise ValueError('Protected v35 input changed: '+p)
    if json.loads((root/'paper/REVIEW_V36_MODULES.json').read_text())!=MODULES:
        raise ValueError('V36 module set changed')
    old,v30,v31,v32,v33,v34,v35,new=validate_sources(root)
    if (len(old),len(v30),len(v31),len(v32),len(v33),len(v34),len(v35),len(new))!=(1971,106,103,102,103,55,41,TARGET_COUNT):
        raise ValueError('Fixed audit counts changed')
    if new!=declared_targets(root): raise ValueError('V36 declarations differ from fixed targets')
    canonical='import Mukanov\n\n#eval IO.println "'+V36_BEGIN+'"\n'
    canonical+=''.join('#print axioms '+n+'\n' for n in sorted(new))
    canonical+='#eval IO.println "'+V36_END+'"\n'
    if (root/'AxiomAuditV36.lean').read_text()!=canonical:
        raise ValueError('V36 audit is not the fixed print-axioms program')
    spec=(root/'Mukanov/Paper/ReviewV36Spec.lean').read_text()
    props={m[1]:digest(re.sub(r'\s+',' ',lean_code(m[2])).strip().encode())
        for m in re.finditer(r'def (Original\w+) : Prop :=(.*?)\ntheorem ',spec,re.S)}
    if props!=FROZEN_PROPOSITIONS:
        raise ValueError('V36 independent proposition changed or weakened')
    if 'import Mukanov.Paper.ReviewV36Spec' not in lean_code((root/'Mukanov.lean').read_text()):
        raise ValueError('V36 specification is not rooted')
    acc=json.loads((root/'paper/REVIEW_V36_ACCEPTANCE.json').read_text())
    if any(acc.get('completed',{}).get(n) is not False for n in PENDING):
        raise ValueError('Unfinished original-paper obligation marked complete')
    if acc.get('audited_declarations') != TARGET_COUNT or acc.get('independent_propositions') != len(props):
        raise ValueError('Acceptance counts differ from the actual fixed targets and propositions')
    if acc.get('new_modules') != len(MODULES):
        raise ValueError('Acceptance module count differs from the source inventory')
    qsi_scope=acc.get('qsi_canonicalization_scope',{})
    for key in ('actual_gaussian_conjugating_Hilbert_unitaries_constructed',
                'original_anisotropic_QSI_channel_constructed','original_anisotropic_QSI_semigroup_proved'):
        if qsi_scope.get(key) is not False:
            raise ValueError('Matrix canonicalization was incorrectly promoted to original Hilbert dynamics: '+key)
    if acc.get('full_paper_complete') is not False:
        raise ValueError('Full-paper completion is unsupported')
    if acc.get('scope')!='same_reduced_output_moments_and_actual_amplifier':
        raise ValueError('General Gaussian realization is still a separate obligation')
    maintenance=root/'.github/workflows/v33-local-cache-once.yml'
    if digest(maintenance.read_bytes())!='dab0e429f974c763e44c15aabca8320239c1f9a8f4250428e359bd189926be75':
        raise ValueError('Remote maintenance workflow was changed')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ('AxiomAuditV36.lean','check_v36_contracts','validate_v36_sources',
                  'test_v36_audit_guards.py','test_v36_contract_guards.py',
                  'test_checked_lean_guards.py','test_guard_report_guards.py',
                  'test_proof_escape_scan_guards.py'):
        if token not in release: raise ValueError('Mandatory v36 release gate missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    if 'validate_v36_combined(' not in checker or 'validate_v36_sources(' not in checker:
        raise ValueError('Mandatory eight-generation audit is missing')
    if 'AxiomAuditV36.lean' not in (root/'scripts/check_proof_escapes.py').read_text():
        raise ValueError('V36 proof-escape check missing')
    return {'legacy_targets':len(old),'v30_targets':len(v30),'v31_targets':len(v31),'v32_targets':len(v32),
            'v33_targets':len(v33),'v34_targets':len(v34),'v35_targets':len(v35),'v36_targets':len(new),'total_targets':len(old|v30|v31|v32|v33|v34|v35|new),
            'protected_v35_inputs':len(protected),'independent_propositions':len(props),
            'full_paper_complete':False,'scope':'same_reduced_output_moments_and_actual_amplifier'}

if __name__=='__main__': print(json.dumps(check(Path.cwd()),indent=2))

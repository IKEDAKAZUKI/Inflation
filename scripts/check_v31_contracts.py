#!/usr/bin/env python3
"""Fail-closed additive review-v31 scope, legacy-preservation and audit guard.
The exact v30 receipt is independently frozen. The v29/v30 mathematics, paper,
preparation, dependency pins and production workflow stay byte-identical.
Only seven explicit integration/documentation files may change among the old
401 inputs. This guard does not convert static checks into proof completion.
"""
from pathlib import Path
import hashlib, json, re
from audit_common import lean_code
from check_v30_contracts import check as check_v30
from v31_audit import validate_sources, V31_BEGIN, V31_END

def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

V30_RECEIPT_SHA = '5e07d712cc07c02e7e9c5b89679b63386d611246ac0f0deb9e3e5393b8eab8be'
ALLOWED_OLD_CHANGES = {'Mukanov.lean', 'scripts/check_axioms.py',
    'scripts/prepare_release_audit.py', 'scripts/check_proof_escapes.py',
    'scripts/verify_release.py', 'README.md', 'FORMALIZATION_STATUS.md'}
MODULES = ['Mukanov/Bosonic/ChannelCharacteristicUniqueness.lean', 'Mukanov/Bosonic/CharacteristicUniqueness.lean', 'Mukanov/Bosonic/ComplexPlaneGaussian.lean', 'Mukanov/Bosonic/DisplacementGenerator.lean', 'Mukanov/Bosonic/ExponentialDerivative.lean', 'Mukanov/Bosonic/ExponentialLadder.lean', 'Mukanov/Bosonic/ExponentialProducts.lean', 'Mukanov/Bosonic/ExponentialQuadratures.lean', 'Mukanov/Bosonic/PureLossComposition.lean', 'Mukanov/Bosonic/TraceCharacteristicContinuity.lean', 'Mukanov/Bosonic/WeylGaussianIntegral.lean', 'Mukanov/Bosonic/WeylQuadratureCore.lean', 'Mukanov/Paper/ReviewV31Spec.lean']
FROZEN_PROPOSITIONS = {'OriginalStrongFockDerivative': 'cf632bfc1669071baacfbf0d9c3b660bb875de5adfea995e3f24dd2b7e318a22', 'OriginalQuadratureWeylTestFamily': 'a540862671c1b26abe5e43808004e41e296d7edebb032750bfa6399ec6a2303b', 'OriginalStrongWeylDyadReconstruction': '8135f4be3daf974282b7638edb0cd46133739df14115fb1582c734d882a8182d', 'OriginalAllInputCharacteristicReconstruction': '665bfff6493bd583c5d99c53c9c81799443683a2afe7617c9fdb87d7975bdbd2', 'OriginalAllInputCharacteristicUniqueness': '4642b76a0bbe09b1ca2dfd6f0a4b840939124aa0ac593cc61bade4cd579055e8', 'OriginalAllReferenceChannelUniqueness': '7743762fe508c20855e29163f34c97b9c0b6375f5401676fd4a5119c3fdf7d3b', 'OriginalSameKrausReferenceComposition': '6a555c5e40e0ae7f579fe05d97b75b74f7a7b7670e6be1712065d18bcbc62b17'}
TARGET_COUNT = 103
PENDING = ('maximal_quadrature_generator_domain_identification',
    'general_gaussian_ms_qsi_realization', 'general_same_output_covariance_without_premise',
    'normalized_measure_prepare_including_rank_one', 'general_eb_exact_zero_clock_equivalence',
    'quantitative_williamson_negativity', 'general_positive_energy_coordinates',
    'integer_hankel_continuation', 'full_finite_turn_action_geometry_jets',
    'original_ode_roots_interval_purity_numerical_figures', 'full_paper_formalization')

def baseline_inputs(root: Path) -> dict[str, str]:
    raw = (root/'verification/review-v30-local/RESULT.json').read_bytes()
    if digest(raw) != V30_RECEIPT_SHA:
        raise ValueError('Frozen v30 receipt changed')
    record = json.loads(raw)
    base = record['source_input_baseline']
    prior = (root/base['path']).read_bytes()
    if digest(prior) != base['sha256']:
        raise ValueError('Frozen v29 receipt changed')
    inputs = json.loads(prior)['source_inputs']
    for name in base['excluded_inputs']:
        del inputs[name]
    if inputs.keys() & record['source_input_delta'].keys():
        raise ValueError('Unexpected baseline override')
    inputs.update(record['source_input_delta'])
    canonical = json.dumps(inputs, sort_keys=True, separators=(',', ':')).encode()
    if len(inputs) != 401 or digest(canonical) != record['source_input_canonical_sha256']:
        raise ValueError('V30 source inventory was not reconstructed exactly')
    return inputs

def declared_targets(root: Path) -> set[str]:
    result = set()
    for name in MODULES:
        namespaces = []
        for line in lean_code((root/name).read_text(encoding='utf-8')).splitlines():
            s = line.strip()
            if s.startswith('namespace '):
                namespaces.append(s.split()[1])
            elif s.startswith('end '):
                if not namespaces or s.split()[1] != namespaces[-1]:
                    raise ValueError('Unexpected namespace close in ' + name)
                namespaces.pop()
            else:
                m = re.match(r'(?:@\[.*?\]\s*)?(?:(?:noncomputable|private|protected)\s+)*(def|theorem|lemma|abbrev)\s+([\w]+)', s)
                if m:
                    target = '.'.join(namespaces + [m[2]])
                    if target in result:
                        raise ValueError('Duplicate named declaration: ' + target)
                    result.add(target)
    return result

def check(root: Path) -> dict:
    legacy = check_v30(root)
    inputs = baseline_inputs(root)
    protected = {p:h for p,h in inputs.items() if p not in ALLOWED_OLD_CHANGES}
    for p,h in protected.items():
        if digest((root/p).read_bytes()) != h:
            raise ValueError('Protected v30 input changed: ' + p)
    if json.loads((root/'paper/REVIEW_V31_MODULES.json').read_text()) != MODULES:
        raise ValueError('V31 module set changed')
    old, v30, new = validate_sources(root)
    if (len(old),len(v30),len(new)) != (1971,106,TARGET_COUNT):
        raise ValueError('Fixed audit counts changed')
    if new != declared_targets(root):
        raise ValueError('V31 declarations differ from fixed audit targets')
    canonical = 'import Mukanov\n\n#eval IO.println "'+V31_BEGIN+'"\n'
    canonical += ''.join('#print axioms '+n+'\n' for n in sorted(new))
    canonical += '#eval IO.println "'+V31_END+'"\n'
    if (root/'AxiomAuditV31.lean').read_text() != canonical:
        raise ValueError('V31 audit is not the exact fixed print-axioms program')
    spec = (root/'Mukanov/Paper/ReviewV31Spec.lean').read_text()
    props = {m[1]:digest(re.sub(r'\s+',' ',lean_code(m[2])).strip().encode())
        for m in re.finditer(r'def (Original\w+) : Prop :=(.*?)\ntheorem ',spec,re.S)}
    if props != FROZEN_PROPOSITIONS:
        raise ValueError('V31 independent proposition changed or weakened')
    if 'import Mukanov.Paper.ReviewV31Spec' not in lean_code((root/'Mukanov.lean').read_text()):
        raise ValueError('V31 independent specification is not rooted')
    acc = json.loads((root/'paper/REVIEW_V31_ACCEPTANCE.json').read_text())
    if any(acc.get('completed',{}).get(name) is not False for name in PENDING):
        raise ValueError('Unfinished general/original-paper obligation marked complete')
    raw = (root/'scripts/prepare_release_audit.py').read_text()
    if not all(s in raw for s in ('AxiomAuditV31.lean','check_v31_contracts',
        'test_v31_audit_guards.py','test_v31_contract_guards.py')):
        raise ValueError('Mandatory v31 release gates missing')
    checker = (root/'scripts/check_axioms.py').read_text()
    if 'from v31_audit import validate_sources, validate_combined' not in checker:
        raise ValueError('Mandatory three-generation kernel audit is missing')
    return {'legacy_targets':len(old),'v30_targets':len(v30),'v31_targets':len(new),
        'total_targets':len(old)+len(v30)+len(new), 'protected_v30_inputs':len(protected),
        'independent_propositions':len(props),'new_modules':len(MODULES),
        'full_paper_complete':False}

if __name__ == '__main__':
    print(json.dumps(check(Path.cwd()),indent=2))

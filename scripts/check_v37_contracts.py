#!/usr/bin/env python3
"""Fixed v37 source contracts, preserving the complete v36 verification boundary.
Named targets and module paths are explicitly maintained. No declaration count
is used as a paper-completion percentage. Lean checks remain mandatory.
"""
from pathlib import Path
import hashlib, json, re
from audit_common import lean_code
from check_v36_contracts import check as check_v36
from v37_audit import validate_sources, V37_BEGIN, V37_END
from check_v37_proof_escapes import check_extra

V36_RECEIPT = 'verification/review-v36-verified-local/RESULT.json'
V36_RECEIPT_SHA = 'd277ea59b37cbe188375e15ec18e4cfbd80f6f7d4a3e153dcf71ec43c7ff2562'
ALLOWED_OLD_CHANGES = {'Mukanov.lean', 'README.md', 'FORMALIZATION_STATUS.md',
    'scripts/check_axioms.py', 'scripts/prepare_release_audit.py'}
COUNTS = (1971,106,103,102,103,55,41,199,90)
FROZEN = {
    'paper/REVIEW_V37_MODULES.json': '46b5c3cd4150b779a5d699a61f205b0a6585af04d1ea237a904744023c701b41',
    'paper/AXIOM_TARGETS_V37.json': 'c89d0b6f45b4ef5d31b706b91e05ee6df04285830b6ea38ad0123ba138adf8a8',
    'Mukanov/Paper/ReviewV37Spec.lean': '6705580b4b94ef18e6351df4380a5f0a359bf963055e2b40e3cca09b5b7f34d6',
    'Mukanov/Bosonic/HankelEnergyDiagnostic.lean': '8ae60d7f4e7ab0999b60633cfe5d8b8318857fe053108918282b13110e1adade',
    'Mukanov/Bosonic/QSIEnergyPreparation.lean': '4e1e072bb12471135c0bd7503552fe9a952887a73b0ddfcf3a46882967830efb',
    'Mukanov/Bosonic/QSIEnergyOutput.lean': 'f063b0a273709dc80fab11abc281b125e059c63ccac4dcb1428a4af8bd50e89a'
}
PENDING = (
    'general_MS_implementing_unitaries_and_reference_evolution',
    'general_MS_same_retained_environment_state_construction',
    'normalized_measure_prepare_including_nonzero_rank_one_X',
    'general_actual_Gaussian_EB_sufficiency',
    'general_EB_exact_zero_time_set_extended_clock_equivalence',
    'quantitative_Williamson_logarithmic_negativity',
    'general_positive_hS_energy_coordinates', 'maximal_individual_generator_domains',
    'integer_Hankel_continuation', 'full_finite_turn_action_geometry_jets',
    'original_ODE_roots_interval_purity_values_figures', 'full_paper_formalization'
)
BRIDGES = (
    'S1_actual_balanced_passive_unitary', 'S2_actual_squeezing_word',
    'S3_reducing_vacuum_and_unitary_compression', 'S4_actual_all_SL2_one_mode_implementer',
    'Q1_original_anisotropic_QSI_all_input_Weyl', 'Q2_original_QSI_zero_and_all_reference_semigroup',
    'M1_actual_mixed_SR_output_purification_and_moments', 'M2_same_QSI_TMSV_output_energy_and_covariance',
    'actual_QSI_CP_divisibility_and_log_PT_monotonicity', 'original_Hankel_benchmark_actual_channel',
    'original_Hankel_accuracy_with_actual_entanglement', 'original_patch_Hamiltonian_input_energy',
    'energy_aligned_Hankel_nonimplication'
)

def digest(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def check(root: Path) -> dict:
    check_v36(root)
    if digest(root/V36_RECEIPT) != V36_RECEIPT_SHA:
        raise ValueError('Immutable successful v36 receipt changed')
    old = json.loads((root/V36_RECEIPT).read_text())['source_inputs']
    if len(old) != 531:
        raise ValueError('Original v36 inventory count changed')
    for name, expected in old.items():
        if name not in ALLOWED_OLD_CHANGES and digest(root/name) != expected:
            raise ValueError('Protected v36 input changed: '+name)
    for name, expected in FROZEN.items():
        if digest(root/name) != expected:
            raise ValueError('Fixed v37 statement, energy convention or manifest changed: '+name)
    modules=json.loads((root/'paper/REVIEW_V37_MODULES.json').read_text())
    if len(modules)!=33 or len(set(modules))!=33 or any(not (root/m).is_file() for m in modules):
        raise ValueError('The fixed 33-module set is missing or duplicated')
    fixed=validate_sources(root)
    if tuple(map(len,fixed)) != COUNTS:
        raise ValueError('A fixed audit generation was reduced or changed')
    targets=json.loads((root/'paper/AXIOM_TARGETS_V37.json').read_text())
    expected='import Mukanov\n\n#eval IO.println "'+V37_BEGIN+'"\n'
    expected+=''.join('#print axioms '+name+'\n' for name in targets)
    expected+='#eval IO.println "'+V37_END+'"\n'
    if (root/'AxiomAuditV37.lean').read_text()!=expected:
        raise ValueError('The named v37 audit is not the exact fixed print-axioms program')
    spec=lean_code((root/'Mukanov/Paper/ReviewV37Spec.lean').read_text())
    if len(re.findall(r'^def Original\w+ : Prop :=',spec,re.M))!=14:
        raise ValueError('The 14 independent source propositions changed')
    root_code=lean_code((root/'Mukanov.lean').read_text())
    for name in ('Mukanov.Paper.ReviewV37Spec','Mukanov.Bosonic.HankelEnergyDiagnostic'):
        if 'import '+name not in root_code:
            raise ValueError('A required source-facing module is not rooted: '+name)
    check_extra(root)
    acc=json.loads((root/'paper/REVIEW_V37_ACCEPTANCE.json').read_text())
    if acc.get('full_paper_complete') is not False or acc.get('scope')!='qsi_anisotropic_channel_and_same_output_moments':
        raise ValueError('The full-paper scope was promoted without proof')
    if any(acc.get('remaining_original_obligations',{}).get(k) is not False for k in PENDING):
        raise ValueError('An unfinished original-paper obligation was promoted')
    if any(acc.get('implemented_review_bridges',{}).get(k) is not True for k in BRIDGES):
        raise ValueError('The declared v37 theorem scope changed')
    for key, value in {'new_modules':33,'new_fixed_audit_targets':90,
        'preserved_fixed_audit_targets':2680,'total_fixed_audit_targets':2770,'independent_propositions':14}.items():
        if acc.get(key)!=value:
            raise ValueError('Reported verification count differs from the fixed scope: '+key)
    domains=acc.get('domain_boundaries',{})
    for key in ('prepared_input_family_semigroup_claimed','scalar_canonical_noise_semigroup_assumed',
                'EB_first_ordering_claimed_as_actual_channel_result','independent_proof_term_replay_claimed'):
        if domains.get(key) is not False:
            raise ValueError('An unsupported domain or equivalence claim was introduced: '+key)
    if domains.get('raw_QSI_family_semigroup_proved') is not True:
        raise ValueError('Original matrix-composition semigroup is missing')
    release=(root/'scripts/prepare_release_audit.py').read_text()
    for token in ('AxiomAuditV37.lean','check_v37_contracts','validate_v37_sources',
                  'check_v37_proof_escapes.py','test_v37_audit_guards.py',
                  'test_v37_contract_guards.py','test_v37_scanner_guards.py'):
        if token not in release:
            raise ValueError('Mandatory v37 release check is missing: '+token)
    checker=(root/'scripts/check_axioms.py').read_text()
    if 'validate_v37_combined(' not in checker or 'validate_v37_sources(' not in checker:
        raise ValueError('The complete nine-generation audit is not mandatory')
    return {'new_modules':33,'independent_propositions':14,'audit_counts':list(COUNTS),
        'total_targets':sum(COUNTS),'protected_v36_inputs':len(old)-len(ALLOWED_OLD_CHANGES),
        'full_paper_complete':False,'scope':acc['scope']}

if __name__=='__main__':
    print(json.dumps(check(Path.cwd()),indent=2))

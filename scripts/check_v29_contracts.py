#!/usr/bin/env python3
"""Frozen source-facing proposition checks; these do NOT replace Lean kernel checking."""
from pathlib import Path
import re,json,hashlib
from audit_common import lean_code
BASELINE_SHA256='4cf1c86386edd6363340590d93d1e57ee2b7b6a7a64d478fdcab9e9c4d7d1f36'
CONTRACTS={'OriginalHSReferencePT': {'theorem': 'originalHSReferencePT_checked', 'body_sha256': '66045684dc281afacb222c26ec57ace2eb643372f016247d114dc8de9efe139d'}, 'OriginalCanonicalReferencePT': {'theorem': 'originalCanonicalReferencePT_checked', 'body_sha256': 'bcd1f36c0ebaf575e4698874befa277c072da887ccbbdc7a39530e567fadc20e'}, 'OriginalClosedSeparablePT': {'theorem': 'originalClosedSeparablePT_checked', 'body_sha256': 'd83e36dc3b0a03abcb877ef0c984aedeed7b6af20240b617acc6cb0a2c59e5ba'}, 'OriginalActualWitness': {'theorem': 'originalActualWitness_checked', 'body_sha256': 'b5716c80e039d452e47d9cf59a853754608e29624e979f4905278cbf0b5a8394'}, 'OriginalLocalPTTransport': {'theorem': 'originalLocalPTTransport_checked', 'body_sha256': 'a2013f1f026a101871946d6d6dd64fca32cffe9c36c389fea9231d4988e57e22'}, 'OriginalLocalNormContraction': {'theorem': 'originalLocalNormContraction_checked', 'body_sha256': 'b7e2050373c9349e06fa980e42f42e6eecd29c8f9527e6758e1cdf2c93cb65be'}, 'OriginalSameTMSVOutputPT': {'theorem': 'originalSameTMSVOutputPT_checked', 'body_sha256': '99639dd39a9f880495dc5f4b7aadf10e68909100992ca9cde15a59fede73f6c3'}, 'OriginalEBTMSVZeroNecessary': {'theorem': 'originalEBTMSVZeroNecessary_checked', 'body_sha256': '04fb09444b7b3293816d8e990332c52b07010d1201602a9f404afb9f05cc2423'}, 'OriginalLocalLogNorm': {'theorem': 'originalLocalLogNorm_checked', 'body_sha256': '34f7774618c9e53ff5f766c286e9bb852777d0dc396fe8d9d3718ea3016d60d8'}, 'OriginalCPDivisibleNoRevival': {'theorem': 'originalCPDivisibleNoRevival_checked', 'body_sha256': 'e4981562db436ef8543ed9bad691d71b4ee479892f79f8dd03c76743cb743592'}}
BRIDGES={'HSNormBounds.lean': ['trace_class_hs_factorization', 'hs_operator_norm_le'], 'HSPartialTranspose.lean': ['star (A (ket (q.1,p.2)) (p.1,q.2))', 'hs_partial_transpose_involution', 'hs_partial_transpose_adjoint'], 'CanonicalPartialTranspose.lean': ['FockTraceClass (ι × κ) →L[ℂ] FockOperator (ι × κ)', 'separable_partial_transpose_nonneg', 'canonical_reference_pt_lipschitz'], 'CanonicalPPTWitness.lean': ['actual_not_separable_of_gaussian_witness', 'canonical_reference_pt_correct'], 'TraceMatrixUnits.lean': ['fock_trace_class_nuclear_series', 'rankOneOp_finiteKet'], 'ReferenceBlocks.lean': ['right_cross_product_polarization', 'reference_block_pt'], 'LocalChannelPartialTranspose.lean': ['trace_map_ext_matrix_units', 'tensor_reference_block_map', 'tensor_partial_transpose'], 'PositiveMapTraceNorm.lean': ['selfadjoint_jordan_trace_class', 'positive_map_selfadjoint_contraction'], 'LocalChannelTMSV.lean': ['source_tmsv_operator_bridge', 'source_tmsv_output_log_zero_iff', 'eb_source_tmsv_log_zero'], 'LocalNegativity.lean': ['tensor_pt_log_monotone', 'source_tmsv_log_postprocessing', 'source_tmsv_log_growth_not_cpDivisible']}
PENDING=['full_paper_complete', 'all_input_Weyl_action_proved', 'general_MS_QSI_channel_realization_proved', 'general_Gaussian_all_reference_EB_proved', 'general_Gaussian_clock_equivalence_proved', 'quantitative_Gaussian_negativity_proved', 'general_hS_unitary_coordinates_proved', 'integer_Hankel_continuation_proved', 'full_finite_turn_geometry_jets_proved', 'all_original_numerical_figure_claims_certified', 'finite_energy_alone_implies_trace_class_PT_claimed', 'global_S1_to_S1_PT_continuity_claimed']

def compact(text): return re.sub(r"\s+","",text)
def validate(old,targets,spec,sources,acceptance):
    if hashlib.sha256(old).hexdigest()!=BASELINE_SHA256:
        raise ValueError("Frozen v28 baseline changed")
    baseline=json.loads(old)
    if len(baseline)!=1871 or not set(baseline)<=set(targets):
        raise ValueError("Every v28 target must be retained")
    if len(targets)!=len(set(targets)): raise ValueError("Duplicate target")
    code=lean_code(spec)
    for name,record in CONTRACTS.items():
        for target in [name,record["theorem"]]:
            if "Mukanov.PaperSpecV29."+target not in targets:
                raise ValueError("Missing independent contract target: "+target)
        matches=re.findall(r"def "+name+r" : Prop :=(.*?)\ntheorem "+record["theorem"],code,re.S)
        if len(matches)!=1 or hashlib.sha256(compact(matches[0]).encode()).hexdigest()!=record["body_sha256"]:
            raise ValueError("Changed source-facing proposition: "+name)
    for filename,tokens in BRIDGES.items():
        text=compact(lean_code(sources[filename]))
        for token in tokens:
            if compact(token) not in text: raise ValueError("Lost proof bridge: "+filename)
    for key in PENDING:
        if acceptance.get(key) is not False: raise ValueError("Unproved scope promoted: "+key)
    if acceptance.get("general_XY_covariance_identification_is_still_hypothesis") is not True:
        raise ValueError("The general XY identification is still a hypothesis")
    if acceptance.get("maximum_new_hosted_runs_requested")!=1:
        raise ValueError("At most one new-head hosted request")
def verify(root=None):
    root=Path(__file__).resolve().parents[1] if root is None else root
    validate((root/"paper/history/AXIOM_TARGETS_v28.json").read_bytes(),
        json.loads((root/"paper/AXIOM_TARGETS.json").read_text()),
        (root/"Mukanov/Paper/ReviewV29Spec.lean").read_text(),
        {n:(root/"Mukanov/Bosonic"/n).read_text() for n in BRIDGES},
        json.loads((root/"paper/REVIEW_V29_ACCEPTANCE.json").read_text()))
    print("v29 scope guards OK: 1871 retained targets; 10 frozen independent propositions; HS/S1 domains and actual local PT/log transport")
if __name__=="__main__": verify()

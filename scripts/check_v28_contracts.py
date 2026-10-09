#!/usr/bin/env python3
"""Fail-closed source-scope checks for v28. These do not replace kernel checks."""
from pathlib import Path
import hashlib,json,re
from audit_common import lean_code
ROOT=Path(__file__).resolve().parents[1]
BASELINE_SHA256="ac8a480676dcf603a4ec605bc9929a962fb744189fed97c8cb6d79826f7a2236"
CONTRACTS={
 "OriginalWeakCCR": ["∀ (psi : FockSpace", "HasAnnihilationImage s psi", "HasCreationImage s psi", "HasQuadratureImage i psi", "Complex.I*(omega4 i j:ℂ)*(‖psi‖:ℂ)^2"],
 "OriginalCanonicalGram": ["LiteralFiniteEnergy rho.operator", "fockHSInner (centeredDensityQuadrature rho he i)", "(finiteEnergyCovariance rho he i j:ℂ)+Complex.I*(omega4 i j:ℂ)/2", "Matrix.PosSemidef"],
 "OriginalPositiveBoundedPT": ["T : FockOperator", "LiteralFiniteEnergy rho.operator", "HasFockCovariance rho.operator d V", "rho.operator (ket (b,c))", "→ 0≤T →", "IsFockTraceClass T ∧", "literalPTSign i*V i j*literalPTSign j", "Complex.I*(omega4 i j:ℂ)/2"],
 "OriginalActualLossMoments": ["(h0 : 0≤eta) (h1 : eta≤1)", "LiteralFiniteEnergy rho.operator → HasFockCovariance rho.operator d V", "pureLossDensity eta h0 h1 rho", "literalLossResponse eta*V*(literalLossResponse eta).transpose+literalLossNoise eta"],
 "OriginalSourceLossEntries": ["(hn : 0<n) (h0 : 0≤eta) (h1 : eta≤1)", "pureLossDensity eta h0 h1 (sourceTMSV n hn)", "eta*n+1/2", "Real.sqrt eta*Real.sqrt (n*(n+1))*tmsvZ"],
 "OriginalActualPPTThreshold": ["Phi.Physical → 0<n", "HasFockCovariance rho.operator d (tmsvOutputCovariance Phi.toOneModeGaussianData n) →", "HasReferencePartialTranspose rho.operator T → 0≤T", "Phi.toOneModeGaussianData.GaussianEBScalar"]}
NAMES=[n[0].lower()+n[1:]+"_checked" for n in CONTRACTS]
BRIDGES={
 "WeakLadderForms.lean":["hasSum_iff", "fock_coordinate_square_sum", "‖c‖^2=‖a‖^2+‖psi‖^2", "cross_anomalous_pairing"],
 "WeakCCR.lean":["ladder_norm_difference", "cross_creation_pairing", "cross_anomalous_pairing", "weak_fock_ccr"],
 "QuantumUncertainty.lean":["weak_fock_ccr", "hs_inner_summable", "density_sqrt_hs_inner", "finite_energy_gram_uncertainty_identity", "finite_energy_complex_moment_posSemidef"],
 "LadderMomentChart.lean":["fock_row_inner_hasSum", "density_sqrt_row_gram", "anomalous_moment_series", "HasSum"],
 "QuadratureMomentChart.lean":["ladder_norm_difference", "creation_hs_moment", "quadrature_raw_moment_chart"],
 "PartialTransposeMoments.lean":["annihilation_mean_series", "normal_moment_series", "anomalous_moment_series", "pt_entry"],
 "PartialTransposeCovariance.lean":["referenceMomentumSign i*V i j*referenceMomentumSign j", "positive_existing_pt_trace_class", "partial_transpose_covariance", "mixed_fock_quantum_uncertainty"],
 "PureLossMomentWeights.lean":["pure_loss_weight_square", "pure_loss_lowering_weights", "pure_loss_paired_lowering_weights"],
 "PureLossMomentTransport.lean":["pure_loss_lift_summable", "pureLossIndexEquiv", "pure_loss_weight_sum_fin", "prod_fiberwise", "pure_loss_coefficient", "pure_loss_paired_lowering_weights"],
 "PureLossLadderMoments.lean":["anomalous_moment_series", "FockTraceClass.pure_loss_moment_series", "pure_loss_normal_system_moment"],
 "PureLossCovariance.lean":["pure_loss_covariance_action", "pure_loss_raw_moment_transform", "finite_energy_covariance_raw", "mixed_fock_moments_unique", "pure_loss_density_finite_energy"],
 "PureLossSourceCovariance.lean":["pure_loss_covariance_action", "source_tmsv_operator_covariance", "loss_tmsv_matrix_entries", "source_tmsv_intrinsic_loss_matrix", "mixed_fock_moments_unique"],
 "ActualPPTCriterion.lean":["positive_pt_quantum_uncertainty", "tmsvOutputPTUncertainty_psd_iff_gaussianEB", "tmsvOutputPTUncertainty_not_psd_of_witness_pos"]}
PENDING=["full_paper_complete","all_input_Weyl_action_proved","general_MS_QSI_channel_realization_proved","general_Gaussian_all_reference_EB_proved","general_Gaussian_clock_equivalence_proved","quantitative_Gaussian_negativity_proved","general_hS_unitary_coordinates_proved","integer_Hankel_continuation_proved","full_finite_turn_geometry_jets_proved","all_original_numerical_figure_claims_certified","cutoff_HS_graph_tail_bound_proved"]
def compact(t):return re.sub(r"\s+","",t)
def validate(old,targets,spec,sources,acceptance):
 if hashlib.sha256(old).hexdigest()!=BASELINE_SHA256:raise ValueError("v27 baseline bytes changed")
 baseline=json.loads(old)
 if len(baseline)!=1741 or not set(baseline)<=set(targets):raise ValueError("1741 old targets must survive")
 if len(targets)!=len(set(targets)):raise ValueError("Duplicate audit target")
 code=lean_code(spec)
 for (name,tokens),end in zip(CONTRACTS.items(),NAMES):
  if 'Mukanov.PaperSpecV28.'+end not in targets:raise ValueError("Missing contract audit: "+end)
  m=re.search(r'def '+name+r' : Prop :=(.*?)\ntheorem '+end,code,re.S)
  if not m:raise ValueError("Missing contract: "+name)
  body=compact(m[1])
  for token in tokens:
   if compact(token) not in body:raise ValueError("Weakened contract: "+name+": "+token)
  required_counts={"OriginalCanonicalGram":("(finiteEnergyCovariance rho he i j:ℂ)+Complex.I*(omega4 i j:ℂ)/2",2),"OriginalPositiveBoundedPT":("literalPTSign i*V i j*literalPTSign j",2)}
  if name in required_counts:
   token,count=required_counts[name]
   if body.count(compact(token))!=count:raise ValueError("Every occurrence of the actual moment formula is required: "+name)
  for token in ["HasPureFockCovariance","StrongQuadratureProduct","IsGaussianState","‖psi‖=1"]:
   if compact(token) in body:raise ValueError("Extra restrictive hypothesis: "+token)
 for name,tokens in BRIDGES.items():
  body=compact(lean_code(sources[name]))
  for token in tokens:
   if compact(token) not in body:raise ValueError("Actual proof bridge lost: "+name+": "+token)
 for key in PENDING:
  if acceptance.get(key) is not False:raise ValueError("Unproved scope promoted: "+key)
 if acceptance.get("maximum_new_hosted_runs_requested")!=1:raise ValueError("Only one new exact-head CI request")
def verify(root=ROOT):
 validate((root/'paper/history/AXIOM_TARGETS_v27.json').read_bytes(),json.loads((root/'paper/AXIOM_TARGETS.json').read_text()),(root/'Mukanov/Paper/ReviewV28Spec.lean').read_text(),{n:(root/'Mukanov/Bosonic'/n).read_text() for n in BRIDGES},json.loads((root/'paper/REVIEW_V28_ACCEPTANCE.json').read_text()))
 print("v28 scope guards OK: 1741 retained targets; weak CCR, literal uncertainty, bounded PT, actual all-finite-energy loss, same source and conditional Schur bridge")
if __name__=='__main__':verify()

#!/usr/bin/env python3
"""Release-v24 source-scope regression guards; these are not Lean proofs."""
from pathlib import Path
import hashlib
import json
import re
from check_v21_contracts import without_comments
ROOT=Path(__file__).resolve().parents[1]
BASELINE_SHA256="2c7e4bb1455a80f6e30aaae3e695e964ae016c22b3a3dc404e9497e61ca32aa2"
SOURCE_PATHS={
 "spec":"Mukanov/Paper/ReviewV24Spec.lean",
 "domain":"Mukanov/Bosonic/TraceDomain.lean",
 "quadratures":"Mukanov/Bosonic/TMSVQuadratures.lean",
 "signed":"Mukanov/Bosonic/SignedDiagonal.lean",
 "control":"Mukanov/Bosonic/TraceControl.lean",
 "cutoff":"Mukanov/Bosonic/TMSVCutoff.lean",
 "phase":"Mukanov/Bosonic/TMSVPhaseCutoff.lean",
 "unitary":"Mukanov/Bosonic/UnitaryChannels.lean",
 "sharp":"Mukanov/MS/SharpMatrixTail.lean"}
CONTRACTS=["OriginalTraceDomain","OriginalTMSVCovariance","OriginalSignedSpectralOperator",
 "OriginalNormalUnitaryChannel","OriginalAllReferencePhase","OriginalActualPhaseOutput","OriginalActualMSSharp"]
TARGETS=["originalTraceDomain_checked","originalTMSVCovariance_checked","originalSignedSpectralOperator_checked",
 "originalNormalUnitaryChannel_checked","originalAllReferencePhase_checked","originalActualPhaseOutput_checked","originalActualMSSharp_checked"]
OPEN_FLAGS=["full_paper_complete","general_trace_class_Banach_API_proved","arbitrary_noisy_Gaussian_channel_constructed",
 "all_reference_operator_EB_proved","general_output_negativity_spectral_bridge_proved","operator_TG_equals_NEB_proved",
 "literal_six_frequency_expansion_proved","global_integer_order_hankel_extension_proved",
 "finite_turn_geometry_proved","all_source_numerics_certified"]

def compact(text:str)->str:return re.sub(r"\s+","",without_comments(text))
def require(text:str,tokens:list[str],scope:str)->None:
    text=compact(text)
    for token in tokens:
        if compact(token) not in text:raise ValueError(scope+" lost: "+token)

def validate(baseline:bytes,targets:list[str],sources:dict[str,str],acceptance:dict)->None:
    if hashlib.sha256(baseline).hexdigest()!=BASELINE_SHA256:raise ValueError("Verified v23 audit baseline bytes changed")
    old=json.loads(baseline)
    if len(old)!=1200 or len(set(old))!=1200 or not set(old).issubset(targets):raise ValueError("All 1200 old targets must remain")
    if len(targets)!=len(set(targets)):raise ValueError("Duplicate audit target")
    spec=without_comments(sources["spec"])
    contracts={}
    for name,target in zip(CONTRACTS,TARGETS):
        m=re.search(r"def "+name+r" : Prop :=(.*?)\ntheorem "+target,spec,re.S)
        if not m:raise ValueError("Missing independent literal contract "+name)
        contracts[name]=m[1]
        if "Mukanov.PaperSpecV24."+target not in targets:raise ValueError("Independent v24 target omitted: "+target)
    require(contracts["OriginalTraceDomain"],["¬IsFockTraceClass (1 : FockOperator ℕ)",
      "fockTraceNorm (1 : FockOperator ℕ)=0","extendedFockTraceNorm (1 : FockOperator ℕ)=∞",
      "∀ ht : IsFockTraceClass T","FockTraceClass.traceNorm (⟨T,ht⟩ : FockTraceClass ι)","‖T‖≤fockTraceNorm T",
      "(fockTraceNorm T=0 ↔ T=0)","HilbertBasis κ ℂ (FockSpace ι)","CFC.abs T (b j)",
      "IsSelfAdjoint T → IsFockTraceClass T → fockTrace T=1"],"Domain contract")
    require(sources["domain"],["{T : FockOperator ι // IsFockTraceClass T}",
      "ENNReal.ofReal (inner ℂ (b j) (A (b j))).re","CFC.abs T",
      "positive_extended_trace_basis_independent","ENNReal.tsum_comm"],"Actual trace-class domain")
    for key,text in sources.items():
        code=compact(text)
        if re.search(r"instance[^\n]*:Norm\(FockOperator",code):raise ValueError("Raw bounded-operator selector promoted to an unrestricted Norm")
    require(contracts["OriginalTMSVCovariance"],["Real.sqrt (n/(n+1))","∑' k,(c k : ℂ) • ket (k,k)",
      "(sourceTMSV n hn).operator=rankOne ℂ psi psi","HasQuadratureImage i psi (R i)",
      "tmsvCovariance n i j=(inner ℂ (R i) (R j)).re","(k+1:ℝ)*c k*c (k+1)",
      "(omega/2)","-omega/2=n*omega"],"Actual input covariance")
    require(sources["quadratures"],["def annihilationCoefficient","def creationCoefficient",
      "psi (p.1+1,p.2)","psi (p.1,p.2+1)","∀ p,image p=quadratureCoefficient i psi p",
      "theorem tmsv_ladder_domains","theorem source_tmsv_actual_covariance"],"Actual unbounded coordinate graphs")
    require(contracts["OriginalSignedSpectralOperator"],["let G : FockOperator ℕ := ∑' k",
      "((2*nu-1)/(2*nu+1))^k","IsSelfAdjoint G ∧ IsFockTraceClass G", "fockTrace G=1",
      "fockTraceNorm G=max 1 (1/(2*nu))","(0≤G ↔ 1/2≤nu)"],"Signed spectral contract")
    require(sources["signed"],["CFC.abs (diagonalOperator a)=diagonalOperator (fun i=>|a i|)",
      "CFC.sqrt_eq_iff","theorem signed_gaussian_pair_log_norm"],"Actual signed absolute value")
    require(contracts["OriginalNormalUnitaryChannel"],["FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ",
      "∃ Phi : FockOperator ι →CP FockOperator κ","Phi T x=U (T (U.symm x))",
      "∀ rho : FockDensity ι","IsLUB s A → IsLUB (Phi '' s) (Phi A)"],"Actual normal unitary channel")
    require(contracts["OriginalAllReferencePhase"],["∀ (ι κ : Type)","FockDensity (ι × κ)",
      "ket (i,k)","ket (j,l)","(u i*star (u j))"],"Arbitrary reference extension")
    output=contracts["OriginalActualPhaseOutput"]
    require(output,["∀ z : ℂ,∀ hz : ‖z‖=1","let rho := (tmsvPhaseOutput n hn z hz).operator",
      "HasPureFockCovariance rho (fockPhaseSourceOutputCovariance n z)","HasReferencePartialTranspose rho pt",
      "fockTrace pt=1 ∧ ¬0≤pt", "fockTrace (tmsvPhaseCutoff n z hz K)=((1-lam^(2*K):ℝ):ℂ)",
      "IsFockTraceClass (rho-tmsvPhaseCutoff n z hz K)","≤2*lam^K",
      "IsFockTraceClass (pt-tmsvPhasePTCutoff n z hz K)","(2*lam^K-lam^(2*K))"],"Actual unitary output")
    if output.count("Tendsto")!=2:raise ValueError("The two independent trace-norm limits were conflated")
    require(sources["phase"],["reference_partial_transpose_two_trace_limits","tmsv_phase_two_cutoff_limits",
      "fock_unitary_trace_distance","tmsv_density_cutoff_trace_bound"],"Concrete output limit application")
    require(sources["control"],["hTdom : ∀ n,IsFockTraceClass (T n-rho)",
      "hSdom : ∀ n,IsFockTraceClass (S n-pt)","reference_partial_transpose_closed",
      "fock_operator_norm_le_trace_norm"],"Two-limit domain control")
    require(contracts["OriginalActualMSSharp"],["∀ r R xStar X : ℝ,0≤R → |r|≤R → 0<xStar → 0<X",
      "improperIntegralAtTop (msDressedOscillation r xStar) X+msBoundaryTerm r xStar X",
      "(1+R/2)*(R+1)*(R+4)/(4*X^2)"],"Original sharp MS kernel")
    require(sources["sharp"],["ms_oscillatory_tail r hs hX","conditional_tail_from_primitive",
      "msSecondBoundary_derivative","msSecondRemainder_integrable"],"Actual matrix second integration by parts")
    for flag in OPEN_FLAGS:
        if acceptance.get(flag) is not False:raise ValueError("Unproved scope promoted: "+flag)

def verify(root:Path=ROOT)->None:
    validate((root/"paper/history/AXIOM_TARGETS_v23.json").read_bytes(),
      json.loads((root/"paper/AXIOM_TARGETS.json").read_text()),
      {name:(root/path).read_text() for name,path in SOURCE_PATHS.items()},
      json.loads((root/"paper/REVIEW_V24_ACCEPTANCE.json").read_text()))
    print("v24 contracts OK: 1200 old targets retained; typed trace domain, actual input/phase output, two limits and original MS sharp remainder")
if __name__=="__main__":verify()

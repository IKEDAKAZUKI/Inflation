#!/usr/bin/env python3
"""Protect v25 source contracts. These mutation guards are not Lean proofs."""
from pathlib import Path
import hashlib,json,re
from check_v21_contracts import without_comments
ROOT=Path(__file__).resolve().parents[1]
BASELINE_SHA256="73a2b7c15ebfb997851beee0568e25bb7ed100b36d2f2f1364310d4088adf772"
NAMES=["originalTraceClassCore_checked","originalMixedCovarianceExtension_checked",
       "originalPureLossChannel_checked","originalNoisyTMSVWitness_checked",
       "originalLossTwoCutoffs_checked","originalLossEndpoints_checked"]

def validate(old:bytes,targets:list[str],specification:str,sources:dict[str,str])->None:
    if hashlib.sha256(old).hexdigest()!=BASELINE_SHA256:
        raise ValueError("Verified v24 baseline bytes changed")
    baseline=json.loads(old)
    if len(baseline)!=1357 or len(set(baseline))!=1357 or not set(baseline).issubset(targets):
        raise ValueError("All 1357 previous targets must be retained")
    if len(targets)!=len(set(targets)):raise ValueError("Duplicate audit target")
    code=without_comments(specification)
    for name in NAMES:
        if "Mukanov.PaperSpecV25."+name not in targets:
            raise ValueError("Independent specification missing from full audit: "+name)
    def contract(name,end):
        m=re.search(r"def "+name+r" : Prop :=(.*?)\ntheorem "+end,code,re.S)
        if not m:raise ValueError("Missing independent contract: "+name)
        return m[1]
    core=contract("OriginalTraceClassCore","originalTraceClassCore_checked")
    mixed=contract("OriginalMixedCovarianceExtension","originalMixedCovarianceExtension_checked")
    loss=contract("OriginalPureLossChannel","originalPureLossChannel_checked")
    witness=contract("OriginalNoisyTMSVWitness","originalNoisyTMSVWitness_checked")
    cuts=contract("OriginalLossTwoCutoffs","originalLossTwoCutoffs_checked")
    ends=contract("OriginalLossEndpoints","originalLossEndpoints_checked")
    for token in ["CompleteSpace (FockTraceClass ι)","fockTraceNorm (A*T.val*B)",
                  "fockTrace (T.val*A)","Finset ι","FockTraceClass.rankOneOp"]:
        if token not in core:raise ValueError("CFC/Banach/ideal/pairing contract lost: "+token)
    if "HasPureFockCovariance rho V → HasFockCovariance rho 0 V" not in mixed:
        raise ValueError("Existing pure covariance must remain included, not redefined")
    if "[Finite κ]" in loss or "[Fintype κ]" in loss:
        raise ValueError("Arbitrary reference type restricted to finite dimensions")
    for token in ["∀ (κ : Type)","0 ≤ eta → eta ≤ 1", "∃ V : FockSpace", "→L[ℂ] FockTraceClass",
                  "∃ Psi : FockOperator", "Phi=FockTraceClass.partialTrace.comp",
                  "((a+ell).choose ell:ℝ)*eta^a*(1-eta)^ell", "fockTrace (Psi A*T.val)",
                  "star (M j i)=M i j", "star (Psi (M j i))=Psi (M i j)",
                  "∀ x : Fin d → FockSpace", "∀ (α : Type) (F : Filter α)"]:
        if token not in loss:raise ValueError("Actual loss/dual/CP/normal contract lost: "+token)
    for token in ["(n eta : ℝ) (hn : 0<n)","(he0 : 0<eta) (he1 : eta ≤ 1)",
                  "pureLossDensity eta he0.le he1 (sourceTMSV n hn)","∃ T : FockTraceClass",
                  "HasReferencePartialTranspose rho T.val","IsSelfAdjoint T.val",
                  "-(1-lam^2)*eta*lam^2*(1+eta)","0<Real.log (fockTraceNorm T.val)",
                  "eta<1 → ∀ psi","rho ≠ rankOne ℂ psi psi"]:
        if token not in witness:raise ValueError("Actual noisy TMSV source/domain lost: "+token)
    if "HasPureFockCovariance" in witness:raise ValueError("Noisy output restricted to pure covariance")
    for token in ["1-lam^(2*K)","HasReferencePartialTranspose","2*lam^K",
                  "2*((1+lam)/(1-lam))*lam^K"]:
        if token not in cuts:raise ValueError("Separate unnormalized cutoff lost: "+token)
    for token in ["pureLoss 1","pureLoss 0","if a=0 ∧ b=0","↔ eta=0"]:
        if token not in ends:raise ValueError("Actual endpoint contract lost: "+token)
    clean={name:without_comments(text) for name,text in sources.items()}
    checks={
      "TraceNorm.lean":["exists_fock_polar_contraction","fock_trace_norm_add_le"],
      "TraceBanach.lean":["CompleteSpace (FockTraceClass ι)","fockTraceNorm T.val"],
      "MixedCovariance.lean":["def HasFockCovariance","CFC.sqrt rho","IsFockHilbertSchmidt",
                              "pure_fock_covariance_is_mixed"],
      "PartialTrace.lean":["trace_class_hs_factorization","partial_trace_terms_norm","partial_trace_trace"],
      "PureLossChannel.lean":["partialTrace.comp (isometryPush","pure_loss_partial_transpose"],
      "PureLossDual.lean":["star (M j i)=M i j","fock_amplify_positive_block","pure_loss_trace_duality"],
      "PureLossTMSV.lean":["pure_loss_coefficient","schmidt_partial_transpose_ket",
                           "selfadjoint_trace_one_log_norm"],
    }
    for file,tokens in checks.items():
        for token in tokens:
            if token not in clean[file]:raise ValueError("Implementation/source bridge lost: "+file+": "+token)
    if re.search(r"instance[^\n]*Norm[^\n]*FockOperator",clean["TraceBanach.lean"]):
        raise ValueError("Raw totalized selector assigned as a norm on all bounded operators")

def verify(root:Path=ROOT)->None:
    names=["TraceNorm.lean","TraceBanach.lean","MixedCovariance.lean","PartialTrace.lean",
           "PureLossChannel.lean","PureLossDual.lean","PureLossTMSV.lean"]
    validate((root/"paper/history/AXIOM_TARGETS_v24.json").read_bytes(),
             json.loads((root/"paper/AXIOM_TARGETS.json").read_text()),
             (root/"Mukanov/Paper/ReviewV25Spec.lean").read_text(),
             {name:(root/"Mukanov/Bosonic"/name).read_text() for name in names})
    print("v25 guards OK: all 1357 old targets; same CFC Banach norm; actual noisy loss, duality, Hermitian CP blocks and two PT limits")
if __name__=="__main__":verify()

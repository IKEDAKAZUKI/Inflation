#!/usr/bin/env python3
"""Regression guards supplement the independent Lean/kernel checks; not proofs."""
from pathlib import Path
import hashlib
import json
import re
from check_v21_contracts import without_comments
ROOT=Path(__file__).resolve().parents[1]
BASELINE_SHA256="d1e568da20642a2e882ca0f75ad6e38e08188ebc6640b75048baa3f9084a5299"

def validate(baseline:bytes, targets:list[str], specification:str, operators:str)->None:
    if hashlib.sha256(baseline).hexdigest()!=BASELINE_SHA256:
        raise ValueError("Verified v22 audit baseline bytes changed")
    old=json.loads(baseline)
    if len(old)!=1090 or len(set(old))!=1090 or not set(old).issubset(targets):
        raise ValueError("All 1090 prior targets must remain")
    if len(targets)!=len(set(targets)):
        raise ValueError("Duplicate axiom audit target")
    code=without_comments(specification)
    def section(name:str,next_name:str)->str:
        match=re.search(r"def "+name+r" : Prop :=(.*?)\ntheorem "+next_name,code,re.S)
        if not match:raise ValueError("Missing source contract: "+name)
        return match[1]
    physical=section("OriginalConcreteMSFamily","originalConcreteMSFamily_checked")
    tmsv=section("OriginalTMSVInput","originalTMSVInput_checked")
    section("OriginalMSLogMass","originalMSLogMass_checked")
    section("NoGlobalBoundedPT","noGlobalBoundedPT_checked")
    premises=physical.split("∃ W : ι → ℝ → Mat4",1)[0]
    if len(premises)==len(physical):raise ValueError("W is no longer constructed")
    if any(word in premises for word in ["UVHypotheses","hFinite","IsBigO","NormalizedPhysicalMSFamily","uniformLowerCoupling"]):
        raise ValueError("Concrete parameter inputs replaced by unproved analytic certificates")
    for token in ["(∀ i,r i≠0)","(∀ i,|r i|≤R)","((bare i)^2+(r i)^2)",
                  "∃ N : ι → ℝ → PositiveModes","RawPositiveFrequencyBoundary", "LocallyACMatrixOnIoi",
                  "modeCovariance (N i x)","modeEnvironment (N i) (periodShift (r i) t)",
                  "modeEnvironment (N i) t","∃ K C Mt b : ℝ","modeEnvironmentPeriodError",
                  "2*K^2/t^2","4*Q*(1+Mt)^2*K^2/t^2","∀ δ>0,∃ T≥b"]:
        if token not in physical:raise ValueError("Physical source contract lost: "+token)
    if physical.find("∃ C Cσ b : ℝ")>physical.find("∀ i x,x∈Icc l u → ∀ t≥b"):
        raise ValueError("Common state cutoff moved after family parameter")
    for token in ["Real.sqrt (n/(n+1))","∑' k,(c k : ℂ) • ket (k,k)","let rho := rankOne ℂ psi psi",
                  "HasFockNumberMoment rho true n","HasFockNumberMoment rho false n",
                  "HasReferencePartialTranspose rho pt","IsSelfAdjoint pt","IsFockTraceClass pt",
                  "¬ 0≤pt","CFC.abs pt","∑ k∈Finset.range K,(c k : ℂ) • ket (k,k)",
                  "fockTrace rhoK=((1-lam^(2*K):ℝ):ℂ)","HasReferencePartialTranspose rhoK ptK",
                  "IsFockTraceClass (pt-ptK)","(2*lam^K-lam^(2*K))"]:
        if token not in tmsv:raise ValueError("Actual TMSV input/domain contract lost: "+token)
    op=without_comments(operators)
    for token in ["lp (fun _ : ι => ℂ) 2","FockSpace ι →L[ℂ] FockSpace ι",
                  "CFC.abs T (ket i)","Summable (fun i => (inner ℂ (ket i)",
                  "noncomputable def schmidtDensity", "rankOne ℂ (schmidtVector c)",
                  "def HasReferencePartialTranspose", "CFC.sqrt_eq_iff"]:
        if token not in op:raise ValueError("Bounded-operator/CFC definition replaced: "+token)
    if re.search(r"(?:def|abbrev)\s+HasReferencePartialTranspose[^\n]*→L",op):
        raise ValueError("Partial transpose incorrectly treated as globally bounded")
    for name in ["originalMSLogMass_checked","originalConcreteMSFamily_checked","originalTMSVInput_checked","noGlobalBoundedPT_checked"]:
        if "Mukanov.PaperSpecV23."+name not in targets:
            raise ValueError("Independent v23 specification omitted from fixed audit")

def verify(root:Path=ROOT)->None:
    validate((root/"paper/history/AXIOM_TARGETS_v22.json").read_bytes(),
             json.loads((root/"paper/AXIOM_TARGETS.json").read_text()),
             (root/"Mukanov/Paper/ReviewV23Spec.lean").read_text(),
             (root/"Mukanov/Bosonic/FockTrace.lean").read_text())
    print("v23 contracts OK: all 1090 old targets retained; concrete same-BD family and actual operator TMSV domain")
if __name__=="__main__":verify()

#!/usr/bin/env python3
"""Integrity guards for the v22 contracts; independent Lean checks prove them."""
from pathlib import Path
import hashlib
import json
import re
from check_v21_contracts import without_comments
ROOT = Path(__file__).resolve().parents[1]
BASELINE_SHA256 = "53ece4d95627761b467a07c8023d93cd500b5f0865c004656bec70d2987d6559"


def validate(baseline_raw: bytes, current: list[str], specification: str) -> None:
    if hashlib.sha256(baseline_raw).hexdigest() != BASELINE_SHA256:
        raise ValueError("Verified v21 target baseline changed")
    old = json.loads(baseline_raw)
    if len(old) != 1054 or len(set(old)) != 1054:
        raise ValueError("Expected 1054 unique v21 baseline targets")
    if len(current) != len(set(current)):
        raise ValueError("Duplicate audit target")
    if not set(old).issubset(current):
        raise ValueError("Previously verified target removed")
    code = without_comments(specification)
    sharp = re.search(r"def OriginalSharpOscillatoryTail : Prop :=(.*?)\ntheorem originalSharpOscillatoryTail_checked", code, re.S)
    uniform = re.search(r"def OriginalUniformStateChannel : Prop :=(.*?)\ntheorem originalUniformStateChannel_checked", code, re.S)
    if not sharp or not uniform:
        raise ValueError("Independent source contracts missing")
    for token in ["|ω|=2", "Tendsto (fun R => ∫ t in X..R", "(t:ℂ)^((β:ℂ)*Complex.I-1)",
                  "‖v+Complex.exp", "(B+1)*(B+4)/(8*X^2)"]:
        if token not in sharp[1]:
            raise ValueError("Literal sharp-tail contract lost: " + token)
    for token in ["LocallyIntegrableOn (d i).rawGenerator", "∀ᵐ t", "∃ W : ι → ℝ → Mat4",
                  "∀ l>0, ∀ b≥l, ∃ M≥0, ∀ i", "(d i).epsUV t≤η t", "0≤cK", "0≤E",
                  "∃ C Cσ b : ℝ", "∀ i x, x∈Icc l r → ∀ t≥b", "∀ δ>0, ∃ T≥b",
                  "fundamentalFlow (W i)", "flowNoise (W i) (VE i)", "Sigma i t"]:
        if token not in uniform[1]:
            raise ValueError("Uniform same-flow source contract lost: " + token)
    if re.search(r"\b(?:Continuous|ContinuousOn|ContDiff|ContDiffOn)\b", uniform[1]):
        raise ValueError("Locally-L1 contract replaced by continuous coefficients")
    if uniform[1].find("∃ C Cσ b") > uniform[1].find("∀ i x, x∈Icc l r → ∀ t≥b"):
        raise ValueError("Common cutoff incorrectly depends on the parameter")
    for name in ["originalSharpOscillatoryTail_checked", "finiteRawL1Propagation_checked",
                 "originalUniformStateChannel_checked"]:
        if "Mukanov.PaperSpecV22." + name not in current:
            raise ValueError("Independent v22 target missing from axiom audit")


def verify(root: Path = ROOT) -> None:
    validate((root / "paper/history/AXIOM_TARGETS_v21.json").read_bytes(),
             json.loads((root / "paper/AXIOM_TARGETS.json").read_text()),
             (root / "Mukanov/Paper/ReviewV22Spec.lean").read_text())
    print("v22 guards OK: 1054 old targets retained; literal signed tail and uniform same-W L1 contract")


if __name__ == "__main__":
    verify()

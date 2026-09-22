#!/usr/bin/env python3
"""Reject loss of the verified v20 target baseline and source-scope regressions.
These are integrity guards; the independent Lean contracts remain the proofs.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
BASELINE_SHA256 = "260cff8b04375e5cdd4cc4281088ff4545f2e14912adfe6372fd0239ec89df8e"


def without_comments(source: str) -> str:
    source = re.sub(r"/\-.*?\-/", "", source, flags=re.S)
    return re.sub(r"--[^\n]*", "", source)


def validate(baseline_raw: bytes, current: list[str], specification: str) -> None:
    if hashlib.sha256(baseline_raw).hexdigest() != BASELINE_SHA256:
        raise ValueError("Verified v20 axiom-target baseline has changed")
    old = json.loads(baseline_raw)
    if len(old) != 979 or len(set(old)) != 979:
        raise ValueError("The verified v20 baseline must have 979 unique targets")
    if len(current) != len(set(current)):
        raise ValueError("Duplicate axiom targets")
    missing = set(old) - set(current)
    if missing:
        raise ValueError("Previously verified targets removed: " + repr(sorted(missing)))
    code = without_comments(specification)
    match = re.search(r"def OriginalTheoremTwoL1 : Prop :=(.*?)\ntheorem originalTheoremTwoL1_checked", code, re.S)
    if match is None:
        raise ValueError("Independent local-L1 source contract is missing")
    l1 = match.group(1)
    for required in ["LocallyIntegrableOn d.rawGenerator", "LocallyACMatrixOnIoi W 0", "∀ᵐ t", "fundamentalFlow W", "d.epsUV t"]:
        if required not in l1:
            raise ValueError("Missing L1 source requirement: " + required)
    if re.search(r"\b(?:Continuous|ContinuousOn|ContDiff|ContDiffOn)\b", l1):
        raise ValueError("The original L1 contract was strengthened to continuous coefficients")
    match = re.search(r"def ActualRetainedEnvironment : Prop :=(.*?)\ntheorem actualRetainedEnvironment_checked", code, re.S)
    if match is None:
        raise ValueError("Independent varying-BD-environment contract is missing")
    retained = match.group(1)
    for required in ["RawPositiveFrequencyBoundary", "massRatio^2+r^2", "modeEnvironment N t", "modeEnvironmentPeriodError N r t", "modeEnvironmentNoiseY W N", "fundamentalFlow W"]:
        if required not in retained:
            raise ValueError("Missing actual retained-environment requirement: " + required)


def verify(root: Path = ROOT) -> None:
    validate((root / "paper/history/AXIOM_TARGETS_v20.json").read_bytes(),
             json.loads((root / "paper/AXIOM_TARGETS.json").read_text()),
             (root / "Mukanov/Paper/ReviewV21Spec.lean").read_text())
    print("v21 source-scope guards OK: all 979 old targets retained; original L1 and varying BD contracts present")


if __name__ == "__main__":
    verify()

#!/usr/bin/env python3
"""Build and verify the Inflation library and its independent specifications."""
from __future__ import annotations
from pathlib import Path
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
IGNORED = {".lake", ".verification", ".git", "__pycache__"}


def package_paths(root: Path):
    """Visit package material without traversing dependency or build caches."""
    for directory, directories, files in os.walk(root, followlinks=False):
        directories[:] = sorted(name for name in directories if name not in IGNORED)
        for name in directories + sorted(files):
            yield Path(directory) / name


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_code(text: str) -> str:
    """Remove nested comments and string literals, preserving token separation."""
    result, i, depth = [], 0, 0
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                result.extend("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                result.extend("  ")
                i += 2
            else:
                result.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            result.extend("  ")
            i += 2
        elif pair == "--":
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            result.extend(" " * (end - i))
            i = end
        elif text[i] == '"':
            result.append(" ")
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    result.extend("  ")
                    i += 2
                elif text[i] == '"':
                    result.append(" ")
                    i += 1
                    break
                else:
                    result.append("\n" if text[i] == "\n" else " ")
                    i += 1
        else:
            result.append(text[i])
            i += 1
    if depth:
        raise ValueError("Unterminated Lean comment")
    return "".join(result)


def compact(text: str) -> str:
    return re.sub(r"\s+", "", lean_code(text))


def declaration(text: str, name: str) -> str:
    code = lean_code(text)
    pattern = r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|lemma|structure)\s+" + re.escape(name) + r"\b"
    hit = re.search(pattern, code)
    if hit is None:
        raise ValueError("Missing declaration " + name)
    rest = code[hit.start():]
    following = re.search(r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|lemma|structure|namespace|end)\b", rest[hit.end() - hit.start():])
    length = len(rest) if following is None else hit.end() - hit.start() + following.start()
    return re.sub(r"\s+", "", rest[:length])


def check_interfaces(root: Path, requirements: dict) -> int:
    for item in requirements["interfaces"]:
        text = (root / item["file"]).read_text()
        actual = hashlib.sha256(declaration(text, item["name"]).encode()).hexdigest()
        if actual != item["sha256"]:
            raise ValueError("Mathematical interface changed: " + item["name"])
    return len(requirements["interfaces"])


def check_modulation_source(root: Path, paper: dict) -> dict:
    """Require exact manuscript identity and complete, audited physical theorem interfaces."""
    if paper["pages"] != 28 or not paper["matching_tex_supplied"] or paper["manuscript_edited"]:
        raise ValueError("Expected the preserved 28-page PDF and matching TeX")
    for name, expected in paper["supplied_files"].items():
        if Path(name).is_absolute() or ".." in Path(name).parts:
            raise ValueError("Unexpected manuscript member path")
        if digest(root / "paper" / name) != expected:
            raise ValueError("Supplied manuscript member changed: " + name)
    text = (root / "paper/manuscript.tex").read_text()
    for label in ["thm:sech_modulation", "eq:sech_law", "app:sech", "eq:sech_finite_scale_bound"]:
        if "\\label{" + label + "}" not in text:
            raise ValueError("Current manuscript label missing: " + label)
    status = json.loads((root / "docs/ModulationStatus.json").read_text())
    if status["source_pdf_sha256"] != paper["sha256"]:
        raise ValueError("Proof status refers to a different manuscript")
    for name in ["full_source_theorem2_proved", "appendix_e_complete", "physical_outer_sech_limit_complete",
                 "model_specific_finite_scale_bound_complete", "physical_preparation_limit_complete",
                 "conditional_ordered_limit_complete", "equation66_remainder_complete",
                 "harmonic_envelope_error_complete"]:
        if status.get(name) is not True:
            raise ValueError("Completed proof component absent: " + name)
    for name in ["full_paper_complete", "hosted_CI_success_claimed", "numeric_fit_0043_proved"]:
        if status.get(name) is not False:
            raise ValueError("Claim exceeds the checked analytic scope: " + name)
    code = lean_code((root / "Inflation/Modulation/ConditionalCompletion.lean").read_text())
    if not re.search(r"(?m)^def AsymptoticModulationTheorem2\s*:\s*Prop", code):
        raise ValueError("Full source target must remain a separately stated proposition")
    typed = declaration(code, "theorem2_from_analytic_connection")
    if "(evidence:AnalyticConnectionEvidencerW)" not in typed:
        raise ValueError("The preserved conditional component lost its premise")
    req = json.loads((root / "Tests/requirements.json").read_text())
    mandatory = {
        ("Inflation/Cosmology.lean", "theorem2"),
        ("Inflation/Cosmology.lean", "theorem2_finite_scale"),
        ("Inflation/Cosmology.lean", "equation66_error"),
        ("Inflation/Cosmology.lean", "harmonic_envelope_error"),
        ("Tests/Theorem2Completion.lean", "PhysicalTheorem2Spec"),
        ("Tests/Theorem2Completion.lean", "EvidenceConstructionSpec"),
        ("Tests/Theorem2Completion.lean", "E29Spec"),
        ("Tests/FeatureRemainders.lean", "Equation66Spec"),
        ("Tests/FeatureRemainders.lean", "PolynomialKickErrorSpec"),
        ("Tests/FeatureRemainders.lean", "HarmonicEnvelopeSpec"),
        ("Inflation/Modulation/AnalyticConnectionConstruction.lean", "analytic_connection_evidence_exists"),
        ("Inflation/Modulation/AnalyticConnectionConstruction.lean", "actualNormalization_ne_zero"),
    }
    registered = {(item["file"], item["name"]) for item in req["interfaces"]}
    if not mandatory <= registered:
        raise ValueError("Missing completed full-type interface registration")
    check_interfaces(root, req)
    cosmology = (root / "Inflation/Cosmology.lean").read_text()
    expected = "theorem theorem2 : theorem2Statement := Modulation.physical_modulation_theorem"
    if declaration(cosmology, "theorem2") != compact(expected):
        raise ValueError("The public theorem does not prove the exact source target")
    direct = [
        ("Tests/Theorem2Completion.lean", "physical_theorem2_checked", "PhysicalTheorem2Spec", "Inflation.Cosmology.theorem2"),
        ("Tests/Theorem2Completion.lean", "e29_checked", "E29Spec", "@Inflation.Cosmology.theorem2_finite_scale"),
        ("Tests/FeatureRemainders.lean", "equation66_checked", "Equation66Spec", "@Inflation.Cosmology.equation66_error"),
        ("Tests/FeatureRemainders.lean", "harmonic_envelope_checked", "HarmonicEnvelopeSpec", "@Inflation.Cosmology.harmonic_envelope_error"),
    ]
    for file, name, full_type, proof in direct:
        expected = "theorem " + name + " : " + full_type + " := " + proof
        if declaration((root / file).read_text(), name) != compact(expected):
            raise ValueError("Independent full type is not applied directly: " + name)
    audit_required = {
        "Inflation.Cosmology.theorem2", "Inflation.Cosmology.theorem2_finite_scale",
        "Inflation.Cosmology.equation66_error", "Inflation.Cosmology.harmonic_envelope_error",
        "Inflation.Modulation.analytic_connection_evidence_exists",
        "Inflation.Modulation.actualNormalization_ne_zero",
        "Inflation.Modulation.actualAdjoint_gram_limits",
        "InflationTheorem2CompletionTests.physical_theorem2_checked",
        "InflationTheorem2CompletionTests.e29_checked",
        "InflationFeatureRemainderTests.equation66_checked",
        "InflationFeatureRemainderTests.harmonic_envelope_checked",
    }
    if not audit_required <= set(req["axiom_targets"]):
        raise ValueError("Completed theorem or full-type check missing from axiom audit")
    return {"current_manuscript_pages": 28, "supplied_manuscript_files": len(paper["supplied_files"]),
            "full_source_theorem2_proved": True, "physical_preparation_limit_complete": True,
            "physical_outer_sech_limit_complete": True, "model_specific_finite_scale_bound_complete": True,
            "equation66_remainder_complete": True, "harmonic_envelope_error_complete": True,
            "conditional_ordered_limit_complete": True, "independent_direct_application_tests": len(direct)}


def check_source(root: Path = ROOT) -> dict:
    req = json.loads((root / "Tests/requirements.json").read_text())
    for name, expected in req["pins"].items():
        if digest(root / name) != expected:
            raise ValueError("Pinned dependency configuration changed: " + name)
    paper = json.loads((root / "paper/source.json").read_text())
    if paper["sha256"] != req["manuscript_sha256"] or digest(root / "paper/manuscript.pdf") != paper["sha256"]:
        raise ValueError("Manuscript identity mismatch")
    modulation = check_modulation_source(root, paper)
    count = check_interfaces(root, req)
    sources = sorted((root / "Inflation").rglob("*.lean")) + [root / "Inflation.lean"]
    graph = {}
    forbidden = re.compile(r"(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern)(?!\w)")
    for path in sources:
        if path.is_symlink():
            raise ValueError("Project sources must be ordinary files")
        code = lean_code(path.read_text())
        hit = forbidden.search(code)
        if hit:
            raise ValueError("Unverified proof escape in " + str(path.relative_to(root)) + ": " + hit[0])
        if re.search(r"^\s*#(?:eval|check|print)", code, re.M):
            raise ValueError("Display or evaluation command in public library")
        module = str(path.relative_to(root).with_suffix("")).replace(os.sep, ".")
        dependencies = re.findall(r"(?m)^\s*import\s+([\w.]+)", code)
        if any(x.startswith("Tests") for x in dependencies):
            raise ValueError("The public library imports a test")
        for dep in dependencies:
            if not dep.startswith(("Inflation.", "Mathlib", "Lean", "Batteries", "Std")) and dep != "Inflation":
                raise ValueError("Unregistered dependency: " + dep)
        graph[module] = [x for x in dependencies if x == "Inflation" or x.startswith("Inflation.")]
    seen, visiting = set(), set()
    def visit(module: str) -> None:
        if module in visiting:
            raise ValueError("Cyclic module dependency: " + module)
        if module in seen:
            return
        if module not in graph:
            raise ValueError("Missing module: " + module)
        visiting.add(module)
        for dep in graph[module]:
            visit(dep)
        visiting.remove(module)
        seen.add(module)
    visit("Inflation")
    if seen != set(graph):
        raise ValueError("Unreachable library modules: " + repr(sorted(set(graph) - seen)))
    for path in package_paths(root):
        rel = path.relative_to(root)
        if any(part in IGNORED for part in rel.parts):
            continue
        if path.is_symlink():
            raise ValueError("Symlink in package: " + str(rel))
        if path.is_file() and (path.suffix in {".olean", ".ilean", ".pyc", ".zip"} or path.name == ".DS_Store"):
            raise ValueError("Generated or nested archive file in package: " + str(rel))
    tests = sorted((root / "Tests").glob("*.lean"))
    for path in tests:
        hit = forbidden.search(lean_code(path.read_text()))
        if hit:
            raise ValueError("Unverified test proof in " + str(path.relative_to(root)))
    return {"library_modules": len(sources), "test_modules": len(tests), "interfaces": count, "manuscript_sha256": paper["sha256"], "acyclic": True, "modulation": modulation}


def audit_axioms(text: str, targets: list[str]) -> dict:
    if text.count("AXIOMS_BEGIN") != 1 or text.count("AXIOMS_END") != 1 or text.index("AXIOMS_BEGIN") >= text.index("AXIOMS_END"):
        raise ValueError("Incomplete axiom output")
    body = text.split("AXIOMS_BEGIN", 1)[1].split("AXIOMS_END", 1)[0]
    if re.search(r"\berror(?:\(|:)|\bsorryAx\b", text):
        raise ValueError("Lean error in axiom inspection")
    found = []
    pattern = r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for hit in re.finditer(pattern, body, re.S):
        raw = re.sub(r"\.\{[^{}]*\}", "", hit[2] or "")
        axioms = {x.strip() for x in raw.split(",") if x.strip()}
        if not axioms <= ALLOWED_AXIOMS:
            raise ValueError("Unapproved axiom dependency: " + hit[1])
        found.append(hit[1])
    if len(found) != len(set(found)) or set(found) != set(targets):
        raise ValueError("Missing, duplicated or substituted axiom targets")
    return {"targets": len(found), "allowed_axioms": sorted(ALLOWED_AXIOMS)}


def regression_checks(root: Path = ROOT) -> int:
    """Exercise the guards with small failing examples, without editing sources."""
    good = "AXIOMS_BEGIN\n'A' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]\nAXIOMS_END"
    audit_axioms(good, ["A"])
    failures = [good.replace("propext", "unprovedOracle"), good.replace("'A'", "'B'"),
                good.replace("AXIOMS_END", ""), good.replace("propext", "sorryAx")]
    for bad in failures:
        try:
            audit_axioms(bad, ["A"])
        except ValueError:
            continue
        raise ValueError("Axiom guard accepted an invalid audit")
    text = "def Criterion : Prop := ∀ t : ℝ, t ≤ 0 → t ≤ 1\ntheorem checkCriterion : Criterion := by linarith\n"
    reference = declaration(text, "Criterion")
    mutations = [text.replace("t ≤ 0", "t < 0"), text.replace("∀ t : ℝ, t ≤ 0 → t ≤ 1", "True"),
                 text.replace("t ≤ 0 →", "t ≤ 1 → t ≤ 0 →")]
    if any(declaration(bad, "Criterion") == reference for bad in mutations):
        raise ValueError("Interface guard missed a changed mathematical statement")
    source_checks = [
        ("Tests/TheoremStatements.lean", "Theorem1Spec", "Matrix.det data.X≤0", "Matrix.det data.X<0"),
        ("Tests/TheoremStatements.lean", "Theorem2Spec", "C*d.epsUV t", "C*(d.epsUV t+1)"),
        ("Tests/TheoremStatements.lean", "Theorem2Spec", "(∀ VE : Mat2,VE.PosSemidef →", "(∀ VE : Mat2,VE.PosSemidef → False →"),
        ("Inflation/Ultraviolet/PositiveFrequency.lean", "GeneralUVPositiveFrequencyBoundary", "LocallyACPositiveModes M ∧", "LocallyACPositiveModes M ∧ modeCovariance (M 1)=0 ∧"),
        ("Tests/Regression.lean", "rank_one_boundary", "Matrix.det Phi.X = 0", "Matrix.det Phi.X < 0"),
        ("Inflation/Ultraviolet/Tails.lean", "UltravioletData.epsUV", "d.epsOsc t+d.epsRem t+d.epsTurn t", "d.epsOsc t+d.epsRem t+d.epsTurn t+1"),
    ]
    for file, name, old, new in source_checks:
        text = (root / file).read_text()
        if old not in text:
            raise ValueError("Regression fixture no longer matches " + name)
        changed = text.replace(old, new, 1)
        if declaration(changed, name) == declaration(text, name):
            raise ValueError("Semantic interface guard missed a change in " + name)
    feature_checks = [
        ("ExactVarianceSpec", "V.transpose=V", "V.transpose=V ∧ V (0,0) (1,0)=0"),
        ("ExactVarianceSpec", "-2*g", "-g"),
        ("AmplitudeBoundsSpec", "0<rowSq u+rowSq v", "0≤rowSq u+rowSq v"),
        ("MeanSpec", "/Real.pi=1/2", "/Real.pi=0"),
        ("LogarithmicPeriodSpec", "r ≠ 0", "0<r"),
        ("CorrelatedBDSpec", "symplecticVacuumCovariance (W t)", "(1/2:ℝ) • (1:Mat4)"),
    ]
    feature_text = (root / "Tests/FeatureResponse.lean").read_text()
    for name, old, new in feature_checks:
        original = declaration(feature_text, name)
        if old not in feature_text:
            raise ValueError("Feature regression fixture changed: " + name)
        mutated = feature_text.replace(old, new)
        if declaration(mutated, name) == original:
            raise ValueError("Feature guard missed a changed source claim: " + name)
    modulation_checks = [
        ("GammaRatioSpec", "r ≠ 0", "0 < r"),
        ("GammaRatioSpec", "Real.exp (Real.pi*r/2)", "Real.exp (-Real.pi*r/2)"),
        ("InvariantLipschitzSpec", "w ≠ 0", "w (0,0) ≠ 0"),
        ("UnconditionalInnerLimitSpec", "∀ ell>0", "∀ ell>1"),
        ("ConditionalOrderedLimitSpec", "(𝓝[>] (0:ℝ))", "atTop"),
        ("ConditionalOrderedLimitSpec", "AnalyticConnectionEvidence r W", "Nonempty (AnalyticConnectionEvidence r W)"),
        ("FourierMomentDerivativeSpec", "Integrable h endpointMeasure", "Continuous h"),
        ("ActualCharacteristicSpec", "z*(z-3)", "z*(z-2)"),
        ("NormalizedSechSpec", "Real.pi*|r|/2", "Real.pi*r/2"),
        ("FullTheorem2SourceSpec", "0 ≤ m", "0 < m"),
    ]
    text = (root / "Tests/Modulation.lean").read_text()
    for name, old, new in modulation_checks:
        original = declaration(text, name)
        if compact(old) not in original:
            raise ValueError("Modulation fixture changed: " + name)
        changed = text.replace(old, new)
        if declaration(changed, name) == original:
            raise ValueError("Modulation guard missed a mathematical change: " + name)
    completion_checks = [
        ("Tests/Theorem2Completion.lean", "PhysicalTheorem2Spec", "r ≠ 0", "0 < r"),
        ("Tests/Theorem2Completion.lean", "PhysicalTheorem2Spec", "0 ≤ m", "0 < m"),
        ("Tests/Theorem2Completion.lean", "PhysicalTheorem2Spec", "(𝓝[>] (0:ℝ))", "atTop"),
        ("Tests/Theorem2Completion.lean", "PhysicalTheorem2Spec", "∀ ell>0", "∀ ell>1"),
        ("Tests/Theorem2Completion.lean", "EvidenceConstructionSpec", "Nonempty (AnalyticConnectionEvidence r W)", "AnalyticConnectionEvidence r W → True"),
        ("Tests/Theorem2Completion.lean", "E29Spec", "gamma<decayGap r m", "gamma<decayGap r m/2"),
        ("Tests/Theorem2Completion.lean", "E29Spec", "∃ C1 C2 ell0 t0 : ℝ", "∀ ell : ℝ,∃ C1 C2 ell0 t0 : ℝ"),
        ("Tests/Theorem2Completion.lean", "E29Spec", "C1/t+C2*ell^gamma", "C1/t+C2*ell^(gamma/2)"),
        ("Tests/Theorem2Completion.lean", "E29Spec", "t0≤t →", "t0≤t → t=ell⁻¹ →"),
        ("Tests/Theorem2Completion.lean", "NormalizationNonzeroSpec", "r ≠ 0 →", "r ≠ 0 → actualNormalization r m ≠ 0 →"),
        ("Tests/FeatureRemainders.lean", "Equation66Spec", "symplecticVacuumCovariance (W t)", "(1/2:ℝ) • (1:Mat4)"),
        ("Tests/FeatureRemainders.lean", "Equation66Spec", "g^2*", "0*"),
        ("Tests/FeatureRemainders.lean", "Equation66Spec", "|g|≤G", "g=0"),
        ("Tests/FeatureRemainders.lean", "Equation66Spec", "0<((fundamentalFlow", "0≤((fundamentalFlow"),
        ("Tests/FeatureRemainders.lean", "PolynomialKickErrorSpec", "(|g|+g^2)", "|g|"),
        ("Tests/FeatureRemainders.lean", "HarmonicEnvelopeSpec", "rowInvariant (observeRow (W ell))/2", "sech (Real.pi*|r|/2)/2"),
        ("Tests/FeatureRemainders.lean", "UniformEnvelopeSpec", "∃ C t0 : ℝ", "∀ ell : ℝ,∃ C t0 : ℝ"),
        ("Inflation/Cosmology.lean", "theorem2", "theorem theorem2 : theorem2Statement", "theorem theorem2 (oracle : theorem2Statement) : theorem2Statement"),
        ("Inflation/Modulation/PhysicalFeatureRemainder.lean", "physicalFeatureSignal", "symplecticVacuumCovariance (W t)", "(1/2:ℝ) • (1:Mat4)"),
        ("Inflation/Modulation/ScaledAdjoint.lean", "actualNormalization", "physicalMassSq r m*physicalFourierJet r m 1 0/r^2", "1"),
    ]
    for file, name, old, new in completion_checks:
        text = (root / file).read_text()
        if compact(old) not in declaration(text, name):
            raise ValueError("Completion regression fixture changed: " + name)
        if declaration(text.replace(old, new), name) == declaration(text, name):
            raise ValueError("Completion guard missed altered quantifiers or model data: " + name)
    return (1 + len(failures) + len(mutations) + len(source_checks) + len(feature_checks)
            + len(modulation_checks) + len(completion_checks))


def inventory(root: Path) -> dict[str, str]:
    return {str(p.relative_to(root)): digest(p) for p in sorted(package_paths(root))
            if p.is_file() and not any(x in IGNORED for x in p.relative_to(root).parts)}


def main() -> int:
    os.chdir(ROOT)
    summary = check_source()
    summary["guard_regressions"] = regression_checks()
    before = inventory(ROOT)
    req = json.loads((ROOT / "Tests/requirements.json").read_text())
    out = ROOT / ".verification" / time.strftime("%Y%m%dT%H%M%S")
    out.mkdir(parents=True, exist_ok=False)
    checks = []
    commands = [("library", ["lake", "build"]),
                ("specifications", ["lake", "build", "Tests.TheoremStatements", "Tests.Regression", "Tests.FeatureResponse", "Tests.Modulation", "Tests.Theorem2Completion", "Tests.FeatureRemainders", "Tests.Axioms"]),
                ("axioms", ["lake", "env", "lean", "Tests/Axioms.lean"])]
    for name, command in commands:
        started = time.monotonic()
        log = out / (name + ".log")
        print("Checking " + name, flush=True)
        with log.open("wb") as stream:
            process = subprocess.Popen(command, stdout=stream, stderr=subprocess.STDOUT, start_new_session=True)
            try:
                code = process.wait(timeout=7200)
            except subprocess.TimeoutExpired:
                if hasattr(os, "killpg"):
                    os.killpg(process.pid, signal.SIGTERM)
                else:
                    process.terminate()
                code = 124
        checks.append({"name": name, "command": command, "exit_code": code,
                       "seconds": round(time.monotonic() - started, 3), "log_sha256": digest(log)})
        if code != 0:
            print(log.read_text()[-18000:])
            print("Verification stopped. See " + str(log.relative_to(ROOT)))
            return code
    summary["axioms"] = audit_axioms((out / "axioms.log").read_text(), req["axiom_targets"])
    after = inventory(ROOT)
    if before != after:
        raise ValueError("Package source changed during verification")
    missing = [str(p.relative_to(ROOT)) for p in [ROOT / "Inflation.lean", *sorted((ROOT / "Inflation").rglob("*.lean")), *sorted((ROOT / "Tests").glob("*.lean"))]
               if not (ROOT / ".lake/build/lib/lean" / p.relative_to(ROOT).with_suffix(".olean")).exists()]
    if missing:
        raise ValueError("Some project sources were not built: " + repr(missing))
    summary.update({"passed": True, "checks": checks, "source_unchanged": True,
                    "source_inventory_sha256": hashlib.sha256(json.dumps(before, sort_keys=True).encode()).hexdigest(),
                    "external_dependency_cache_may_be_reused": True})
    (out / "result.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        print("Verification failed: " + str(exc), file=sys.stderr)
        raise SystemExit(1)

#!/usr/bin/env python3
"""Build and verify the Inflation library and its independent specifications."""
from __future__ import annotations
from datetime import date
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


def check_manuscript(root: Path, paper: dict) -> dict:
    """Validate the scholarly source and the independent public specifications."""
    requirements = json.loads((root / "Tests/requirements.json").read_text())
    if paper.get("schema_version") != 1:
        raise ValueError("Unsupported manuscript registration schema")
    if type(paper.get("pages")) is not int or paper["pages"] <= 0:
        raise ValueError("Manuscript registration requires a positive page count")
    if not isinstance(paper.get("date"), str):
        raise ValueError("Manuscript source date must use ISO format")
    date.fromisoformat(paper["date"])
    if not isinstance(paper.get("title"), str) or not paper["title"].strip():
        raise ValueError("Manuscript title is required")
    authors = paper.get("authors")
    if (not isinstance(authors, list) or not authors
            or any(not isinstance(name, str) or not name.strip() for name in authors)
            or len(authors) != len(set(authors))):
        raise ValueError("Manuscript authors must be a nonempty ordered list")
    if digest(root / "paper/manuscript.pdf") != paper["sha256"]:
        raise ValueError("Manuscript PDF fingerprint changed")
    if paper["sources"].get("manuscript.pdf") != paper["sha256"]:
        raise ValueError("Manuscript PDF entries disagree")
    for name, expected in paper["sources"].items():
        if Path(name).is_absolute() or ".." in Path(name).parts:
            raise ValueError("Unexpected manuscript source path")
        if digest(root / "paper" / name) != expected:
            raise ValueError("Manuscript source fingerprint changed: " + name)
    tex = (root / "paper/manuscript.tex").read_text()
    tex = re.sub(r"(?m)(?<!\\)%.*$", "", tex)
    title = re.search(r"\\title\s*\{([^{}]*)\}", tex)
    normalize = lambda value: " ".join(value.split())
    if title is None or normalize(title[1]) != normalize(paper["title"]):
        raise ValueError("Manuscript title differs from its TeX source")
    tex_authors = [normalize(name) for name in re.findall(r"\\author\s*\{([^{}]*)\}", tex)]
    if tex_authors != [normalize(name) for name in authors]:
        raise ValueError("Manuscript authors differ from their TeX source")
    for item in paper["results"]:
        if "\\label{" + item["label"] + "}" not in tex:
            raise ValueError("Manuscript label missing: " + item["label"])
    requirements = json.loads((root / "Tests/requirements.json").read_text())
    if paper["results"] != requirements["paper_results"]:
        raise ValueError("Paper-to-declaration map changed")
    check_interfaces(root, requirements)
    code = lean_code((root / "Inflation/Modulation/OrderedLimit.lean").read_text())
    if not re.search(r"(?m)^def AsymptoticModulationLaw\s*:\s*Prop", code):
        raise ValueError("The complete ordered law must have its independent statement")
    if "(evidence:ConnectionDatarW)" not in declaration(code, "ordered_modulation_limit_of_connection"):
        raise ValueError("The connection lemma lost its specified hypothesis")
    cosmology = (root / "Inflation/Cosmology.lean").read_text()
    expected = "theorem theorem2 : theorem2Statement := Modulation.physical_modulation_theorem"
    if declaration(cosmology, "theorem2") != compact(expected):
        raise ValueError("The public theorem must directly prove the complete source proposition")
    direct = [
        ("Tests/TheoremStatements.lean", "proposition1_specification", "Proposition1Spec", "@Inflation.Cosmology.proposition1"),
        ("Tests/TheoremStatements.lean", "ultraviolet_theorem_specification", "UltravioletTheoremSpec", "@Inflation.Cosmology.theorem1"),
        ("Tests/ModulationTheorem.lean", "physical_theorem2_checked", "PhysicalTheorem2Spec", "Inflation.Cosmology.theorem2"),
        ("Tests/ModulationTheorem.lean", "e29_checked", "E29Spec", "@Inflation.Cosmology.theorem2_finite_scale"),
        ("Tests/FeatureRemainders.lean", "equation66_checked", "Equation66Spec", "@Inflation.Cosmology.equation66_error"),
        ("Tests/FeatureRemainders.lean", "harmonic_envelope_checked", "HarmonicEnvelopeSpec", "@Inflation.Cosmology.harmonic_envelope_error"),
        ("Tests/RetainedEnvironment.lean", "retained_periodicity_checked", "RetainedPeriodicitySpec", "@Inflation.Cosmology.retained_environment_periodicity"),
        ("Tests/RetainedEnvironment.lean", "inverse_square_checked", "InverseSquareSpec", "@Inflation.Cosmology.retained_environment_inverse_square"),
        ("Tests/RetainedEnvironment.lean", "physical_period_rate_checked", "PhysicalPeriodRateSpec", "@Inflation.Cosmology.retained_environment_period_rate"),
        ("Tests/RetainedEnvironment.lean", "uniform_family_checked", "UniformFamilySpec", "@Inflation.Cosmology.uniform_environment_periodicity"),
    ]
    for file, name, specification, proof in direct:
        expected = "theorem " + name + " : " + specification + " := " + proof
        if declaration((root / file).read_text(), name) != compact(expected):
            raise ValueError("Independent specification must apply the public proof: " + name)
    required = {
        "Inflation.Cosmology.proposition1", "Inflation.Cosmology.theorem1",
        "Inflation.Cosmology.theorem2", "Inflation.Cosmology.theorem2_finite_scale",
        "Inflation.Cosmology.equation66_error", "Inflation.Cosmology.harmonic_envelope_error",
        "Inflation.Modulation.connection_data_exists", "Inflation.Modulation.actualNormalization_ne_zero",
        "Inflation.Modulation.actualAdjoint_gram_limits",
        "InflationModulationTests.physical_theorem2_checked", "InflationModulationTests.e29_checked",
        "InflationFeatureRemainderTests.equation66_checked", "InflationFeatureRemainderTests.harmonic_envelope_checked",
        "Inflation.Cosmology.retained_environment_periodicity",
        "Inflation.Cosmology.retained_environment_inverse_square",
        "Inflation.Cosmology.retained_environment_period_rate",
        "Inflation.Cosmology.uniform_environment_periodicity",
        "InflationRetainedEnvironmentTests.retained_periodicity_checked",
        "InflationRetainedEnvironmentTests.inverse_square_checked",
        "InflationRetainedEnvironmentTests.physical_period_rate_checked",
        "InflationRetainedEnvironmentTests.uniform_family_checked",
    }
    if not required <= set(requirements["axiom_targets"]):
        raise ValueError("A public theorem or supporting construction is absent from the audit")
    figure = json.loads((root / "docs/figures/source.json").read_text())
    if figure["manuscript_sha256"] != paper["sha256"]:
        raise ValueError("Figure provenance differs from the registered manuscript")
    if digest(root / figure["source"]) != figure["source_sha256"]:
        raise ValueError("Vector figure fingerprint changed")
    if digest(root / "docs/figures" / figure["image"]) != figure["image_sha256"]:
        raise ValueError("Rendered figure fingerprint changed")
    return {"pages": paper["pages"], "source_files": len(paper["sources"]),
            "independent_direct_specifications": len(direct), "paper_results": len(paper["results"])}


def check_source(root: Path = ROOT) -> dict:
    req = json.loads((root / "Tests/requirements.json").read_text())
    for name, expected in req["pins"].items():
        if digest(root / name) != expected:
            raise ValueError("Pinned dependency configuration changed: " + name)
    paper = json.loads((root / "paper/source.json").read_text())
    if digest(root / "paper/manuscript.pdf") != paper["sha256"]:
        raise ValueError("Manuscript identity mismatch")
    mathematics = check_manuscript(root, paper)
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
        if re.search(r"set_option\s+linter[\w.]*\s+false", code):
            raise ValueError("Project lint checks must remain enabled: " + str(path.relative_to(root)))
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
    return {"library_modules": len(sources), "test_modules": len(tests), "interfaces": count, "manuscript_sha256": paper["sha256"], "acyclic": True, "mathematics": mathematics}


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
        ("Tests/TheoremStatements.lean", "Proposition1Spec", "Matrix.det data.X≤0", "Matrix.det data.X<0"),
        ("Tests/TheoremStatements.lean", "UltravioletTheoremSpec", "C*d.epsUV t", "C*(d.epsUV t+1)"),
        ("Tests/TheoremStatements.lean", "UltravioletTheoremSpec", "(∀ VE : Mat2,VE.PosSemidef →", "(∀ VE : Mat2,VE.PosSemidef → False →"),
        ("Inflation/Ultraviolet/PositiveFrequency.lean", "GeneralUVPositiveFrequencyBoundary", "LocallyACPositiveModes M ∧", "LocallyACPositiveModes M ∧ modeCovariance (M 1)=0 ∧"),
        ("Tests/Regression.lean", "rank_one_boundary", "Matrix.det Phi.X = 0", "Matrix.det Phi.X < 0"),
        ("Inflation/Ultraviolet/Tails.lean", "UltravioletData.epsUV", "d.epsOsc t+d.epsRem t+d.epsTurn t", "d.epsOsc t+d.epsRem t+d.epsTurn t+1"),
    ]
    for file, name, old, new in source_checks:
        text = (root / file).read_text()
        original = declaration(text, name)
        if compact(old) not in original:
            raise ValueError("Regression fixture no longer matches " + name)
        if original.replace(compact(old), compact(new), 1) == original:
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
        if compact(old) not in original:
            raise ValueError("Feature regression fixture changed: " + name)
        if original.replace(compact(old), compact(new)) == original:
            raise ValueError("Feature guard missed a changed source claim: " + name)
    modulation_checks = [
        ("GammaRatioSpec", "r ≠ 0", "0 < r"),
        ("GammaRatioSpec", "Real.exp (Real.pi*r/2)", "Real.exp (-Real.pi*r/2)"),
        ("InvariantLipschitzSpec", "w ≠ 0", "w (0,0) ≠ 0"),
        ("UnconditionalInnerLimitSpec", "∀ ell>0", "∀ ell>1"),
        ("ConditionalOrderedLimitSpec", "(𝓝[>] (0:ℝ))", "atTop"),
        ("ConditionalOrderedLimitSpec", "ConnectionData r W", "Nonempty (ConnectionData r W)"),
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
        if original.replace(compact(old), compact(new)) == original:
            raise ValueError("Modulation guard missed a mathematical change: " + name)
    completion_checks = [
        ("Tests/ModulationTheorem.lean", "PhysicalTheorem2Spec", "r ≠ 0", "0 < r"),
        ("Tests/ModulationTheorem.lean", "PhysicalTheorem2Spec", "0 ≤ m", "0 < m"),
        ("Tests/ModulationTheorem.lean", "PhysicalTheorem2Spec", "(𝓝[>] (0:ℝ))", "atTop"),
        ("Tests/ModulationTheorem.lean", "PhysicalTheorem2Spec", "∀ ell>0", "∀ ell>1"),
        ("Tests/ModulationTheorem.lean", "EvidenceConstructionSpec", "Nonempty (ConnectionData r W)", "ConnectionData r W → True"),
        ("Tests/ModulationTheorem.lean", "E29Spec", "gamma<decayGap r m", "gamma<decayGap r m/2"),
        ("Tests/ModulationTheorem.lean", "E29Spec", "∃ C1 C2 ell0 t0 : ℝ", "∀ ell : ℝ,∃ C1 C2 ell0 t0 : ℝ"),
        ("Tests/ModulationTheorem.lean", "E29Spec", "C1/t+C2*ell^gamma", "C1/t+C2*ell^(gamma/2)"),
        ("Tests/ModulationTheorem.lean", "E29Spec", "t0≤t →", "t0≤t → t=ell⁻¹ →"),
        ("Tests/ModulationTheorem.lean", "NormalizationNonzeroSpec", "r ≠ 0 →", "r ≠ 0 → actualNormalization r m ≠ 0 →"),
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
        original = declaration(text, name)
        if original.replace(compact(old), compact(new)) == original:
            raise ValueError("Completion guard missed altered quantifiers or model data: " + name)
    retained_checks = [
        ("Tests/RetainedEnvironment.lean", "RetainedPeriodicitySpec", "d.epsUV t + retainedEnvironmentPeriodError W d.rInf t", "d.epsUV t"),
        ("Tests/RetainedEnvironment.lean", "RetainedPeriodicitySpec", "∃ C b : ℝ", "∀ t : ℝ, ∃ C b : ℝ"),
        ("Tests/RetainedEnvironment.lean", "InverseSquareSpec", "K ^ 2 / t ^ 2", "K ^ 2 / t"),
        ("Tests/RetainedEnvironment.lean", "InverseSquareSpec", "r ≠ 0", "0 < r"),
        ("Tests/RetainedEnvironment.lean", "PhysicalPeriodRateSpec", "C / t", "C"),
        ("Tests/RetainedEnvironment.lean", "UniformFamilySpec", "∃ C b : ℝ", "∀ p ∈ K, ∃ C b : ℝ"),
        ("Tests/RetainedEnvironment.lean", "UniformFamilySpec", "∀ x ∈ I, ∀ t ≥ b", "∀ x ∈ I, ∃ b : ℝ, ∀ t ≥ b"),
        ("Inflation/Gaussian/RetainedEnvironmentBounds.lean", "retainedEnvironmentCovariance", "block22 (symplecticVacuumCovariance (W t))", "block11 (symplecticVacuumCovariance (W t))"),
        ("Inflation/Gaussian/RetainedEnvironmentBounds.lean", "retainedFlowNoise", "retainedEnvironmentCovariance W t", "retainedEnvironmentCovariance W x"),
        ("Inflation/Gaussian/RetainedEnvironmentBounds.lean", "retainedEnvironmentPeriodError", "retainedEnvironmentEigenvalue W (periodShift r t)", "retainedEnvironmentEigenvalue W t"),
        ("Tests/RetainedEnvironment.lean", "VaryingNoiseSpec", "abs (1 - a) * abs (nuS - nuT)", "0"),
        ("Inflation/Ultraviolet/UniformFamily.lean", "UniformUVHypotheses", "normalizedInverse_bound", "removed_normalizedInverse_bound"),
        ("Inflation/Ultraviolet/UniformFamily.lean", "UniformUVHypotheses", "tailMajorant_tendsto", "removed_tailMajorant_tendsto"),
        ("Inflation/Ultraviolet/UniformFamily.lean", "UniformUVHypotheses", "rawODE", "removed_rawODE"),
    ]
    requirements = json.loads((root / "Tests/requirements.json").read_text())
    fingerprints = {(item["file"], item["name"]): item["sha256"] for item in requirements["interfaces"]}
    for file, name, old, new in retained_checks:
        original = declaration((root / file).read_text(), name)
        if compact(old) not in original:
            raise ValueError("Retained-environment fixture changed: " + name)
        altered = original.replace(compact(old), compact(new), 1)
        if hashlib.sha256(altered.encode()).hexdigest() == fingerprints[(file, name)]:
            raise ValueError("Retained-environment guard accepted altered model or quantifiers: " + name)
    paper = json.loads((root / "paper/source.json").read_text())
    metadata_mutations = [("pages", 0), ("date", "invalid-date"),
                          ("authors", list(reversed(paper["authors"]))),
                          ("title", "Unrelated manuscript"), ("sha256", "0" * 64)]
    for field, value in metadata_mutations:
        altered = dict(paper)
        altered[field] = value
        try:
            check_manuscript(root, altered)
        except ValueError:
            continue
        raise ValueError("Manuscript registration guard accepted changed " + field)
    return (1 + len(failures) + len(mutations) + len(source_checks) + len(feature_checks)
            + len(modulation_checks) + len(completion_checks) + len(retained_checks)
            + len(metadata_mutations))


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
                ("specifications", ["lake", "build", "Tests.TheoremStatements", "Tests.Regression", "Tests.FeatureResponse", "Tests.Modulation", "Tests.ModulationTheorem", "Tests.FeatureRemainders", "Tests.RetainedEnvironment", "Tests.Axioms"]),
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

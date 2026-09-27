#!/usr/bin/env python3
"""Fail-closed v30 scope and preservation guards, in addition to old guards.
The v29 release inventory is frozen by its independently recorded hash.
Only the enumerated integration/documentation files may change among its
380 entries. All original mathematics, manuscript, preparations and pins,
workflow and fixed old audit remain protected byte for byte.
"""
from pathlib import Path
import ast, hashlib, json, re
from audit_common import lean_code
from v30_audit import validate_sources, V30_BEGIN, V30_END

def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

V29_RECEIPT_SHA = "5eecde399f35965df54783063ef923499e7aef6124fe45e58586248a9c3b068e"
OLD_TARGETS_SHA = "26cd5f2aa5a3f3f922b2998fca41d93476817bfccccda832af9bcd5301b2f765"
ALLOWED_OLD_CHANGES = set(['Mukanov.lean', 'scripts/check_axioms.py', 'scripts/prepare_release_audit.py', 'scripts/check_proof_escapes.py', 'scripts/verify_release.py', 'README.md', 'FORMALIZATION_STATUS.md'])
FROZEN_VALIDATORS = {'validate_source': '3c5c3dc98dd33bbef0c96803e1b474b9ab6ad53b4f1bc183d533bfabee5d3262', 'validate': '4edd7b24c0e922f4db765218ccd59a14c247e744fffaa03dc9f1c690bd6c53aa'}
FROZEN_PROPOSITIONS = {'OriginalExponentialFamily': 'e12e6ac604090da01ea4e1c863b3f35db49aac489a4beb5b89e807c49f4fa4eb', 'OriginalExponentialKernelAndTotality': '8ce394f4caacfc123544b2cfdf89b853aae21813540e945915043d8391a0ab4e', 'OriginalConstructedDisplacement': '8c1f745eaa96689d58c397519c3caa24d9c954b70ebcbe62cc70c58015093a10', 'OriginalWeylConvention': 'b919418ca98a5f08a50a5b16f4471dc7ba76667c587172ab3c600a977105d64e', 'OriginalStrongContinuity': '270f29fb6b27d51eb393cef34b79d051e136d04f3bee998ea8c73ed2fc1e52a8', 'OriginalKrausExponentialAction': 'be2b9c01aad65fe7a3ea7820252c4547f2ee7eb0eb5fb3fdbc02c483bf334d09', 'OriginalAbsoluteKrausDyads': 'f4874aab9e40e802824a2cf28c27d6697c7e5fe8d4d439456d66909467e3bffe', 'OriginalSamePureLossDyad': '5c773dff60f910534e8d94af0722e068594ff0e9998043261a0e9335374a9299', 'OriginalTraceNormDyadDensity': '9ee7b25c7bb02d54576d1bc7224b1755aa18778798b9e979ac66783125197f3b', 'OriginalAllInputPureLossWeyl': '818575093b993c25e58b1cadb18d51c69a973ac0f12982e6f70551452363d293', 'OriginalPhysicalTimeNoRevival': '2595115526e9bd9a9c556f83234e638652d0b2d5253c3dbc026a0149446fbf8f'}
MODULES = ['Mukanov/Bosonic/Displacement.lean', 'Mukanov/Bosonic/DisplacementContinuity.lean', 'Mukanov/Bosonic/DisplacementLaws.lean', 'Mukanov/Bosonic/ExponentialTotality.lean', 'Mukanov/Bosonic/ExponentialTraceDensity.lean', 'Mukanov/Bosonic/ExponentialVectors.lean', 'Mukanov/Bosonic/PhysicalTimeDivisibility.lean', 'Mukanov/Bosonic/PureLossExponential.lean', 'Mukanov/Bosonic/PureLossExponentialCoefficients.lean', 'Mukanov/Bosonic/PureLossWeyl.lean', 'Mukanov/Bosonic/Weyl.lean', 'Mukanov/Paper/ReviewV30Spec.lean']
PENDING = (
    "unbounded_quadrature_generator_identification", "characteristic_function_uniqueness",
    "general_gaussian_ms_qsi_realization", "general_same_output_covariance_without_premise",
    "normalized_measure_prepare_including_rank_one", "general_eb_exact_zero_clock_equivalence",
    "quantitative_williamson_negativity", "general_positive_energy_coordinates",
    "integer_hankel_continuation", "full_finite_turn_action_geometry_jets",
    "original_ode_roots_interval_purity_numerical_figures", "full_paper_formalization")

def declared_targets(root: Path) -> set[str]:
    result = set()
    for name in MODULES:
        namespaces = []
        for line in lean_code((root/name).read_text(encoding="utf-8")).splitlines():
            s=line.strip()
            if s.startswith("namespace "):
                namespaces.append(s.split()[1])
            elif s.startswith("end "):
                if not namespaces or s.split()[1] != namespaces[-1]:
                    raise ValueError("Unexpected namespace close in "+name)
                namespaces.pop()
            else:
                m=re.match(r"(?:@\[.*?\]\s*)?(?:(?:noncomputable|private|protected)\s+)*(def|theorem|lemma|abbrev)\s+([\w]+)", s)
                if m:
                    target=".".join(namespaces+[m[2]])
                    if target in result: raise ValueError("Duplicate named declaration "+target)
                    result.add(target)
    return result

def check(root: Path) -> dict:
    receipt=root/"verification/review-v29-release/RESULT.json"
    if digest(receipt.read_bytes()) != V29_RECEIPT_SHA:
        raise ValueError("Frozen v29 release receipt changed")
    inventory=json.loads(receipt.read_text())["source_inputs"]
    if len(inventory) != 380: raise ValueError("Wrong v29 source inventory")
    protected = {p:h for p,h in inventory.items() if p not in ALLOWED_OLD_CHANGES}
    for p,h in protected.items():
        if digest((root/p).read_bytes()) != h:
            raise ValueError("Protected v29 input changed: "+p)
    if digest((root/"paper/AXIOM_TARGETS.json").read_bytes()) != OLD_TARGETS_SHA:
        raise ValueError("Original fixed audit manifest changed")
    checker=(root/"scripts/check_axioms.py").read_text()
    functions={n.name:digest(ast.get_source_segment(checker,n).encode())
               for n in ast.parse(checker).body if isinstance(n,ast.FunctionDef)
               and n.name in FROZEN_VALIDATORS}
    if functions != FROZEN_VALIDATORS: raise ValueError("Original audit validator changed")
    if json.loads((root/"paper/REVIEW_V30_MODULES.json").read_text()) != MODULES:
        raise ValueError("V30 module set changed")
    old,new=validate_sources(root)
    if len(old)!=1971 or len(new)!=106: raise ValueError("Fixed target counts changed")
    if new != declared_targets(root): raise ValueError("New named declarations differ from fixed targets")
    canonical="import Mukanov\n\n#eval IO.println \""+V30_BEGIN+"\"\n"
    canonical+="".join("#print axioms "+n+"\n" for n in sorted(new))
    canonical+="#eval IO.println \""+V30_END+"\"\n"
    if (root/"AxiomAuditV30.lean").read_text() != canonical:
        raise ValueError("New audit is not the exact fixed print-axioms program")
    spec=(root/"Mukanov/Paper/ReviewV30Spec.lean").read_text()
    props={m[1]:digest(re.sub(r"\s+"," ",lean_code(m[2])).strip().encode())
        for m in re.finditer(r"def (Original\w+) : Prop :=(.*?)\ntheorem ",spec,re.S)}
    if props != FROZEN_PROPOSITIONS: raise ValueError("Independent proposition weakened or changed")
    if "import Mukanov.Paper.ReviewV30Spec" not in lean_code((root/"Mukanov.lean").read_text()):
        raise ValueError("Independent specification is not rooted")
    acc=json.loads((root/"paper/REVIEW_V30_ACCEPTANCE.json").read_text())
    if any(acc.get("completed",{}).get(name) is not False for name in PENDING):
        raise ValueError("Pending general/original-paper obligation falsely marked complete")
    # Integration gates may not silently return to the old-only audit.
    prepare=lean_code((root/"scripts/prepare_release_audit.py").read_text())
    raw=(root/"scripts/prepare_release_audit.py").read_text()
    if not all(s in raw for s in ("AxiomAuditV30.lean", "check_v30_contracts", "test_v30_audit_guards.py", "test_v30_contract_guards.py")):
        raise ValueError("Mandatory v30 release gates missing")
    if not all(s in checker for s in ("validate_sources", "validate_combined")):
        raise ValueError("Combined kernel audit gate missing")
    return {"legacy_targets":len(old),"v30_targets":len(new),"total_targets":len(old)+len(new),
            "protected_v29_inputs":len(protected),"independent_propositions":len(props),
            "new_modules":len(MODULES),"full_paper_complete":False}

if __name__ == "__main__":
    print(json.dumps(check(Path.cwd()),indent=2))

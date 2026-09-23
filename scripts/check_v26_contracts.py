#!/usr/bin/env python3
"""Source-scope mutation guards for v26, separate from kernel checking."""
from pathlib import Path
import hashlib, json, re
from check_v21_contracts import without_comments
ROOT = Path(__file__).resolve().parents[1]
BASELINE_SHA256 = "5949e3ef7a730773168dd0c7843bb826c7aa15b3c5cbff7e75cbb00719169316"
NAMES = ["originalClosedSeparablePPT_checked", "originalPositiveExpansion_checked",
         "originalNoisyAllReferenceEB_checked", "originalSourceZeroEB_checked",
         "originalLocalPostprocessing_checked", "originalConcreteLossRealization_checked"]
SOURCE_FILES = ["FockTensor.lean", "Separability.lean", "SeparablePPT.lean",
                "PositiveDecomposition.lean", "ProductStates.lean", "PureLossEB.lean",
                "LocalChannels.lean", "PureLossLocal.lean"]

def validate(old: bytes, targets: list[str], specification: str,
             sources: dict[str, str], acceptance: dict) -> None:
    if hashlib.sha256(old).hexdigest() != BASELINE_SHA256:
        raise ValueError("Verified v25 baseline bytes changed")
    baseline = json.loads(old)
    if len(baseline) != 1528 or not set(baseline).issubset(targets):
        raise ValueError("All 1528 previous audit targets must remain")
    if len(targets) != len(set(targets)):
        raise ValueError("Duplicate audit target")
    for name in NAMES:
        if "Mukanov.PaperSpecV26." + name not in targets:
            raise ValueError("Independent contract is not in the full audit: " + name)
    code = without_comments(specification)
    for token in ["w (i,r)=x i*y r", "‖x‖=1 ∧ ‖y‖=1",
                  "T.val=rankOne ℂ w w", "closure (convexHull ℝ (literalProductStates ι κ))"]:
        if token not in code:
            raise ValueError("Literal closed separability lost: " + token)
    if "[Finite κ]" in code or "[Fintype κ]" in code:
        raise ValueError("Reference systems restricted to finite dimensions")
    def contract(name: str, end: str) -> str:
        m = re.search(r"def " + name + r" : Prop :=(.*?)\ntheorem " + end, code, re.S)
        if not m:
            raise ValueError("Missing independent contract: " + name)
        return m[1]
    checks = {
        "OriginalClosedSeparablePPT": ["(S : FockOperator (ι × κ))", "LiteralSeparable rho →",
            "∀ i j k l", "rho.val (ket (j,k))", "0≤S ∧ (IsFockTraceClass S", "Real.log (fockTraceNorm S)=0"],
        "OriginalPositiveExpansion": ["0≤rho.val → fockTrace rho.val=1", "HasSum",
            "rankOneOp (CFC.sqrt rho.val (ket i)) (CFC.sqrt rho.val (ket i))", "‖CFC.sqrt rho.val (ket i)‖^2", "closure (convexHull ℝ"],
        "OriginalNoisyAllReferenceEB": ["(he0 : 0≤eta) (he1 : eta≤1)", "∀ (κ : Type)",
            "0≤rho.val → fockTrace rho.val=1", "pureLoss eta he0 he1 rho", "↔ eta=0"],
        "OriginalSourceZeroEB": ["(n eta : ℝ) (hn : 0<n)", "∃ S : FockTraceClass",
            "pureLossDensity eta he0 he1 (sourceTMSV n hn)", "HasReferencePartialTranspose",
            "IsSelfAdjoint S.val ∧ fockTrace S.val=1", "Real.log (fockTraceNorm S.val)=0"],
        "OriginalLocalPostprocessing": ["(C : FockChannel ι μ) (D : FockChannel μ ν)",
            "∀ (κ : Type)", "D.tensor κ (C.tensor κ rho)", "fockTrace rho.val=1"],
        "OriginalConcreteLossRealization": ["∃ C : FockChannel ℕ ℕ", "C.map=pureLossLocal eta he0 he1",
            "C.tensor κ rho=pureLoss eta he0 he1 rho", "rightProduct y (C.map rho)",
            "C.IsEntanglementBreaking ↔ eta=0", "0<eta → ¬∃ D"],
    }
    for (name, tokens), end in zip(checks.items(), NAMES):
        body = contract(name, end)
        for token in tokens:
            if token not in body:
                raise ValueError("Source contract weakened: " + name + ": " + token)
    clean = {name: without_comments(text) for name, text in sources.items()}
    implementation = {
        "FockTensor.lean": ["x p.1 * y p.2", "product_rank_one_partial_transpose"],
        "Separability.lean": ["closedConvexHull ℝ (productPureStates ι κ)", "separable_bounded_witness_nonneg"],
        "SeparablePPT.lean": ["finitePTWitness", "boundedPairing", "finite_pt_witness_pairing",
            "finite_ket_tendsto", "separable_partial_transpose_nonneg", "selfadjoint_trace_one_log_norm"],
        "PositiveDecomposition.lean": ["CFC.sqrt T.val", "positive_rank_one_hasSum", "HasSum",
            "normalized_rank_one_weight", "closed_convex_hasSum"],
        "ProductStates.lean": ["density_mem_closedConvexHull_pure", "left_product_density_separable"],
        "PureLossEB.lean": ["pure_loss_zero_factorization", "pure_loss_zero_coefficient",
            "pure_loss_zero_separable", "source_tmsv_loss_not_separable", "pure_loss_zero_eb_threshold_sets"],
        "LocalChannels.lean": ["tensor_product :", "tensor_preserves_separable", "map_separable_of_product",
            "right_product_density_separable", "eb_postprocessing", "eb_revival_not_cpDivisible"],
        "PureLossLocal.lean": ["map := FockTraceClass.pureLossLocal eta he0 he1",
            "tensor := fun κ=>FockTraceClass.pureLoss eta he0 he1", "pure_loss_coefficient",
            "pure_loss_product_compatibility", "HasSum.unique"],
    }
    for name, tokens in implementation.items():
        for token in tokens:
            if token not in clean[name]:
                raise ValueError("Actual implementation bridge lost: " + name + ": " + token)
    fields = clean["LocalChannels.lean"].split("structure FockChannel", 1)[1].split("namespace FockChannel", 1)[0]
    if "IsSeparable" in fields or "IsEntanglementBreaking" in fields:
        raise ValueError("Separable/EB preservation cannot be an assumed channel field")
    for key in ["full_paper_complete", "general_Gaussian_all_reference_EB_proved",
                "Gaussian_matrix_clock_equals_operator_EB_clock_proved", "all_ODE_numerical_figure_claims_certified"]:
        if acceptance.get(key) is not False:
            raise ValueError("Unproved general/source scope promoted: " + key)
    if acceptance.get("maximum_new_hosted_runs_requested") != 1:
        raise ValueError("One consolidated hosted run is the release policy")

def verify(root: Path = ROOT) -> None:
    validate((root / "paper/history/AXIOM_TARGETS_v25.json").read_bytes(),
             json.loads((root / "paper/AXIOM_TARGETS.json").read_text()),
             (root / "Mukanov/Paper/ReviewV26Spec.lean").read_text(),
             {name: (root / "Mukanov/Bosonic" / name).read_text() for name in SOURCE_FILES},
             json.loads((root / "paper/REVIEW_V26_ACCEPTANCE.json").read_text()))
    print("v26 guards OK: all 1528 old targets; literal closed separability; bounded PT witness; actual loss all-reference EB and local tensor post-processing")
if __name__ == "__main__":
    verify()

#!/usr/bin/env python3
"""Independent source-scope guards for v27; not a substitute for Lean proofs."""
from pathlib import Path
import hashlib, json, re
from check_v21_contracts import without_comments
ROOT = Path(__file__).resolve().parents[1]
BASELINE_SHA256 = "0a6b1bb9758204b8e12cf5c117878203524c224c3288ffdd8b1556cf8eba1bad"
NAMES = ["originalHilbertSchmidtRows_checked", "originalFiniteEnergyQuadratures_checked",
         "originalIntrinsicCovariance_checked", "originalLossEnergyPreservation_checked",
         "originalNoisyCenteredCovariance_checked", "originalPositivePTMoments_checked",
         "originalHilbertSchmidtRowGram_checked", "originalMixedMomentsUniquePositive_checked"]
SOURCE_FILES = ["HilbertSchmidtRows.lean", "FockEnergy.lean", "FockLadderIndices.lean",
                "FiniteEnergyQuadratures.lean", "PureLossEnergy.lean", "QuadratureSymmetry.lean",
                "FiniteEnergyCovariance.lean", "HilbertSchmidtGram.lean", "CenteredNoisyCovariance.lean", "CovariancePositivity.lean"]

def validate(old: bytes, targets: list[str], specification: str,
             sources: dict[str, str], acceptance: dict) -> None:
    if hashlib.sha256(old).hexdigest() != BASELINE_SHA256:
        raise ValueError("Verified v26 audit baseline bytes changed")
    baseline = json.loads(old)
    if len(baseline) != 1648 or not set(baseline).issubset(targets):
        raise ValueError("All 1648 earlier audit targets must be retained")
    if len(targets) != len(set(targets)):
        raise ValueError("Duplicate audit target")
    for name in NAMES:
        if "Mukanov.PaperSpecV27." + name not in targets:
            raise ValueError("Independent contract absent from full kernel audit: " + name)
    code = without_comments(specification)
    if "((p.1:ℝ)+p.2+1)*(inner ℂ (ket p) (rho (ket p))).re" not in code:
        raise ValueError("Literal finite oscillator-energy weight lost")
    def contract(name, end):
        match = re.search(r"def " + name + r" : Prop :=(.*?)\ntheorem " + end, code, re.S)
        if not match:
            raise ValueError("Missing independent source contract: " + name)
        return match[1]
    checks = {
        "OriginalHilbertSchmidtRows": ["Summable (fun i=>‖r i‖^2)", "∃ A : FockSpace κ →L[ℂ] FockSpace ι",
            "A x i=inner ℂ (r i) x", "fockHSNorm A^2=∑' i,‖r i‖^2"],
        "OriginalFiniteEnergyQuadratures": ["0≤rho → LiteralFiniteEnergy rho", "∀ i x p",
            "F i x p=quadratureCoefficient i (CFC.sqrt rho x) p", "IsFockHilbertSchmidt (F i)"],
        "OriginalIntrinsicCovariance": ["∀ rho : FockDensity", "LiteralFiniteEnergy rho.operator",
            "HasFockCovariance rho.operator d V", "∀ i j,V i j=V j i", "∀ i,0≤V i i"],
        "OriginalLossEnergyPreservation": ["(he0 : 0≤eta) (he1 : eta≤1)", "0≤rho.val",
            "LiteralFiniteEnergy (pureLoss eta he0 he1 rho).val", "((p.1:ℝ)+p.2+1)"],
        "OriginalNoisyCenteredCovariance": ["(hn : 0<n) (he0 : 0<eta) (he1 : eta<1)",
            "pureLossDensity eta he0.le he1.le (sourceTMSV n hn)", "HasFockCovariance rho 0 V",
            "¬HasPureFockCovariance rho V", "HasReferencePartialTranspose rho T.val",
            "IsSelfAdjoint T.val ∧ fockTrace T.val=1", "0<Real.log (fockTraceNorm T.val)"],
        "OriginalPositivePTMoments": ["LiteralFiniteEnergy rho.operator", "rho.operator (ket (j,k))",
            "0≤T.val", "LiteralFiniteEnergy T.val", "HasFockNumberMoment T.val side n",
            "∃ d V,HasFockCovariance T.val d V"],
        "OriginalHilbertSchmidtRowGram": ["IsFockHilbertSchmidt A → IsFockHilbertSchmidt B",
            "Summable", "fockHSInner A B=fockHSInner B.adjoint A.adjoint"],
        "OriginalMixedMomentsUniquePositive": ["HasFockCovariance rho d V", "HasFockCovariance rho e W",
            "d=e ∧ V=W ∧ Matrix.PosSemidef V", "∀ x : (Fin 2 × Fin 2) → ℝ,0≤∑ i,∑ j,x i*V i j*x j"],
    }
    for (name, tokens), end in zip(checks.items(), NAMES):
        body = contract(name, end)
        for token in tokens:
            if token not in body: raise ValueError("Source contract weakened: " + name + ": " + token)
        if name == "OriginalFiniteEnergyQuadratures" and "HasPureFockCovariance" in body:
            raise ValueError("General finite-energy result restricted to pure covariance")
    clean = {name: without_comments(text) for name, text in sources.items()}
    bridges = {
        "HilbertSchmidtRows.lean": ["fockRowVector", "⟨fun i=>inner ℂ (r i) x,memℓp_gen", "fock_row_operator_adjoint_ket", "hs_adjoint"],
        "FockEnergy.lean": ["p.1+p.2+1", "Summable", "source_tmsv_both_number_moments", "reference_pt_finite_energy"],
        "FockLadderIndices.lean": ["fockRaise", "fockLower", "creation_coefficient_index", "fock_occupation_zero_of_not_range"],
        "FiniteEnergyQuadratures.lean": ["fockRowOperator", "annihilation_sqrt_rows_summable",
            "creation_sqrt_rows_summable", "HasFiniteFockEnergy rho", "∀ i x,HasQuadratureImage", "positive_pt_quadrature_images"],
        "PureLossEnergy.lean": ["pureLossIndexEquiv", "pure_loss_weight_sum_fin", "pure_loss_coefficient",
            "pure_loss_energy_bound", "prod_fiberwise", "source_tmsv_loss_energy"],
        "QuadratureSymmetry.lean": ["(lp.summable_inner psi b).hasSum", "(lp.summable_inner a phi).hasSum", "fock_raise_injective", "ladder_image_pairing",
            "quadrature_on_sqrt_mean_real", "Complex.imCLM.map_tsum"],
        "FiniteEnergyCovariance.lean": ["centeredDensityQuadrature", "densityQuadratureMean",
            "centered_density_quadrature_mean", "finite_energy_density_covariance", "positive_pt_intrinsic_covariance"],
        "HilbertSchmidtGram.lean": ["hs_entry_inner_summable", "Summable.of_norm", "hs.tsum_comm", "density_sqrt_row_gram"],
        "CenteredNoisyCovariance.lean": ["annihilation_mean_zero_of_no_adjacent", "pure_loss_coefficient",
            "source_tmsv_loss_centered_covariance", "tmsv_loss_output_not_pure_covariance"],
        "CovariancePositivity.lean": ["Matrix.posSemidef_gram", "hsColumns", "mixed_fock_mean_unique",
            "quadrature_image_unique", "density_sqrt_hs_inner", "finite_energy_complex_moment_posSemidef"],
    }
    for name, tokens in bridges.items():
        for token in tokens:
            if token not in clean[name]: raise ValueError("Actual operator bridge lost: " + name + ": " + token)
    for key in ["full_paper_complete", "explicit_Gaussian_XY_covariance_law_proved",
                "general_Gaussian_all_reference_EB_proved", "Gaussian_matrix_clock_equals_operator_EB_clock_proved",
                "all_ODE_numerical_figure_claims_certified", "canonical_CCR_uncertainty_identification_proved"]:
        if acceptance.get(key) is not False:
            raise ValueError("Unproved original-paper scope promoted: " + key)
    if acceptance.get("maximum_new_hosted_runs_requested") != 1:
        raise ValueError("Only one consolidated hosted run is authorized by the release policy")

def verify(root: Path = ROOT) -> None:
    validate((root / "paper/history/AXIOM_TARGETS_v26.json").read_bytes(),
             json.loads((root / "paper/AXIOM_TARGETS.json").read_text()),
             (root / "Mukanov/Paper/ReviewV27Spec.lean").read_text(),
             {name: (root / "Mukanov/Bosonic" / name).read_text() for name in SOURCE_FILES},
             json.loads((root / "paper/REVIEW_V27_ACCEPTANCE.json").read_text()))
    print("v27 guards OK: 1648 old targets; literal finite energy; whole-range HS quadratures; actual noisy mixed covariance; positive-PT domains")

if __name__ == "__main__":
    verify()

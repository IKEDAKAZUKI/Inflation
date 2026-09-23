#!/usr/bin/env python3
"""Mutation tests for v27 scope contracts, separate from Lean target counts."""
from pathlib import Path
import json, unittest
from check_v27_contracts import validate, NAMES, SOURCE_FILES

class SourceScopeV27Guards(unittest.TestCase):
    def setUp(self):
        self.old = Path('paper/history/AXIOM_TARGETS_v26.json').read_bytes()
        self.targets = json.loads(Path('paper/AXIOM_TARGETS.json').read_text())
        self.spec = Path('Mukanov/Paper/ReviewV27Spec.lean').read_text()
        self.sources = {n: (Path('Mukanov/Bosonic') / n).read_text() for n in SOURCE_FILES}
        self.acceptance = json.loads(Path('paper/REVIEW_V27_ACCEPTANCE.json').read_text())
    def check(self):
        validate(self.old, self.targets, self.spec, self.sources, self.acceptance)
    def reject_spec(self, old, new):
        self.assertIn(old, self.spec)
        self.spec = self.spec.replace(old, new, 1)
        with self.assertRaises(ValueError): self.check()
    def reject_source(self, file, old, new):
        self.assertIn(old, self.sources[file])
        self.sources[file] = self.sources[file].replace(old, new, 1)
        with self.assertRaises(ValueError): self.check()
    def test_current(self): self.check()
    def test_changed_baseline(self):
        self.old += b' '
        with self.assertRaises(ValueError): self.check()
    def test_old_target_removed(self):
        self.targets.remove(json.loads(self.old)[0])
        with self.assertRaises(ValueError): self.check()
    def test_duplicate_target(self):
        self.targets.append(self.targets[0])
        with self.assertRaises(ValueError): self.check()
    def test_contract_missing(self):
        self.targets.remove('Mukanov.PaperSpecV27.' + NAMES[0])
        with self.assertRaises(ValueError): self.check()
    def test_energy_weight_lost(self):
        self.reject_spec('((p.1:ℝ)+p.2+1)*(inner ℂ (ket p) (rho (ket p))).re',
                         '(inner ℂ (ket p) (rho (ket p))).re')
    def test_whole_range_restricted(self):
        self.reject_spec('∀ i x p,F i x p', '∀ i p,F i (ket p) p')
    def test_density_root_replaced(self):
        self.reject_spec('quadratureCoefficient i (CFC.sqrt rho x) p', 'quadratureCoefficient i x p')
    def test_hilbert_schmidt_domain_lost(self):
        self.reject_spec('∀ i,IsFockHilbertSchmidt (F i)', '∀ i,True')
    def test_energy_assumption_lost(self):
        self.reject_spec('0≤rho → LiteralFiniteEnergy rho', '0≤rho → IsFockTraceClass rho')
    def test_noisy_interval_restricted_to_unitary(self):
        self.reject_spec('(he0 : 0<eta) (he1 : eta<1)', '(he0 : eta=1) (he1 : eta≤1)')
    def test_noisy_source_replaced(self):
        self.reject_spec('pureLossDensity eta he0.le he1.le (sourceTMSV n hn)',
                         'sourceTMSV n hn')
    def test_mixed_predicate_replaced_by_pure(self):
        self.reject_spec('HasFockCovariance rho 0 V', 'HasPureFockCovariance rho V')
    def test_pure_predicate_not_rejected(self):
        self.reject_spec('¬HasPureFockCovariance rho V', 'True')
    def test_positive_pt_assumption_lost(self):
        self.reject_spec('rho.operator (ket (j,k)))) → 0≤T.val',
                         'rho.operator (ket (j,k)))) → True')
    def test_actual_rows_replaced(self):
        self.reject_source('HilbertSchmidtRows.lean', '⟨fun i=>inner ℂ (r i) x,memℓp_gen', '⟨fun i=>0,memℓp_gen')
    def test_energy_control_replaced_by_trace(self):
        self.reject_source('FockEnergy.lean', 'p.1+p.2+1', '1')
    def test_actual_kraus_bridge_lost(self):
        self.reject_source('PureLossEnergy.lean', 'pure_loss_coefficient', 'unproved_moment_rule')
    def test_moment_reality_assumed(self):
        self.reject_source('QuadratureSymmetry.lean', '(lp.summable_inner psi b).hasSum', 'assumed_reality')
    def test_root_gram_bridge_lost(self):
        self.reject_source('HilbertSchmidtGram.lean', 'density_sqrt_row_gram', 'unrelated_gram')
    def test_full_paper_not_promoted(self):
        self.acceptance['full_paper_complete'] = True
        with self.assertRaises(ValueError): self.check()
    def test_covariance_existence_not_XY_formula(self):
        self.acceptance['explicit_Gaussian_XY_covariance_law_proved'] = True
        with self.assertRaises(ValueError): self.check()
    def test_general_eb_not_promoted(self):
        self.acceptance['general_Gaussian_all_reference_EB_proved'] = True
        with self.assertRaises(ValueError): self.check()
    def test_original_numerics_not_promoted(self):
        self.acceptance['all_ODE_numerical_figure_claims_certified'] = True
        with self.assertRaises(ValueError): self.check()
    def test_only_one_hosted_request(self):
        self.acceptance['maximum_new_hosted_runs_requested'] = 2
        with self.assertRaises(ValueError): self.check()

    def test_full_matrix_positivity_not_just_diagonal(self):
        self.reject_spec('d=e ∧ V=W ∧ Matrix.PosSemidef V', 'd=e ∧ V=W ∧ (∀ i,0≤V i i)')
    def test_distinct_means_not_assumed_equal(self):
        self.reject_spec('HasFockCovariance rho e W', 'HasFockCovariance rho d W')
    def test_actual_complex_moment_gram_not_removed(self):
        self.reject_source('CovariancePositivity.lean', 'finite_energy_complex_moment_posSemidef', 'unconnected_covariance')
    def test_gram_positivity_not_canonical_uncertainty(self):
        self.acceptance['canonical_CCR_uncertainty_identification_proved'] = True
        with self.assertRaises(ValueError): self.check()

if __name__ == '__main__':
    unittest.main()

#!/usr/bin/env python3
"""Mutation regressions for source scope; these are not Lean proof counts."""
from pathlib import Path
import json, unittest
from check_v26_contracts import validate, NAMES, SOURCE_FILES

class SourceScopeV26Guards(unittest.TestCase):
    def setUp(self):
        self.old = Path('paper/history/AXIOM_TARGETS_v25.json').read_bytes()
        self.targets = json.loads(Path('paper/AXIOM_TARGETS.json').read_text())
        self.spec = Path('Mukanov/Paper/ReviewV26Spec.lean').read_text()
        self.sources = {n: (Path('Mukanov/Bosonic') / n).read_text() for n in SOURCE_FILES}
        self.acceptance = json.loads(Path('paper/REVIEW_V26_ACCEPTANCE.json').read_text())
    def check(self):
        validate(self.old, self.targets, self.spec, self.sources, self.acceptance)
    def reject_spec(self, old, new):
        self.assertIn(old, self.spec)
        self.spec = self.spec.replace(old, new, 1)
        with self.assertRaises(ValueError): self.check()
    def reject_source(self, name, old, new):
        self.assertIn(old, self.sources[name])
        self.sources[name] = self.sources[name].replace(old, new, 1)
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
    def test_independent_contract_removed(self):
        self.targets.remove('Mukanov.PaperSpecV26.' + NAMES[0])
        with self.assertRaises(ValueError): self.check()
    def test_product_coordinates_lost(self):
        self.reject_spec('w (i,r)=x i*y r', 'w (i,r)=0')
    def test_full_closure_lost(self):
        self.reject_spec('closure (convexHull ℝ (literalProductStates ι κ))',
                         'convexHull ℝ (literalProductStates ι κ)')
    def test_finite_reference_restriction(self):
        self.reject_spec('∀ (κ : Type)', '∀ (κ : Type) [Finite κ]')
    def test_pt_domain_lost(self):
        self.reject_spec('0≤S ∧ (IsFockTraceClass S', '0≤S ∧ (True')
    def test_positive_cfc_columns_lost(self):
        self.reject_spec('CFC.sqrt rho.val (ket i)', 'rho.val (ket i)')
    def test_source_n_replaced(self):
        self.reject_spec('pureLossDensity eta he0 he1 (sourceTMSV n hn)',
                         'pureLossDensity eta he0 he1 (sourceTMSV 1 (by norm_num))')
    def test_actual_loss_zero_criterion_lost(self):
        self.reject_spec('LiteralSeparable (pureLoss eta he0 he1 rho)) ↔ eta=0',
                         'LiteralSeparable (pureLoss eta he0 he1 rho)) ↔ eta=1')
    def test_separable_definition_not_closed(self):
        self.reject_source('Separability.lean', 'closedConvexHull ℝ (productPureStates ι κ)',
                           'convexHull ℝ (productPureStates ι κ)')
    def test_postprocessing_begged_as_field(self):
        self.reject_source('LocalChannels.lean', 'namespace FockChannel',
                           '  preserves_separability : ∀ T, IsSeparable T\nnamespace FockChannel')
    def test_noisy_local_map_replaced_by_identity(self):
        self.reject_source('PureLossLocal.lean', 'map := FockTraceClass.pureLossLocal eta he0 he1',
                           'map := ContinuousLinearMap.id ℂ _')
    def test_reference_extension_replaced(self):
        self.reject_source('PureLossLocal.lean', 'tensor := fun κ=>FockTraceClass.pureLoss eta he0 he1',
                           'tensor := fun κ=>ContinuousLinearMap.id ℂ _')
    def test_full_paper_scope_not_promoted(self):
        self.acceptance['full_paper_complete'] = True
        with self.assertRaises(ValueError): self.check()
    def test_general_gaussian_scope_not_promoted(self):
        self.acceptance['general_Gaussian_all_reference_EB_proved'] = True
        with self.assertRaises(ValueError): self.check()
    def test_numerical_scope_not_promoted(self):
        self.acceptance['all_ODE_numerical_figure_claims_certified'] = True
        with self.assertRaises(ValueError): self.check()
    def test_duplicate_hosted_runs_not_release_policy(self):
        self.acceptance['maximum_new_hosted_runs_requested'] = 2
        with self.assertRaises(ValueError): self.check()

if __name__ == '__main__': unittest.main()

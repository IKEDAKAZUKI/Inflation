#!/usr/bin/env python3
"""Mutation tests run on an isolated copy, never on the user's worktree."""
from pathlib import Path
import json, shutil, tempfile, unittest
from check_v37_contracts import check, PENDING, BRIDGES

ROOT=Path(__file__).resolve().parents[1]
class ContractGuards(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp=tempfile.TemporaryDirectory()
        cls.root=Path(cls.temp.name)/'repo'
        shutil.copytree(ROOT,cls.root,ignore=shutil.ignore_patterns('.git','.lake','__pycache__'))
    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()
    def mutate(self,path,fn):
        p=self.root/path
        before=p.read_bytes()
        self.addCleanup(p.write_bytes,before)
        after=fn(before.decode())
        self.assertNotEqual(after,before.decode(),'Mutation did not modify the fixture')
        p.write_text(after)
        with self.assertRaises(ValueError):
            check(self.root)
    def test_original_source_passes(self):
        r=check(self.root)
        self.assertEqual(r['total_targets'],2770)
        self.assertEqual(r['independent_propositions'],14)
        self.assertFalse(r['full_paper_complete'])

for key in PENDING:
    def test(self,key=key):
        def edit(s):
            d=json.loads(s);d['remaining_original_obligations'][key]=True;return json.dumps(d)
        self.mutate('paper/REVIEW_V37_ACCEPTANCE.json',edit)
    setattr(ContractGuards,'test_reject_unfinished_'+key,test)
for key in BRIDGES:
    def test(self,key=key):
        def edit(s):
            d=json.loads(s);d['implemented_review_bridges'][key]=False;return json.dumps(d)
        self.mutate('paper/REVIEW_V37_ACCEPTANCE.json',edit)
    setattr(ContractGuards,'test_reject_removed_bridge_'+key,test)
for key in ('new_modules','new_fixed_audit_targets','preserved_fixed_audit_targets',
            'total_fixed_audit_targets','independent_propositions'):
    def test(self,key=key):
        def edit(s):
            d=json.loads(s);d[key]+=1;return json.dumps(d)
        self.mutate('paper/REVIEW_V37_ACCEPTANCE.json',edit)
    setattr(ContractGuards,'test_reject_count_'+key,test)
for key in ('prepared_input_family_semigroup_claimed','scalar_canonical_noise_semigroup_assumed',
            'EB_first_ordering_claimed_as_actual_channel_result','independent_proof_term_replay_claimed'):
    def test(self,key=key):
        def edit(s):
            d=json.loads(s);d['domain_boundaries'][key]=True;return json.dumps(d)
        self.mutate('paper/REVIEW_V37_ACCEPTANCE.json',edit)
    setattr(ContractGuards,'test_reject_scope_'+key,test)

props=['OriginalBalancedPassive','OriginalAncillaRestriction','OriginalPositiveDiagonal',
 'OriginalOneModeImplementer','OriginalQSIAllInputWeyl','OriginalQSIZeroTime',
 'OriginalQSIReferenceSemigroup','OriginalMixedPreparedMoments','OriginalQSIMixedInputMoments',
 'OriginalQSISourceMoments','OriginalQSISourceEnergy','OriginalQSIPhysicalMonotonicity',
 'OriginalHankelAllInputWeyl','OriginalHankelAccuracyWithEntanglement']
for name in props:
    def test(self,name=name):
        self.mutate('Mukanov/Paper/ReviewV37Spec.lean',lambda s:
            s.replace('def '+name+' : Prop :=','def '+name+' : Prop := True →',1))
    setattr(ContractGuards,'test_reject_added_premise_'+name,test)

mutations={
 'old_receipt':('verification/review-v36-verified-local/RESULT.json',lambda s:s+' '),
 'old_mathematics':('Mukanov/Bosonic/QSICanonicalCore.lean',lambda s:s+'\n'),
 'old_guard_suite':('scripts/test_v36_contract_guards.py',lambda s:s+'\n'),
 'old_scanner':('scripts/check_proof_escapes.py',lambda s:s+'\n'),
 'old_scanner_fixtures':('scripts/test_proof_escape_scan_guards.py',lambda s:s+'\n'),
 'checked_runner':('scripts/checked_lean.py',lambda s:s+'\n'),
 'old_conditional_PPT':('Mukanov/Bosonic/ActualPPTCriterion.lean',lambda s:s+'\n'),
 'manuscript':('paper/versions/drive-20260910-manuscript.tex',lambda s:s+'\n'),
 'workflow':('.github/workflows/lean.yml',lambda s:s.replace('timeout-minutes: 30','timeout-minutes: 1')),
 'legacy_workflow':('.github/workflows/v33-local-cache-once.yml',lambda s:s+'\n'),
 'toolchain':('lean-toolchain',lambda s:s+'\n'),
 'pins':('lake-manifest.json',lambda s:s+'\n'),
 'old_targets':('paper/AXIOM_TARGETS_V36.json',lambda s:json.dumps(json.loads(s)[:-1])),
 'new_targets':('paper/AXIOM_TARGETS_V37.json',lambda s:json.dumps(json.loads(s)[:-1])),
 'duplicated_target':('paper/AXIOM_TARGETS_V37.json',lambda s:json.dumps(json.loads(s)+json.loads(s)[:1])),
 'module_inventory':('paper/REVIEW_V37_MODULES.json',lambda s:json.dumps(json.loads(s)[:-1])),
 'source_root':('Mukanov.lean',lambda s:s.replace('import Mukanov.Paper.ReviewV37Spec','')),
 'energy_root':('Mukanov.lean',lambda s:s.replace('import Mukanov.Bosonic.HankelEnergyDiagnostic','')),
 'audit_begin':('AxiomAuditV37.lean',lambda s:s.replace('V37_KERNEL_AUDIT_BEGIN','UNVERIFIED')),
 'audit_end':('AxiomAuditV37.lean',lambda s:s.replace('V37_KERNEL_AUDIT_END','UNVERIFIED')),
 'full_paper_flag':('paper/REVIEW_V37_ACCEPTANCE.json',lambda s:s.replace('"full_paper_complete": false','"full_paper_complete": true')),
 'scope_flag':('paper/REVIEW_V37_ACCEPTANCE.json',lambda s:s.replace('qsi_anisotropic_channel_and_same_output_moments','full_paper_completed')),
 'source_output_replaced':('Mukanov/Paper/ReviewV37Spec.lean',lambda s:s.replace('sourceTMSVOutput n hn','sourceTMSVOutput (n+1) hn',1)),
 'pure_only_input':('Mukanov/Paper/ReviewV37Spec.lean',lambda s:s.replace('(rho : FockDensity (ℕ × ℕ))','(rho : FockDensity (ℕ × ℕ)) (_pure : True)',1)),
 'positive_only_Weyl_input':('Mukanov/Paper/ReviewV37Spec.lean',lambda s:s.replace('(T : FockTraceClass ℕ) (xi : WeylSpace)','(T : FockTraceClass ℕ) (_density : IsDensity T) (xi : WeylSpace)',1)),
 'finite_reference_only':('Mukanov/Paper/ReviewV37Spec.lean',lambda s:s.replace('(kappa : Type)','(kappa : Type) (_finite : Fintype kappa)',1)),
 'zero_time_excluded':('Mukanov/Paper/ReviewV37Spec.lean',lambda s:s.replace('(hN : 0 ≤ N)','(hN : 0 < N)',1)),
 'diagonal_small_excluded':('Mukanov/Paper/ReviewV37Spec.lean',lambda s:s.replace('(hd : 0 < d)','(hd : 1 < d)',1)),
 'energy_offset':('Mukanov/Bosonic/QSIEnergyPreparation.lean',lambda s:s.replace('he - mu/2 = n*mu','he - mu = n*mu',1)),
 'energy_input_replaced':('Mukanov/Bosonic/QSIEnergyOutput.lean',lambda s:s.replace('qsiHamiltonianScale mu','(1 : Mat2)',1)),
 'benchmark_input_energy':('Mukanov/Bosonic/HankelEnergyDiagnostic.lean',lambda s:s.replace('(1/10:ℝ) = n/5','(1/10:ℝ) = n',1)),
 'benchmark_tolerance':('Mukanov/Bosonic/HankelEnergyDiagnostic.lean',lambda s:s.replace('(1/1000:ℝ)','(1/10:ℝ)',1)),
 'new_validator':('scripts/check_axioms.py',lambda s:s.replace('validate_v37_combined(', 'disabled_v37(')),
 'new_release_audit':('scripts/prepare_release_audit.py',lambda s:s.replace('AxiomAuditV37.lean','Skipped.lean')),
 'new_release_scanner':('scripts/prepare_release_audit.py',lambda s:s.replace('check_v37_proof_escapes.py','skipped_scanner.py')),
 'new_contract_tests':('scripts/prepare_release_audit.py',lambda s:s.replace('test_v37_contract_guards.py','skipped_contracts.py')),
 'new_audit_tests':('scripts/prepare_release_audit.py',lambda s:s.replace('test_v37_audit_guards.py','skipped_audit.py')),
 'new_scanner_tests':('scripts/prepare_release_audit.py',lambda s:s.replace('test_v37_scanner_guards.py','skipped_tests.py'))
}
for name,(path,fn) in mutations.items():
    def test(self,path=path,fn=fn):
        self.mutate(path,fn)
    setattr(ContractGuards,'test_reject_'+name,test)

if __name__=='__main__':
    unittest.main()

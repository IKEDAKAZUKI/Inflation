#!/usr/bin/env python3
"""Additive source-scope mutations; old guard suites remain untouched."""
from pathlib import Path
import json,shutil,tempfile,unittest
from check_v36_contracts import check,PENDING,MODULES

ROOT=Path(__file__).resolve().parents[1]
class ContractGuards(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp=tempfile.TemporaryDirectory()
        cls.root=Path(cls.temp.name)/'repo'
        shutil.copytree(ROOT,cls.root,ignore=shutil.ignore_patterns('.git','.lake','__pycache__'))
    @classmethod
    def tearDownClass(cls): cls.temp.cleanup()
    def mutate(self,path,fn):
        p=self.root/path; old=p.read_bytes()
        self.addCleanup(p.write_bytes,old)
        changed=fn(old.decode())
        self.assertNotEqual(changed,old.decode(),"Mutation did not modify source: "+path)
        p.write_text(changed)
        with self.assertRaises(ValueError): check(self.root)
    def test_unmodified_source_passes(self):
        self.assertFalse(check(self.root)['full_paper_complete'])

for name in PENDING:
    def test(self,name=name):
        def edit(s):
            d=json.loads(s);d['completed'][name]=True;return json.dumps(d)
        self.mutate('paper/REVIEW_V36_ACCEPTANCE.json',edit)
    setattr(ContractGuards,'test_reject_completed_'+name,test)

mutations={
 'full_paper_flag':('paper/REVIEW_V36_ACCEPTANCE.json',lambda s:s.replace('"full_paper_complete": false','"full_paper_complete": true')),
 'scope_flag':('paper/REVIEW_V36_ACCEPTANCE.json',lambda s:s.replace('same_reduced_output_moments_and_actual_amplifier','general_gaussian_realization_completed')),
 'old_receipt':('verification/review-v35-local/RESULT.json',lambda s:s+' '),
 'old_target':('paper/AXIOM_TARGETS_V35.json',lambda s:json.dumps(json.loads(s)[:-1])),
 'new_target':('paper/AXIOM_TARGETS_V36.json',lambda s:json.dumps(json.loads(s)[:-1])),
 'duplicate_target':('paper/AXIOM_TARGETS_V36.json',lambda s:json.dumps(json.loads(s)+json.loads(s)[:1])),
 'new_target_count_only':('paper/AXIOM_TARGETS_V36.json',lambda s:s.replace('prepared_source_original_moments','different_declaration')),
 'root_import':('Mukanov.lean',lambda s:s.replace('import Mukanov.Paper.ReviewV36Spec','')),
 'old_spec':('Mukanov/Paper/ReviewV35Spec.lean',lambda s:s+'\n'),
 'new_spec':('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('∀ (a :', '∀ (_extra : True) (a :',1)),
 'workflow':('.github/workflows/lean.yml',lambda s:s.replace('timeout-minutes: 30','timeout-minutes: 1')),
 'toolchain':('lean-toolchain',lambda s:s+'\n'),
 'dependency_pin':('lake-manifest.json',lambda s:s.replace('0df444a360eaa60ab8c11dca51a86af692955474','0'*40)),
 'source_manuscript':('paper/versions/drive-20260910-manuscript.tex',lambda s:s+'\n'),
 'source_gaussian_conditional':('Mukanov/Bosonic/ActualGaussianNecessity.lean',lambda s:s+'\n'),
 'v35_audit_begin':('AxiomAuditV36.lean',lambda s:s.replace('V36_KERNEL_AUDIT_BEGIN','UNVERIFIED_BEGIN')),
 'v35_release_audit':('scripts/prepare_release_audit.py',lambda s:s.replace('AxiomAuditV36.lean','SkippedV35.lean')),
 'v35_kernel_checker':('scripts/check_axioms.py',lambda s:s.replace('validate_v36_combined(', 'disabled_v35(')),
 'v35_proof_escape':('scripts/check_proof_escapes.py',lambda s:s.replace('AxiomAuditV36.lean','SkippedV35.lean')),
 'v35_audit_tests':('scripts/prepare_release_audit.py',lambda s:s.replace('test_v36_audit_guards.py','skipped_audit_tests.py')),
 'v35_contract_tests':('scripts/prepare_release_audit.py',lambda s:s.replace('test_v36_contract_guards.py','skipped_contract_tests.py')),
 'module_inventory':('paper/REVIEW_V36_MODULES.json',lambda s:json.dumps(json.loads(s)[:-1])),
}
mutations['maintenance_workflow']=('.github/workflows/v33-local-cache-once.yml',lambda s:s+'\n')
mutations['same_output_scope']=('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('C.sourceTMSVOutput n hn','C.sourceTMSVOutput (n+1) hn'))
mutations['mean_shift_scope']=('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('oneModeMean sigma hsigma k','0'))
# Ground the conditional theorem's actual file rather than guessing its path.
conditional=next(p for p in (ROOT/'Mukanov').rglob('*.lean') if 'theorem actual_positive_pt_implies_gaussian_threshold' in p.read_text())
mutations['source_gaussian_conditional']=(str(conditional.relative_to(ROOT)),lambda s:s+'\n')
mutations['runner_exit_propagation']=('scripts/checked_lean.py',lambda s:s.replace('raise SystemExit(main())','main()'))
mutations['unknown_count_rejection']=('scripts/guard_report.py',lambda s:s+'\n# unaudited change\n')

for prop in ['OriginalAllReferencePurification', 'OriginalPreparedSourceMoments', 'OriginalRetainedReferenceOutput', 'OriginalAmplifierOutputMoments', 'OriginalAmplifierExactEnergy', 'OriginalAmplifierEntanglement', 'OriginalPreparedWitness', 'OriginalCanonicalAllInputLaw', 'OriginalCanonicalReferenceComposition', 'OriginalQSICanonicalCoreLaw', 'OriginalQSICanonicalZero', 'OriginalQSICanonicalMatrices']:
    def test(self,prop=prop):
        self.mutate('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('def '+prop+' : Prop :=','def '+prop+' : Prop := True →',1))
    setattr(ContractGuards,'test_reject_added_premise_'+prop,test)
mutations['exclude_zero_squeezing']=('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('(h0 : 0 ≤ lam)','(h0 : 0 < lam)'))
mutations['lost_environment_mean']=('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('oneModeMean sigma hsigma k','0'))
mutations['changed_original_energy_offset']=('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('(p.2 : ℝ)+1','(p.2 : ℝ)+2'))
mutations['swap_reference_environment']=('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('fockSlice p.2 (preparedJointVector U x','fockSlice p.1 (preparedJointVector U x'))

mutations['scanner_regression_suite']=('scripts/test_proof_escape_scan_guards.py',lambda s:s+'\n# unverified change\n')
mutations['scanner_regression_gate']=('scripts/prepare_release_audit.py',lambda s:s.replace('test_proof_escape_scan_guards.py','skipped_scanner_tests.py'))
mutations['canonical_input_restriction']=('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('(T : FockTraceClass ℕ) (xi : WeylSpace)', '(T : FockTraceClass ℕ) (_positive : IsDensity T) (xi : WeylSpace)',1))
mutations['canonical_wrong_noise']=('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('(-y * ‖xi‖^2 / 2 : ℝ)', '(-y * ‖xi‖^2 / 4 : ℝ)',1))
mutations['qsi_wrong_time']=('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('qsiNoise mu N D','qsiNoise mu (N+1) D',1))
mutations['qsi_finite_time_cp_premise']=('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('(hCP : (qsiInfinitesimalCP D).PosSemidef)', '(hCP : (qsiInfinitesimalCP D).PosSemidef) (_assumedFiniteTime : 0 < Matrix.det (qsiNoise mu N D))',1))
mutations['canonical_reference_discarded']=('Mukanov/Paper/ReviewV36Spec.lean',lambda s:s.replace('(kappa : Type)', '(kappa : Type) (_onlyFiniteReference : Fintype kappa)',1))

for key in ('actual_gaussian_conjugating_Hilbert_unitaries_constructed',
            'original_anisotropic_QSI_channel_constructed','original_anisotropic_QSI_semigroup_proved'):
    def test(self,key=key):
        def edit(s):
            d=json.loads(s);d['qsi_canonicalization_scope'][key]=True;return json.dumps(d)
        self.mutate('paper/REVIEW_V36_ACCEPTANCE.json',edit)
    setattr(ContractGuards,'test_reject_promoted_qsi_'+key,test)
for key in ('audited_declarations','independent_propositions','new_modules'):
    def test(self,key=key):
        def edit(s):
            d=json.loads(s);d[key]+=1;return json.dumps(d)
        self.mutate('paper/REVIEW_V36_ACCEPTANCE.json',edit)
    setattr(ContractGuards,'test_reject_wrong_count_'+key,test)

for name,(path,fn) in mutations.items():
    def test(self,path=path,fn=fn): self.mutate(path,fn)
    setattr(ContractGuards,'test_reject_'+name,test)

if __name__=='__main__': unittest.main()

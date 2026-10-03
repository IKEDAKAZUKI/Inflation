#!/usr/bin/env python3
"""Additive source-scope mutations; old guard suites remain untouched."""
from pathlib import Path
import json,shutil,tempfile,unittest
from check_v35_contracts import check,PENDING,MODULES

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
        self.mutate('paper/REVIEW_V35_ACCEPTANCE.json',edit)
    setattr(ContractGuards,'test_reject_completed_'+name,test)

mutations={
 'full_paper_flag':('paper/REVIEW_V35_ACCEPTANCE.json',lambda s:s.replace('"full_paper_complete": false','"full_paper_complete": true')),
 'scope_flag':('paper/REVIEW_V35_ACCEPTANCE.json',lambda s:s.replace('weyl_common_domain_graph_transport','general_gaussian_realization_completed')),
 'old_receipt':('verification/review-v34-local/RESULT.json',lambda s:s+' '),
 'old_target':('paper/AXIOM_TARGETS_V34.json',lambda s:json.dumps(json.loads(s)[:-1])),
 'new_target':('paper/AXIOM_TARGETS_V35.json',lambda s:json.dumps(json.loads(s)[:-1])),
 'duplicate_target':('paper/AXIOM_TARGETS_V35.json',lambda s:json.dumps(json.loads(s)+json.loads(s)[:1])),
 'new_target_count_only':('paper/AXIOM_TARGETS_V35.json',lambda s:s.replace('joint_weyl_common_generator','different_declaration')),
 'root_import':('Mukanov.lean',lambda s:s.replace('import Mukanov.Paper.ReviewV35Spec','')),
 'old_spec':('Mukanov/Paper/ReviewV34Spec.lean',lambda s:s+'\n'),
 'new_spec':('Mukanov/Paper/ReviewV35Spec.lean',lambda s:s.replace('∀ (a :', '∀ (_extra : True) (a :',1)),
 'workflow':('.github/workflows/lean.yml',lambda s:s.replace('timeout-minutes: 30','timeout-minutes: 1')),
 'toolchain':('lean-toolchain',lambda s:s+'\n'),
 'dependency_pin':('lake-manifest.json',lambda s:s.replace('0df444a360eaa60ab8c11dca51a86af692955474','0'*40)),
 'source_manuscript':('paper/versions/drive-20260910-manuscript.tex',lambda s:s+'\n'),
 'source_gaussian_conditional':('Mukanov/Bosonic/ActualGaussianNecessity.lean',lambda s:s+'\n'),
 'v34_audit_begin':('AxiomAuditV35.lean',lambda s:s.replace('V35_KERNEL_AUDIT_BEGIN','UNVERIFIED_BEGIN')),
 'v34_release_audit':('scripts/prepare_release_audit.py',lambda s:s.replace('AxiomAuditV35.lean','SkippedV34.lean')),
 'v34_kernel_checker':('scripts/check_axioms.py',lambda s:s.replace('validate_v35_combined(', 'disabled_v34(')),
 'v34_proof_escape':('scripts/check_proof_escapes.py',lambda s:s.replace('AxiomAuditV35.lean','SkippedV34.lean')),
 'v34_audit_tests':('scripts/prepare_release_audit.py',lambda s:s.replace('test_v35_audit_guards.py','skipped_audit_tests.py')),
 'v34_contract_tests':('scripts/prepare_release_audit.py',lambda s:s.replace('test_v35_contract_guards.py','skipped_contract_tests.py')),
 'module_inventory':('paper/REVIEW_V35_MODULES.json',lambda s:json.dumps(json.loads(s)[:-1])),
}
mutations['maintenance_workflow']=('.github/workflows/v33-local-cache-once.yml',lambda s:s+'\n')
mutations['same_output_scope']=('Mukanov/Paper/ReviewV35Spec.lean',lambda s:s.replace('fockUnitaryDensity U rho','fockUnitaryDensity U.symm rho'))
mutations['mean_shift_scope']=('Mukanov/Paper/ReviewV35Spec.lean',lambda s:s.replace(' + b i)', ' + 0)'))
# Ground the conditional theorem's actual file rather than guessing its path.
conditional=next(p for p in (ROOT/'Mukanov').rglob('*.lean') if 'theorem actual_positive_pt_implies_gaussian_threshold' in p.read_text())
mutations['source_gaussian_conditional']=(str(conditional.relative_to(ROOT)),lambda s:s+'\n')
mutations['runner_exit_propagation']=('scripts/checked_lean.py',lambda s:s.replace('raise SystemExit(main())','main()'))
mutations['unknown_count_rejection']=('scripts/guard_report.py',lambda s:s+'\n# unaudited change\n')
for name,(path,fn) in mutations.items():
    def test(self,path=path,fn=fn): self.mutate(path,fn)
    setattr(ContractGuards,'test_reject_'+name,test)

if __name__=='__main__': unittest.main()

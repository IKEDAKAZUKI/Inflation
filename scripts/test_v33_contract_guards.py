#!/usr/bin/env python3
"""Additive source-scope mutations; old guard suites remain untouched."""
from pathlib import Path
import json,shutil,tempfile,unittest
from check_v33_contracts import check,PENDING,MODULES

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
        p.write_text(fn(old.decode()))
        with self.assertRaises(ValueError): check(self.root)
    def test_unmodified_source_passes(self):
        self.assertFalse(check(self.root)['full_paper_complete'])

for name in PENDING:
    def test(self,name=name):
        def edit(s):
            d=json.loads(s);d['completed'][name]=True;return json.dumps(d)
        self.mutate('paper/REVIEW_V33_ACCEPTANCE.json',edit)
    setattr(ContractGuards,'test_reject_completed_'+name,test)

mutations={
 'full_paper_flag':('paper/REVIEW_V33_ACCEPTANCE.json',lambda s:s.replace('"full_paper_complete": false','"full_paper_complete": true')),
 'gaussian_implementer_flag':('paper/REVIEW_V33_ACCEPTANCE.json',lambda s:s.replace('explicit_two_mode_squeezer_only','all_general_gaussian_models_constructed')),
 'old_receipt':('verification/review-v32-local/RESULT.json',lambda s:s+' '),
 'old_target':('paper/AXIOM_TARGETS_V32.json',lambda s:json.dumps(json.loads(s)[:-1])),
 'new_target':('paper/AXIOM_TARGETS_V33.json',lambda s:json.dumps(json.loads(s)[:-1])),
 'duplicate_target':('paper/AXIOM_TARGETS_V33.json',lambda s:json.dumps(json.loads(s)+json.loads(s)[:1])),
 'new_target_count_only':('paper/AXIOM_TARGETS_V33.json',lambda s:s.replace('joint_exponential_inner_tmsv','different_declaration')),
 'root_import':('Mukanov.lean',lambda s:s.replace('import Mukanov.Paper.ReviewV33Spec','')),
 'old_spec':('Mukanov/Paper/ReviewV32Spec.lean',lambda s:s+'\n'),
 'new_spec':('Mukanov/Paper/ReviewV33Spec.lean',lambda s:s.replace('(T : FockTraceClass (ℕ × ℕ))','(T : FockTraceClass (ℕ × ℕ)) (hT : IsDensity T)')),
 'workflow':('.github/workflows/lean.yml',lambda s:s.replace('timeout-minutes: 30','timeout-minutes: 1')),
 'toolchain':('lean-toolchain',lambda s:s+'\n'),
 'dependency_pin':('lake-manifest.json',lambda s:s.replace('0df444a360eaa60ab8c11dca51a86af692955474','0'*40)),
 'source_manuscript':('paper/versions/drive-20260910-manuscript.tex',lambda s:s+'\n'),
 'source_gaussian_conditional':('Mukanov/Bosonic/ActualGaussianNecessity.lean',lambda s:s+'\n'),
 'v33_audit_begin':('AxiomAuditV33.lean',lambda s:s.replace('V33_KERNEL_AUDIT_BEGIN','UNVERIFIED_BEGIN')),
 'v33_release_audit':('scripts/prepare_release_audit.py',lambda s:s.replace('AxiomAuditV33.lean','SkippedV33.lean')),
 'v33_kernel_checker':('scripts/check_axioms.py',lambda s:s.replace('validate_v33_combined(', 'disabled_v33(')),
 'v33_proof_escape':('scripts/check_proof_escapes.py',lambda s:s.replace('AxiomAuditV33.lean','SkippedV33.lean')),
 'v33_audit_tests':('scripts/prepare_release_audit.py',lambda s:s.replace('test_v33_audit_guards.py','skipped_audit_tests.py')),
 'v33_contract_tests':('scripts/prepare_release_audit.py',lambda s:s.replace('test_v33_contract_guards.py','skipped_contract_tests.py')),
 'module_inventory':('paper/REVIEW_V33_MODULES.json',lambda s:json.dumps(json.loads(s)[:-1])),
}
# Ground the conditional theorem's actual file rather than guessing its path.
conditional=next(p for p in (ROOT/'Mukanov').rglob('*.lean') if 'theorem actual_positive_pt_implies_gaussian_threshold' in p.read_text())
mutations['source_gaussian_conditional']=(str(conditional.relative_to(ROOT)),lambda s:s+'\n')
for name,(path,fn) in mutations.items():
    def test(self,path=path,fn=fn): self.mutate(path,fn)
    setattr(ContractGuards,'test_reject_'+name,test)

if __name__=='__main__': unittest.main()

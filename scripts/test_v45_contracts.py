from pathlib import Path
import json,shutil,tempfile,unittest
from check_v45_contracts import check_candidate
ROOT=Path(__file__).resolve().parents[1]
class ContractGuards(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.root=Path(self.temp.name)
        fixed=json.loads((ROOT/'paper/REVIEW_V45_FROZEN.json').read_text())
        for n in [*fixed,'paper/REVIEW_V45_FROZEN.json','Mukanov.lean','.github/workflows/lean.yml']:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,p)
    def tearDown(self):self.temp.cleanup()
    def test_valid_contract(self):self.assertEqual(check_candidate(self.root)['total_targets'],4562)
    def test_frozen_manifest_mutation(self):
        p=self.root/'paper/REVIEW_V45_FROZEN.json';p.write_text('{}')
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_completion_claim_rejected(self):
        p=self.root/'paper/REVIEW_V45_ACCEPTANCE.json';j=json.loads(p.read_text());j['full_paper_complete']=True;p.write_text(json.dumps(j))
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_rooted_sources_required(self):
        p=self.root/'Mukanov.lean';p.write_text(p.read_text().replace('import Mukanov.Analysis.IntegralResidual','-- removed'))
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_audit_cannot_be_empty(self):
        p=self.root/'paper/AXIOM_TARGETS_V45.json';p.write_text('[]')
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_new_workflow_cannot_drop_audit(self):
        p=self.root/'.github/workflows/lean-disk-safe.yml';p.write_text(p.read_text().replace('scripts/check_axioms.py','scripts/missing_check.py'))
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_old_workflow_immutable(self):
        p=self.root/'.github/workflows/lean.yml';p.write_text(p.read_text()+'\n# change\n')
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_source_missing(self):
        (self.root/'Mukanov/Analysis/IntegralResidual.lean').unlink()
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_unproved_numerical_promotion(self):
        p=self.root/'paper/REVIEW_V45_ACCEPTANCE.json';j=json.loads(p.read_text());j['numerical_root_brackets_certified']=True;p.write_text(json.dumps(j))
        with self.assertRaises(ValueError):check_candidate(self.root)
if __name__=='__main__':unittest.main()

from pathlib import Path
import json,shutil,tempfile,unittest
from check_v46_contracts import check_candidate
ROOT=Path(__file__).resolve().parents[1]
class Contract(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.root=Path(self.tmp.name)
        names=[*json.loads((ROOT/'paper/REVIEW_V46_FROZEN.json').read_text()),
            'paper/REVIEW_V46_FROZEN.json','Mukanov.lean','.github/workflows/lean-disk-safe.yml']
        for n in names:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,p)
    def tearDown(self):self.tmp.cleanup()
    def test_valid(self):self.assertEqual(check_candidate(self.root)['total_targets'],6300)
    def change(self,n,a,b):
        p=self.root/n;t=p.read_text();self.assertIn(a,t);p.write_text(t.replace(a,b))
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_manifest(self):self.change('paper/REVIEW_V46_FROZEN.json','{','{"tampered":0,')
    def test_root(self):self.change('Mukanov.lean','import Mukanov.FiniteTurn.OriginalCellChain','-- removed')
    def test_full_paper(self):self.change('paper/REVIEW_V46_ACCEPTANCE.json','"full_paper_complete": false','"full_paper_complete": true')
    def test_root_exclusion(self):self.change('paper/REVIEW_V46_ACCEPTANCE.json','"all_other_roots_excluded": false','"all_other_roots_excluded": true')
    def test_purity_monotonicity(self):self.change('paper/REVIEW_V46_ACCEPTANCE.json','"whole_interval_purity_monotonicity_certified": false','"whole_interval_purity_monotonicity_certified": true')
    def test_late_rounding(self):self.change('paper/REVIEW_V46_ACCEPTANCE.json','"late_negativity_rounded_value_certified": false','"late_negativity_rounded_value_certified": true')
    def test_data_precision(self):self.change('Mukanov/FiniteTurn/RationalCellData.lean','1/10^32','1/10^28')
    def test_original_workflow(self):self.change('.github/workflows/lean-disk-safe.yml','contents: read','contents: write')
    def test_missing_audit_step(self):self.change('.github/workflows/lean-cell-certificate.yml','scripts/check_axioms.py','scripts/ignored.py')
    def test_archive(self):
        p=self.root/'paper/certificates/v46/candidate-integers.zip';p.write_bytes(p.read_bytes()+b'tampered')
        with self.assertRaises(ValueError):check_candidate(self.root)
if __name__=='__main__':unittest.main()

from pathlib import Path
import json,shutil,tempfile,unittest
from check_v47_contracts import check_candidate
ROOT=Path(__file__).resolve().parents[1]
class Contract(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.root=Path(self.temp.name)
        paths=list(json.loads((ROOT/'paper/REVIEW_V47_FROZEN.json').read_text()))
        paths+=['paper/REVIEW_V47_FROZEN.json','Mukanov.lean','paper/versions/drive-20260910-manuscript.tex']
        for n in paths:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,p)
    def tearDown(self):self.temp.cleanup()
    def test_original_contract(self):self.assertEqual(check_candidate(self.root)['total_targets'],6970)
    def mutate(self,n,a,b):
        p=self.root/n;t=p.read_text();self.assertIn(a,t);p.write_text(t.replace(a,b))
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_no_empty_manifest(self):
        (self.root/'paper/REVIEW_V47_FROZEN.json').write_text('{}')
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_closed_domain(self):self.mutate('paper/REVIEW_V47_ACCEPTANCE.json','epsilon 20','epsilon 250')
    def test_no_full_completion(self):self.mutate('paper/REVIEW_V47_ACCEPTANCE.json','"full_paper_complete": false','"full_paper_complete": true')
    def test_no_hosted_success(self):self.mutate('paper/REVIEW_V47_ACCEPTANCE.json','"matching_head_hosted_success_claimed": false','"matching_head_hosted_success_claimed": true')
    def test_rooted_proof(self):self.mutate('Mukanov.lean','import Mukanov.Bosonic.OriginalObservationSeparation','-- omitted')
    def test_no_missing_audit(self):
        (self.root/'paper/AXIOM_TARGETS_V47.json').write_text('[]')
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_exact_initial_state(self):self.mutate('paper/certificates/v47/observation-windows.json','"initial_x": "250"','"initial_x": "20"')
    def test_original_manuscript_preserved(self):self.mutate('paper/versions/drive-20260910-manuscript.tex','x_i=250','x_i=20')
    def test_no_external_arithmetic(self):self.mutate('Mukanov/FiniteTurn/ObservationInteger/Batch00.lean','decide +kernel','native_decide')
    def test_no_empty_windows(self):self.mutate('Mukanov/FiniteTurn/ObservationInteger/Batch00.lean','IntegerObservation.Valid integerObservationWindow0000','True')
    def test_new_manuscript_exact_derivation(self):self.mutate('paper/revisions/manuscript-v47-observation-domain.tex','N=-441/80','N=-442/80')
if __name__=='__main__':unittest.main()

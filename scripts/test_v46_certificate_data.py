from pathlib import Path
import json,shutil,tempfile,unittest
from finite_turn_certificate_data import check as check_data,load_cells,render_batch,term
from ci_cell_workflow_equivalence import render,check as check_workflow
ROOT=Path(__file__).resolve().parents[1]
class DataGuards(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.root=Path(self.tmp.name)
        names=['paper/REVIEW_V46_CELL_DATA.json','paper/certificates/v46/candidate-integers.zip',
          '.github/workflows/lean-disk-safe.yml','.github/workflows/lean-cell-certificate.yml']
        names += [f'Mukanov/FiniteTurn/Cells/Batch{i:02d}.lean' for i in range(20)]
        for n in names:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,p)
    def tearDown(self):self.tmp.cleanup()
    def test_all_618_inputs_reproduced(self):self.assertEqual(check_data(self.root)['cells'],618)
    def test_original_workflow_equivalence(self):self.assertTrue(check_workflow(self.root)['all_previous_checks_retained'])
    def test_coefficient_mutation(self):
        p=self.root/'Mukanov/FiniteTurn/Cells/Batch00.lean';s=p.read_text();p.write_text(s.replace('left := (-6/1:ℚ)','left := (-5/1:ℚ)',1))
        with self.assertRaises(ValueError):check_data(self.root)
    def test_kernel_check_removed(self):
        p=self.root/'Mukanov/FiniteTurn/Cells/Batch19.lean';p.write_text(p.read_text().replace('decide +kernel','native_decide',1))
        with self.assertRaises(ValueError):check_data(self.root)
    def test_lane_removed(self):
        p=self.root/'Mukanov/FiniteTurn/Cells/Batch19.lean';p.write_text(p.read_text().replace('import Mukanov.FiniteTurn.Cells.Batch16',''))
        with self.assertRaises(ValueError):check_data(self.root)
    def test_archive_fingerprint(self):
        p=self.root/'paper/REVIEW_V46_CELL_DATA.json';d=json.loads(p.read_text());d['archive_sha256']='0'*64;p.write_text(json.dumps(d))
        with self.assertRaises(ValueError):check_data(self.root)
    def test_no_automatic_push_trigger(self):
        p=self.root/'.github/workflows/lean-cell-certificate.yml';p.write_text(p.read_text().replace('types: [labeled]','types: [synchronize]'))
        with self.assertRaises(ValueError):check_workflow(self.root)
    def test_no_removed_guard(self):
        p=self.root/'.github/workflows/lean-cell-certificate.yml';p.write_text(p.read_text().replace('scripts/check_v46_contracts.py','true'))
        with self.assertRaises(ValueError):check_workflow(self.root)
    def test_wrong_dimension(self):
        c=load_cells(self.root)[0];c['P']=c['P'][:3]
        with self.assertRaises(ValueError):term(c)
    def test_wrong_coefficients(self):
        c=load_cells(self.root)[0];c['P'][0][0][0]=0.5
        with self.assertRaises(ValueError):term(c)
    def test_wrong_degree(self):
        c=load_cells(self.root)[0];c['P'][0][0].pop()
        with self.assertRaises(ValueError):term(c)
    def test_wrong_width(self):
        c=load_cells(self.root)[0];c['width_exp']=99
        with self.assertRaises(ValueError):term(c)
if __name__=='__main__':unittest.main()

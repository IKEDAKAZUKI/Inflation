from pathlib import Path
import json,shutil,tempfile,unittest
from integer_observation_data import DATA,FOLDER,check,load
ROOT=Path(__file__).resolve().parents[1]
class ObservationData(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.root=Path(self.temp.name)
        p=self.root/DATA;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/DATA,p)
        shutil.copytree(ROOT/FOLDER,self.root/FOLDER)
    def tearDown(self):self.temp.cleanup()
    def data_mutation(self,fn):
        p=self.root/DATA;d=json.loads(p.read_text());fn(d);p.write_text(json.dumps(d))
        with self.assertRaises(ValueError):check(self.root)
    def test_exact_cover_and_sources(self):self.assertEqual(check(self.root)['windows'],149)
    def test_gap(self):self.data_mutation(lambda d:d['windows'][1].update(lo='-2'))
    def test_end(self):self.data_mutation(lambda d:d['windows'][-1].update(hi='5'))
    def test_zone(self):self.data_mutation(lambda d:d['windows'][0].update(zone='between'))
    def test_missing_window(self):self.data_mutation(lambda d:d['windows'].pop())
    def test_initial_surface(self):self.data_mutation(lambda d:d.update(initial_x='20'))
    def test_domain(self):self.data_mutation(lambda d:d.update(observation_domain='Icc (finiteN originalFiniteTurn.epsilon 250) 6'))
    def test_wrong_cell(self):self.data_mutation(lambda d:d['windows'][0].update(cell=472))
    def test_no_floating_proof(self):self.data_mutation(lambda d:d.update(generator_output_is_proof=True))
    def test_missing_batch(self):
        (self.root/FOLDER/'Batch24.lean').unlink()
        with self.assertRaises(ValueError):check(self.root)
    def test_kernel_acceptance_required(self):
        p=self.root/FOLDER/'Batch00.lean';p.write_text(p.read_text().replace('decide +kernel','native_decide'))
        with self.assertRaises(ValueError):check(self.root)
    def test_exact_declared_initial_root(self):
        p=self.root/FOLDER/'Batch00.lean';p.write_text(p.read_text().replace('473','474'))
        with self.assertRaises(ValueError):check(self.root)
    def test_boundary_clipping(self):self.data_mutation(lambda d:d['windows'][0].update(lo='-6'))
if __name__=='__main__':unittest.main()

from pathlib import Path
import json,shutil,tempfile,unittest
from v44_original_scope import SPECS,PROOFS,validate_literals
from v44_guard_suites import suites,suite_args
ROOT=Path(__file__).resolve().parents[1]
class OriginalScope(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v44-scope-');self.root=Path(self.temp.name)
        for name in [*SPECS,*PROOFS]:
            p=self.root/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/name,p)
    def tearDown(self):self.temp.cleanup()
    def test_all_original_types(self):self.assertEqual(validate_literals(self.root),83)
for path,claims in SPECS.items():
    for name in claims:
        def test(self,path=path,name=name):
            p=self.root/path;s=p.read_text();a=s.index('def '+name);b=s.index('\ntheorem ',a)
            section=s[a:b].replace(' : Prop :=',' : Prop := True ∧ ',1)
            p.write_text(s[:a]+section+s[b:])
            with self.assertRaises(ValueError):validate_literals(self.root)
        setattr(OriginalScope,'test_original_'+name,test)
for path,tokens in PROOFS.items():
    for index,token in enumerate(tokens):
        def test(self,path=path,token=token):
            p=self.root/path;s=p.read_text();self.assertIn(token,s)
            p.write_text(s.replace(token,'missing_original_construction'))
            with self.assertRaises(ValueError):validate_literals(self.root)
        setattr(OriginalScope,'test_proof_'+Path(path).stem+'_'+str(index),test)
class Inventory(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v44-inventory-');self.root=Path(self.temp.name)
        self.data=json.loads((ROOT/'paper/REVIEW_V44_GUARD_SUITES.json').read_text())
        for name in self.data['all']:
            p=self.root/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text('# fixture\n')
        for v in [40,41,42,43,44]:
            name=f'paper/REVIEW_V{v}_GUARD_SUITES.json';p=self.root/name;p.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(ROOT/name,p)
    def tearDown(self):self.temp.cleanup()
    def test_all_selected(self):self.assertEqual(len(suites(self.root)),53);self.assertEqual(len(suite_args(self.root)),106)
    def test_old_missing(self):
        (self.root/self.data['preserved'][0]).unlink()
        with self.assertRaises(ValueError):suites(self.root)
    def test_new_missing(self):
        (self.root/self.data['additional'][0]).unlink()
        with self.assertRaises(ValueError):suites(self.root)
    def test_duplicate(self):
        self.data['all'].append(self.data['all'][0]);(self.root/'paper/REVIEW_V44_GUARD_SUITES.json').write_text(json.dumps(self.data))
        with self.assertRaises(ValueError):suites(self.root)
    def test_unregistered_old(self):
        (self.root/'scripts/test_unregistered_guards.py').write_text('# extra\n')
        with self.assertRaises(ValueError):suites(self.root)
if __name__=='__main__':unittest.main()

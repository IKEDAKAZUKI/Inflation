"""Adversarial tests preserve each full quantified original proposition."""
from pathlib import Path
import json,re,shutil,tempfile,unittest
from v43_original_scope import SPECS,PROOFS,validate_literals,compact
from v43_guard_suites import suites,suite_args
ROOT=Path(__file__).resolve().parents[1]
class Scope(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v43-scope-');self.root=Path(self.temp.name)
        for n in [*SPECS,*PROOFS]:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,p)
    def tearDown(self):self.temp.cleanup()
    def test_original_scope(self):self.assertEqual(validate_literals(self.root),46)
    def mutate(self,path,a,b):
        p=self.root/path;s=p.read_text();self.assertIn(a,s);p.write_text(s.replace(a,b))
        with self.assertRaises(ValueError):validate_literals(self.root)
    def test_original_source_PT(self):self.mutate('Mukanov/Paper/ReviewV43Spec.lean','C.sourceTMSVOutputPT n hn','surrogateChannel.sourceTMSVOutputPT n hn')
    def test_no_added_rank_assumption(self):self.mutate('Mukanov/Paper/ReviewV43Spec.lean','(hCP : Phi.Physical)','(hCP : Phi.Physical) (hRank : Matrix.det Phi.Y ≠ 0)')
    def test_no_assumed_diagonalizer(self):self.mutate('Mukanov/Paper/ReviewV43Spec.lean','(hCP : Phi.Physical)','(hCP : Phi.Physical) (U : JointFockUnitary)')
    def test_same_raw_MS_fundamental(self):self.mutate('Mukanov/Paper/ReviewV43DynamicsSpec.lean','msCanonicalW','surrogateFundamental')
    def test_same_reference_marginal(self):self.mutate('Mukanov/Paper/ReviewV43DynamicsSpec.lean','retainedEnvironment (ofDensity rho)','numberVacuum')
    def test_global_positive_half_line(self):self.mutate('Mukanov/Paper/ReviewV43DynamicsSpec.lean','∀ t>0,IsPaperSymplectic','∀ t>1,IsPaperSymplectic')
    def test_repeated_frequencies_retained(self):self.mutate('Mukanov/Paper/ReviewV43Spec.lean','pairedDiagonal nu nu','pairedDiagonal nu (nu+1)')
for path,claims in SPECS.items():
    for name,clauses in claims.items():
        def test(self,path=path,name=name,clause=clauses[0]):
            p=self.root/path;s=p.read_text();a=s.index('def '+name);b=s.index('\ntheorem ',a)
            section=s[a:b];needle=compact(clause);self.assertIn(needle,compact(section))
            pattern=r'\s*'.join(re.escape(c) for c in needle)
            section,n=re.subn(pattern,'ALTERED_ORIGINAL_CLAUSE',section,count=1);self.assertEqual(n,1)
            p.write_text(s[:a]+section+s[b:])
            with self.assertRaises(ValueError):validate_literals(self.root)
        setattr(Scope,'test_literal_'+name,test)
for path,tokens in PROOFS.items():
    for token in tokens:
        def test(self,path=path,token=token):
            p=self.root/path;p.write_text(p.read_text().replace(token,'missing_constructive_step'))
            with self.assertRaises(ValueError):validate_literals(self.root)
        setattr(Scope,'test_proof_'+Path(path).stem+'_'+re.sub(r'\W','_',token),test)
class Inventory(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v43-inventory-');self.root=Path(self.temp.name)
        self.manifest=json.loads((ROOT/'paper/REVIEW_V43_GUARD_SUITES.json').read_text())
        for n in self.manifest['all']:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text('# fixture\n')
        for v in [40,41,42,43]:
            n=f'paper/REVIEW_V{v}_GUARD_SUITES.json';p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,p)
    def tearDown(self):self.temp.cleanup()
    def test_all_selected(self):self.assertEqual(len(suites(self.root)),50);self.assertEqual(len(suite_args(self.root)),100)
    def test_old_missing(self):
        (self.root/self.manifest['preserved'][0]).unlink()
        with self.assertRaises(ValueError):suites(self.root)
    def test_new_missing(self):
        (self.root/self.manifest['additional'][0]).unlink()
        with self.assertRaises(ValueError):suites(self.root)
    def test_duplicate(self):
        p=self.root/'paper/REVIEW_V43_GUARD_SUITES.json';d=self.manifest;d['all'].append(d['all'][0]);p.write_text(json.dumps(d))
        with self.assertRaises(ValueError):suites(self.root)
    def test_omitted_new(self):
        p=self.root/'paper/REVIEW_V43_GUARD_SUITES.json';d=self.manifest;d['all']=d['preserved'];p.write_text(json.dumps(d))
        with self.assertRaises(ValueError):suites(self.root)
    def test_unregistered_old(self):
        (self.root/'scripts/test_unregistered_guards.py').write_text('# extra\n')
        with self.assertRaises(ValueError):suites(self.root)
if __name__=='__main__':unittest.main()

"""Adversarial source-scope and additive-suite-inventory tests."""
from pathlib import Path
import json,re,shutil,tempfile,unittest
from v41_original_scope import SPECS,PROOFS,validate_literals,compact
from v41_guard_suites import suites,suite_args
ROOT=Path(__file__).resolve().parents[1]
class Scope(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v41-scope-');self.root=Path(self.temp.name)
        for n in [*SPECS,*PROOFS]:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,p)
    def tearDown(self):self.temp.cleanup()
    def test_original_scope(self):self.assertEqual(validate_literals(self.root),18)
    def mutate(self,a,b):
        p=self.root/'Mukanov/Paper/ReviewV41Spec.lean';s=p.read_text();self.assertIn(a,s);p.write_text(s.replace(a,b))
        with self.assertRaises(ValueError):validate_literals(self.root)
    def test_zero_budget_not_admitted(self):self.mutate('0 < E →','0 ≤ E →')
    def test_zero_probe_not_admitted(self):self.mutate('(hn : 0 < n)','(hn : 0 ≤ n)')
    def test_reference_not_restricted(self):self.mutate('(kappa : Type) (T : FockTraceClass (ℕ × kappa))','(T : FockTraceClass (ℕ × ℕ))')
    def test_same_original_output(self):self.mutate('C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))','someOtherChannel.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))')
    def test_ground_offset_not_discarded(self):self.mutate('Real.sqrt (Matrix.det h)/2','0')
    def test_no_assumed_output_domain(self):self.mutate('ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →','ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical → HasJointMomentLaw C Phi.X Phi.Y →')
    def test_non_diagonal_scope(self):self.mutate('(hh : h.PosDef)','(hh : h.PosDef) (diag : IsDiagonal h)')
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
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v41-inventory-');self.root=Path(self.temp.name)
        self.manifest=json.loads((ROOT/'paper/REVIEW_V41_GUARD_SUITES.json').read_text())
        for n in self.manifest['all']:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text('# fixture\n')
        for n in ['paper/REVIEW_V40_GUARD_SUITES.json','paper/REVIEW_V41_GUARD_SUITES.json']:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,p)
    def tearDown(self):self.temp.cleanup()
    def test_all_selected(self):self.assertEqual(len(suites(self.root)),44);self.assertEqual(len(suite_args(self.root)),88)
    def test_old_missing(self):
        (self.root/self.manifest['preserved'][0]).unlink()
        with self.assertRaises(ValueError):suites(self.root)
    def test_new_missing(self):
        (self.root/self.manifest['additional'][0]).unlink()
        with self.assertRaises(ValueError):suites(self.root)
    def test_duplicate(self):
        p=self.root/'paper/REVIEW_V41_GUARD_SUITES.json';d=self.manifest;d['all'].append(d['all'][0]);p.write_text(json.dumps(d))
        with self.assertRaises(ValueError):suites(self.root)
    def test_omitted_new(self):
        p=self.root/'paper/REVIEW_V41_GUARD_SUITES.json';d=self.manifest;d['all']=d['preserved'];p.write_text(json.dumps(d))
        with self.assertRaises(ValueError):suites(self.root)
    def test_unregistered_old(self):
        (self.root/'scripts/test_unregistered_guards.py').write_text('# extra\n')
        with self.assertRaises(ValueError):suites(self.root)
if __name__=='__main__':unittest.main()

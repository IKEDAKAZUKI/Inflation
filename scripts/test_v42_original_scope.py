"""Adversarial tests for original domains, signed spectra and additive suites."""
from pathlib import Path
import json,re,shutil,tempfile,unittest
from v42_original_scope import SPECS,PROOFS,validate_literals,compact
from v42_guard_suites import suites,suite_args
ROOT=Path(__file__).resolve().parents[1]
class Scope(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v42-scope-');self.root=Path(self.temp.name)
        for n in [*SPECS,*PROOFS]:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,p)
    def tearDown(self):self.temp.cleanup()
    def test_original_scope(self):self.assertEqual(validate_literals(self.root),33)
    def mutate(self,path,a,b):
        p=self.root/path;s=p.read_text();self.assertIn(a,s);p.write_text(s.replace(a,b))
        with self.assertRaises(ValueError):validate_literals(self.root)
    def test_subvacuum_retained(self):self.mutate('Mukanov/Paper/ReviewV42Spec.lean','0 < nu →','1/2 ≤ nu →')
    def test_same_signed_operator(self):self.mutate('Mukanov/Paper/ReviewV42Spec.lean','signedGaussianOperator nu','replacementPositiveGaussian nu')
    def test_both_PT_trace_class_inputs(self):self.mutate('Mukanov/Paper/ReviewV42Spec.lean','rho T : FockTraceClass','rho T : FockOperator')
    def test_PT_not_assumed_positive(self):self.mutate('Mukanov/Paper/ReviewV42Spec.lean','HasReferencePartialTranspose rho.val T.val →','HasReferencePartialTranspose rho.val T.val → 0 ≤ T.val →')
    def test_original_output(self):self.mutate('Mukanov/Paper/ReviewV42OperationalSpec.lean','C.sourceTMSVOutput n hn','regularizedChannel.sourceTMSVOutput n hn')
    def test_no_rank_restriction(self):self.mutate('Mukanov/Paper/ReviewV42OperationalSpec.lean','Phi.Physical →','Phi.Physical → 0 < Matrix.det Phi.Y →')
    def test_no_response_inverse(self):self.mutate('Mukanov/Paper/ReviewV42OperationalSpec.lean','Phi.Physical →','Phi.Physical → Matrix.det Phi.X ≠ 0 →')
    def test_no_assumed_moment_law(self):self.mutate('Mukanov/Paper/ReviewV42OperationalSpec.lean','Phi.Physical →','Phi.Physical → HasJointMomentLaw C Phi.X Phi.Y →')
    def test_whole_root_range(self):self.mutate('Mukanov/Paper/ReviewV42OperationalSpec.lean','(x : FockSpace (ℕ × ℕ))','(x : FiniteSupportVector)')
    def test_same_hamiltonian_prepared_density(self):self.mutate('Mukanov/Paper/ReviewV42OperationalSpec.lean','C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))','C.tensor ℕ (ofDensity (sourceTMSV n hn))')
    def test_singular_fixture_not_reset(self):self.mutate('Mukanov/Paper/ReviewV42OperationalSpec.lean','(singularNoiseChannel r) 1 (singularMomentumNoise r)','(singularNoiseChannel r) 0 (singularMomentumNoise r)')
    def test_nonzero_singular_noise_retained(self):self.mutate('Mukanov/Paper/ReviewV42OperationalSpec.lean','singularMomentumNoise 1 ≠ 0','singularMomentumNoise 1 = 0')
    def test_real_covariance_does_not_assume_PPT(self):
        path='Mukanov/Paper/ReviewV42OperationalSpec.lean';p=self.root/path;s=p.read_text()
        a=s.index('def OriginalAllRankSourceRealPositive');b=s.index('\ntheorem ',a)
        q=s[a:b].replace('(hn : 0 < n),','(hn : 0 < n), 0 ≤ (C.sourceTMSVOutputPT n hn).val →')
        p.write_text(s[:a]+q+s[b:])
        with self.assertRaises(ValueError):validate_literals(self.root)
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
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v42-inventory-');self.root=Path(self.temp.name)
        self.manifest=json.loads((ROOT/'paper/REVIEW_V42_GUARD_SUITES.json').read_text())
        for n in self.manifest['all']:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text('# fixture\n')
        for v in [40,41,42]:
            n=f'paper/REVIEW_V{v}_GUARD_SUITES.json';p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,p)
    def tearDown(self):self.temp.cleanup()
    def test_all_selected(self):self.assertEqual(len(suites(self.root)),47);self.assertEqual(len(suite_args(self.root)),94)
    def test_old_missing(self):
        (self.root/self.manifest['preserved'][0]).unlink()
        with self.assertRaises(ValueError):suites(self.root)
    def test_new_missing(self):
        (self.root/self.manifest['additional'][0]).unlink()
        with self.assertRaises(ValueError):suites(self.root)
    def test_duplicate(self):
        p=self.root/'paper/REVIEW_V42_GUARD_SUITES.json';d=self.manifest;d['all'].append(d['all'][0]);p.write_text(json.dumps(d))
        with self.assertRaises(ValueError):suites(self.root)
    def test_omitted_new(self):
        p=self.root/'paper/REVIEW_V42_GUARD_SUITES.json';d=self.manifest;d['all']=d['preserved'];p.write_text(json.dumps(d))
        with self.assertRaises(ValueError):suites(self.root)
    def test_unregistered_old(self):
        (self.root/'scripts/test_unregistered_guards.py').write_text('# extra\n')
        with self.assertRaises(ValueError):suites(self.root)
if __name__=='__main__':unittest.main()

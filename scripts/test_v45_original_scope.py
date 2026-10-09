from pathlib import Path
import shutil,tempfile,unittest
from v45_original_scope import SPEC,STATEMENTS,PROOF_PATHS,validate_literals
ROOT=Path(__file__).resolve().parents[1]
class OriginalScope(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.root=Path(self.temp.name)
        for n in [SPEC,*PROOF_PATHS]:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,p)
    def tearDown(self):self.temp.cleanup()
    def mutate(self,a,b):
        p=self.root/SPEC;t=p.read_text();self.assertIn(a,t);p.write_text(t.replace(a,b))
        with self.assertRaises(ValueError):validate_literals(self.root)
    def test_complete_statements(self):self.assertEqual(validate_literals(self.root),10)
    def test_same_original_generator(self):self.mutate('finiteTurnNGenerator','surrogateGenerator')
    def test_same_actual_reference(self):self.mutate('finiteTurnReferenceCovariance','surrogateCovariance')
    def test_original_initial_surface(self):self.mutate('finiteN p.epsilon 250','finiteN p.epsilon 20')
    def test_final_six_retained(self):self.mutate('finiteTurnAtEfold originalFiniteTurn 6','finiteTurnAtEfold originalFiniteTurn 5')
    def test_time_dependent_envelope_retained(self):self.mutate('q x','q a')
    def test_residual_sign_retained(self):self.mutate('K x*A x+R x','K x*A x-R x')
    def test_invertibility_proof_retained(self):self.mutate('Matrix.det (A x) ≠ 0','True')
    def test_initial_error_retained(self):self.mutate('(1+delta)','(1+0)')
    def test_integral_retained(self):self.mutate('Real.exp (∫ t in a..x,q t)','Real.exp (q a*(x-a))')
    def test_no_added_output_spectrum(self):self.mutate('(hq : Continuous q)','(hq : Continuous q) (outputSpectrum : True)')
    def test_no_assumed_original_flow(self):self.mutate('(p : FiniteTurnParameters)','(p : FiniteTurnParameters) (unknownFlow : ℝ → Mat4)')

for name in STATEMENTS:
    def test(self,name=name):
        p=self.root/SPEC;t=p.read_text();t=t.replace('def '+name+' : Prop :=','def Missing'+name+' : Prop :=');p.write_text(t)
        with self.assertRaises(ValueError):validate_literals(self.root)
    setattr(OriginalScope,'test_required_'+name,test)
for path,tokens in PROOF_PATHS.items():
    for token in tokens:
        def test(self,path=path,token=token):
            p=self.root/path;p.write_text(p.read_text().replace(token,'missing_original_proof'))
            with self.assertRaises(ValueError):validate_literals(self.root)
        setattr(OriginalScope,'test_proof_'+Path(path).stem+'_'+str(tokens.index(token)),test)
if __name__=='__main__':unittest.main()

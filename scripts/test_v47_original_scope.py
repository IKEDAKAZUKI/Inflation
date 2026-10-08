from pathlib import Path
import shutil,tempfile,unittest
from v47_original_scope import SPEC,STATEMENTS,PROOF_PATHS,validate_literals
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
    def test_all_full_statements(self):self.assertEqual(validate_literals(self.root),28)
    def test_observation_reference(self):self.mutate('finiteTurnObservationInterval','surrogateObservationDomain')
    def test_no_surrogate_state(self):self.mutate('finiteTurnOperatorPurity','surrogatePurity')
    def test_no_surrogate_channel(self):self.mutate('finiteTurnReplacementChannel','surrogateChannel')
    def test_original_n_one_fifth(self):self.mutate('(1/5)','(1/2)')
    def test_original_initial_surface(self):self.mutate('epsilon 250','epsilon 20')
    def test_retained_preparation(self):self.mutate('epsilon 20','epsilon 250')
    def test_every_real_point(self):self.mutate('∀ N ∈','∀ N : ℤ, N ∈')
    def test_closed_EB_interval(self):self.mutate('Icc N1 N2','Ioo N1 N2')
    def test_rounded_negativity_lower(self):self.mutate('13/200','139/2000')
    def test_rounded_negativity_upper(self):self.mutate('3/40','141/2000')
    def test_no_added_residual_premise(self):self.mutate('∃ N1 N2 : ℝ,','∀ assumedResidual : True, ∃ N1 N2 : ℝ,')
    def test_no_extended_purity_scope(self):self.mutate('AntitoneOn','MonotoneOn')
    def test_same_response(self):self.mutate('finiteTurnResponseDet','surrogateResponse')
for name in STATEMENTS:
    def test(self,name=name):
        p=self.root/SPEC;p.write_text(p.read_text().replace('def '+name+' : Prop :=','def Missing'+name+' : Prop :='))
        with self.assertRaises(ValueError):validate_literals(self.root)
    setattr(OriginalScope,'test_required_'+name,test)
for path,tokens in PROOF_PATHS.items():
    for i,token in enumerate(tokens):
        def test(self,path=path,token=token):
            p=self.root/path;t=p.read_text();self.assertIn(token,t);p.write_text(t.replace(token,'missing_original_proof'))
            with self.assertRaises(ValueError):validate_literals(self.root)
        setattr(OriginalScope,'test_path_'+Path(path).stem+'_'+str(i),test)
if __name__=='__main__':unittest.main()

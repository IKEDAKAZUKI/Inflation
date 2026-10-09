from pathlib import Path
import shutil,tempfile,unittest
from v46_original_scope import SPEC,STATEMENTS,PROOF_PATHS,validate_literals
ROOT=Path(__file__).resolve().parents[1]
class OriginalScope(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.root=Path(self.tmp.name)
        for n in [SPEC,*PROOF_PATHS]:
            p=self.root/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/n,p)
    def tearDown(self):self.tmp.cleanup()
    def mutate(self,a,b):
        p=self.root/SPEC;t=p.read_text();self.assertIn(a,t);p.write_text(t.replace(a,b))
        with self.assertRaises(ValueError):validate_literals(self.root)
    def test_complete(self):self.assertEqual(validate_literals(self.root),26)
    def test_original_parameters(self):self.mutate('originalFiniteTurn','surrogateFiniteTurn')
    def test_actual_channel(self):self.mutate('finiteTurnReplacementChannel','surrogateChannel')
    def test_actual_PT(self):self.mutate('sourceTMSVOutputPT','surrogatePT')
    def test_original_source_energy(self):self.mutate('(1/5)','(1/3)')
    def test_original_final_time(self):self.mutate('finiteTurnAtEfold originalFiniteTurn 6','finiteTurnAtEfold originalFiniteTurn 5')
    def test_original_initial_time(self):self.mutate('finiteN originalFiniteTurn.epsilon 250','finiteN originalFiniteTurn.epsilon 20')
    def test_original_environment_time(self):self.mutate('finiteN originalFiniteTurn.epsilon 20','finiteN originalFiniteTurn.epsilon 25')
    def test_uniqueness(self):self.mutate('∃! N','∃ N')
    def test_point_error(self):self.mutate('cellTimeBudget','surrogateError')
    def test_actual_purity(self):self.mutate('finiteTurnOperatorPurity','surrogatePurity')
    def test_physical_domain(self):self.mutate('Ici (finiteN originalFiniteTurn.epsilon 20)','Set.univ')
    def test_no_unproved_certificate_premise(self):
        self.mutate('def OriginalFiniteEnergyLateWitness : Prop :=','def OriginalFiniteEnergyLateWitness : Prop := True →')
for name in STATEMENTS:
    def test(self,name=name):
        self.mutate('def '+name+' : Prop :=','def Missing'+name+' : Prop :=')
    setattr(OriginalScope,'test_required_'+name,test)
for path,tokens in PROOF_PATHS.items():
    for i,token in enumerate(tokens):
        def test(self,path=path,token=token):
            p=self.root/path;p.write_text(p.read_text().replace(token,'missing_proof_connection'))
            with self.assertRaises(ValueError):validate_literals(self.root)
        setattr(OriginalScope,'test_path_'+Path(path).stem+'_'+str(i),test)
if __name__=='__main__':unittest.main()

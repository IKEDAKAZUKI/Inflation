from pathlib import Path
import hashlib,json,shutil,tempfile,unittest
from check_v44_contracts import check_candidate
from check_v44_proof_escapes import check_extra
ROOT=Path(__file__).resolve().parents[1]
FROZEN=json.loads((ROOT/'paper/REVIEW_V44_FROZEN.json').read_text())
class ContractGuards(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v44-contract-')
        self.root=Path(self.temp.name)
        for name in [*FROZEN,'paper/REVIEW_V44_FROZEN.json','Mukanov.lean']:
            p=self.root/name;p.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(ROOT/name,p)
    def tearDown(self):self.temp.cleanup()
    def test_fixed_candidate_passes(self):self.assertEqual(check_candidate(self.root)['total_targets'],4526)
    def test_unrooted_original_spec_rejected(self):
        p=self.root/'Mukanov.lean'
        p.write_text(p.read_text().replace('import Mukanov.Paper.ReviewV44OperationalSpec',''))
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_full_completion_promotion_rejected(self):
        p=self.root/'paper/REVIEW_V44_ACCEPTANCE.json';d=json.loads(p.read_text())
        d['full_paper_complete']=True;p.write_text(json.dumps(d))
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_recomputed_freeze_rejected(self):
        p=self.root/'Mukanov/Paper/ReviewV44OperationalSpec.lean'
        p.write_text(p.read_text().replace('FiniteTurnParameters','UnknownFlowParameter'))
        q=self.root/'paper/REVIEW_V44_FROZEN.json';d=json.loads(q.read_text())
        d[str(p.relative_to(self.root))]=hashlib.sha256(p.read_bytes()).hexdigest()
        q.write_text(json.dumps(d))
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_symlink_rejected(self):
        p=self.root/'AxiomAuditV44.lean';q=self.root/'copy.txt';p.rename(q);p.symlink_to(q)
        with self.assertRaises(ValueError):check_candidate(self.root)
    def test_scanner_original(self):self.assertEqual(check_extra(self.root),1)
    def test_scanner_comments_strings(self):
        p=self.root/'AxiomAuditV44.lean';p.write_text(p.read_text()+'\n/- sorry /- axiom -/ admit -/\n#eval IO.println "sorryAx"\n')
        self.assertEqual(check_extra(self.root),1)
for name in FROZEN:
    def test(self,name=name):
        p=self.root/name;p.write_text(p.read_text()+'\n-- modified fixed source\n')
        with self.assertRaises(ValueError):check_candidate(self.root)
    setattr(ContractGuards,'test_fixed_'+name.replace('/','_').replace('.','_'),test)
for token in ['sorry','admit','axiom','native_decide','sorryAx']:
    def test(self,token=token):
        p=self.root/'AxiomAuditV44.lean';p.write_text(p.read_text()+'\n'+token+'\n')
        with self.assertRaises(ValueError):check_extra(self.root)
    setattr(ContractGuards,'test_reject_'+token,test)
if __name__=='__main__':unittest.main()

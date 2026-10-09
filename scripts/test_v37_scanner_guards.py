"""A new required audit cannot disappear while old scanner fixtures remain intact."""
from pathlib import Path
import tempfile,unittest
from check_v37_proof_escapes import check_extra
class ScannerGuards(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.addCleanup(self.temp.cleanup)
        self.root=Path(self.temp.name);self.file=self.root/'AxiomAuditV37.lean'
        self.file.write_text('import Mukanov\n#print axioms Mukanov.Bosonic.symplectic_one_implements\n')
    def test_valid_source(self):self.assertEqual(check_extra(self.root),1)
    def test_missing_file(self):
        self.file.unlink()
        with self.assertRaises(ValueError):check_extra(self.root)
    def test_comments_strings(self):
        self.file.write_text('/- sorry /- axiom -/ admit -/\ndef x := "native_decide sorryAx"\n')
        self.assertEqual(check_extra(self.root),1)
for token in ['sorry','admit','axiom','native_decide','sorryAx']:
    def test(self,token=token):
        self.file.write_text(token+' escaped\n')
        with self.assertRaises(ValueError):check_extra(self.root)
    setattr(ScannerGuards,'test_reject_'+token,test)
if __name__=='__main__':unittest.main()

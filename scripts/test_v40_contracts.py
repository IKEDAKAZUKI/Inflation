#!/usr/bin/env python3
"""Regression tests for fixed mathematical scope and the new audit-source scanner."""
from pathlib import Path
import json,shutil,tempfile,unittest
from check_v40_contracts import check_candidate
from check_v40_proof_escapes import check_extra
ROOT=Path(__file__).resolve().parents[1]
FROZEN=json.loads((ROOT/'paper/REVIEW_V40_FROZEN.json').read_text())

class ContractGuards(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v40-contract-test-')
        self.root=Path(self.temp.name)
        for name in [*FROZEN,'paper/REVIEW_V40_FROZEN.json','Mukanov.lean']:
            p=self.root/name;p.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(ROOT/name,p)
    def tearDown(self): self.temp.cleanup()
    def test_fixed_candidate_passes(self):
        self.assertEqual(check_candidate(self.root)['total_targets'],3518)
    def test_unrooted_specification_rejected(self):
        p=self.root/'Mukanov.lean'
        p.write_text(p.read_text().replace('import Mukanov.Paper.ReviewV40Spec',''))
        with self.assertRaises(ValueError): check_candidate(self.root)
    def test_completion_promotion_rejected(self):
        p=self.root/'paper/REVIEW_V40_ACCEPTANCE.json'
        d=json.loads(p.read_text());d['full_paper_complete']=True;p.write_text(json.dumps(d))
        with self.assertRaises(ValueError): check_candidate(self.root)
    def test_quantitative_promotion_rejected(self):
        p=self.root/'paper/REVIEW_V40_ACCEPTANCE.json'
        d=json.loads(p.read_text());d['remaining_original_obligations']['quantitative_Williamson_logarithmic_negativity_formula']=True
        p.write_text(json.dumps(d))
        with self.assertRaises(ValueError): check_candidate(self.root)
    def test_recomputed_freeze_rejected(self):
        import hashlib
        p=self.root/'Mukanov/Paper/ReviewV40Spec.lean';p.write_text(p.read_text().replace('Matrix.det data.X ≤ 0','Matrix.det data.X < 0'))
        q=self.root/'paper/REVIEW_V40_FROZEN.json';d=json.loads(q.read_text());d[str(p.relative_to(self.root))]=hashlib.sha256(p.read_bytes()).hexdigest();q.write_text(json.dumps(d))
        with self.assertRaises(ValueError): check_candidate(self.root)
    def test_audit_symlink_rejected(self):
        p=self.root/'AxiomAuditV40.lean';q=self.root/'copy.txt';p.rename(q);p.symlink_to(q)
        with self.assertRaises(ValueError): check_candidate(self.root)
    def test_scanner_accepts_original(self): self.assertEqual(check_extra(self.root),1)
    def test_scanner_ignores_comments_and_strings(self):
        p=self.root/'AxiomAuditV40.lean';p.write_text(p.read_text()+'\n/- sorry /- axiom -/ admit -/\n#eval IO.println "sorryAx"\n')
        self.assertEqual(check_extra(self.root),1)
    def test_scanner_missing_source(self):
        (self.root/'AxiomAuditV40.lean').unlink()
        with self.assertRaises(ValueError):check_extra(self.root)

for name in FROZEN:
    def test(self,name=name):
        p=self.root/name;p.write_text(p.read_text()+'\n-- unexpected source change\n')
        with self.assertRaises(ValueError):check_candidate(self.root)
    setattr(ContractGuards,'test_frozen_'+name.replace('/','_').replace('.','_'),test)
for token in ('sorry','admit','axiom','native_decide','sorryAx'):
    def test(self,token=token):
        p=self.root/'AxiomAuditV40.lean';p.write_text(p.read_text()+'\n'+token+'\n')
        with self.assertRaises(ValueError):check_extra(self.root)
    setattr(ContractGuards,'test_scanner_reject_'+token,test)
if __name__=='__main__':unittest.main()

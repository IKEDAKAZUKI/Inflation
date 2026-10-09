#!/usr/bin/env python3
"""Regression tests for fixed mathematical scope and the new audit-source scanner."""
from pathlib import Path
import json,shutil,tempfile,unittest
from check_v38_contracts import check_candidate
from check_v38_proof_escapes import check_extra
ROOT=Path(__file__).resolve().parents[1]
FROZEN=json.loads((ROOT/'paper/REVIEW_V38_FROZEN.json').read_text())

class ContractGuards(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='inflation-v38-contract-test-')
        self.root=Path(self.temp.name)
        for name in [*FROZEN,'paper/REVIEW_V38_FROZEN.json','Mukanov.lean']:
            p=self.root/name;p.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(ROOT/name,p)
    def tearDown(self): self.temp.cleanup()
    def test_fixed_candidate_passes(self):
        self.assertEqual(check_candidate(self.root)['total_targets'],2873)
    def test_unrooted_specification_rejected(self):
        p=self.root/'Mukanov.lean'
        p.write_text(p.read_text().replace('import Mukanov.Paper.ReviewV38Spec',''))
        with self.assertRaises(ValueError): check_candidate(self.root)
    def test_completion_promotion_rejected(self):
        p=self.root/'paper/REVIEW_V38_ACCEPTANCE.json'
        d=json.loads(p.read_text());d['full_paper_complete']=True;p.write_text(json.dumps(d))
        with self.assertRaises(ValueError): check_candidate(self.root)
    def test_measure_prepare_promotion_rejected(self):
        p=self.root/'paper/REVIEW_V38_ACCEPTANCE.json'
        d=json.loads(p.read_text());d['remaining_original_obligations']['same_channel_normalized_general_measure_prepare_output']=True
        p.write_text(json.dumps(d))
        with self.assertRaises(ValueError): check_candidate(self.root)
    def test_recomputed_freeze_rejected(self):
        import hashlib
        p=self.root/'Mukanov/Paper/ReviewV38Spec.lean';p.write_text(p.read_text().replace('(1/1000:ℝ)','(1:ℝ)'))
        q=self.root/'paper/REVIEW_V38_FROZEN.json';d=json.loads(q.read_text());d[str(p.relative_to(self.root))]=hashlib.sha256(p.read_bytes()).hexdigest();q.write_text(json.dumps(d))
        with self.assertRaises(ValueError): check_candidate(self.root)
    def test_audit_symlink_rejected(self):
        p=self.root/'AxiomAuditV38.lean';q=self.root/'copy.txt';p.rename(q);p.symlink_to(q)
        with self.assertRaises(ValueError): check_candidate(self.root)
    def test_scanner_accepts_original(self): self.assertEqual(check_extra(self.root),1)
    def test_scanner_ignores_comments_and_strings(self):
        p=self.root/'AxiomAuditV38.lean';p.write_text(p.read_text()+'\n/- sorry /- axiom -/ admit -/\n#eval IO.println "sorryAx"\n')
        self.assertEqual(check_extra(self.root),1)
    def test_scanner_missing_source(self):
        (self.root/'AxiomAuditV38.lean').unlink()
        with self.assertRaises(ValueError):check_extra(self.root)

for name in FROZEN:
    def test(self,name=name):
        p=self.root/name;p.write_text(p.read_text()+'\n-- unexpected source change\n')
        with self.assertRaises(ValueError):check_candidate(self.root)
    setattr(ContractGuards,'test_frozen_'+name.replace('/','_').replace('.','_'),test)
for token in ('sorry','admit','axiom','native_decide','sorryAx'):
    def test(self,token=token):
        p=self.root/'AxiomAuditV38.lean';p.write_text(p.read_text()+'\n'+token+'\n')
        with self.assertRaises(ValueError):check_extra(self.root)
    setattr(ContractGuards,'test_scanner_reject_'+token,test)
if __name__=='__main__':unittest.main()

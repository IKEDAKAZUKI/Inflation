#!/usr/bin/env python3
from pathlib import Path
import copy, json, unittest
from check_claims import validate
from test_v21_contract_guards import SourceScopeV21Guards
from test_v22_contract_guards import SourceScopeV22Guards
from test_v23_contract_guards import SourceScopeV23Guards
from test_v24_contract_guards import SourceScopeV24Guards
from test_v25_contract_guards import SourceScopeV25Guards
from test_v26_contract_guards import SourceScopeV26Guards
from test_v27_contract_guards import SourceScopeV27Guards
from test_v28_contract_guards import SourceScopeV28Guards
from test_v29_contract_guards import SourceScopeV29Guards
from test_boundary_certificate_guards import BoundaryCertificateGuards
from test_hankel_certificate_guards import HankelCertificateGuards
class ClaimGuards(unittest.TestCase):
    def setUp(self):
        self.m=json.loads(Path("paper/CLAIMS.yaml").read_text())
        self.raw=Path("paper/manuscript/main.tex").read_bytes()
        self.sha=Path("paper/MANUSCRIPT_SHA256").read_text().strip()
    def test_current(self): self.assertGreater(len(validate(self.m,self.raw,self.sha)),0)
    def test_unknown_status(self):
        self.m['claims'][0]['status']='COMPLETE_BY_ASSERTION'
        with self.assertRaises(ValueError):validate(self.m,self.raw,self.sha)
    def test_unknown_category(self):
        self.m['claims'][0]['category']='UNKNOWN'
        with self.assertRaises(ValueError):validate(self.m,self.raw,self.sha)
    def test_missing_proposition(self):
        self.m['claims']=[c for c in self.m['claims'] if c['category']!='PROPOSITION']
        with self.assertRaises(ValueError):validate(self.m,self.raw,self.sha)
    def test_missing_corollary(self):
        self.m['claims']=[c for c in self.m['claims'] if c['category']!='COROLLARY']
        with self.assertRaises(ValueError):validate(self.m,self.raw,self.sha)
    def test_missing_lemma(self):
        self.m['claims']=[c for c in self.m['claims'] if c['category']!='LEMMA']
        with self.assertRaises(ValueError):validate(self.m,self.raw,self.sha)
    def test_duplicate(self):
        self.m['claims'].append(self.m['claims'][0])
        with self.assertRaises(ValueError):validate(self.m,self.raw,self.sha)
    def test_source_changed(self):
        with self.assertRaises(ValueError):validate(self.m,self.raw+b' ',self.sha)
if __name__=='__main__':unittest.main()

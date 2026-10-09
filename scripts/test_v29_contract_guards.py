#!/usr/bin/env python3
"""Mutation tests are scope guards, not substitutes for the proof checker."""
import json,re,unittest
from pathlib import Path
from check_v29_contracts import validate,CONTRACTS,BRIDGES,PENDING
class SourceScopeV29Guards(unittest.TestCase):
    def setUp(self):
        self.old=Path("paper/history/AXIOM_TARGETS_v28.json").read_bytes()
        self.targets=json.loads(Path("paper/AXIOM_TARGETS.json").read_text())
        self.spec=Path("Mukanov/Paper/ReviewV29Spec.lean").read_text()
        self.sources={n:(Path("Mukanov/Bosonic")/n).read_text() for n in BRIDGES}
        self.acceptance=json.loads(Path("paper/REVIEW_V29_ACCEPTANCE.json").read_text())
    def check(self): validate(self.old,self.targets,self.spec,self.sources,self.acceptance)
    def test_current(self): self.check()
    def test_baseline_bytes(self):
        self.old+=b" "
        with self.assertRaises(ValueError): self.check()
    def test_baseline_target_removed(self):
        self.targets.remove(json.loads(self.old)[0])
        with self.assertRaises(ValueError): self.check()
    def test_duplicate_target(self):
        self.targets.append(self.targets[0])
        with self.assertRaises(ValueError): self.check()
    def test_extra_ci(self):
        self.acceptance["maximum_new_hosted_runs_requested"]=2
        with self.assertRaises(ValueError): self.check()
    def test_general_xy_assumption_hidden(self):
        self.acceptance["general_XY_covariance_identification_is_still_hypothesis"]=False
        with self.assertRaises(ValueError): self.check()
    def test_comment_cannot_replace_proposition(self):
        self.spec=self.spec.replace("def OriginalHSReferencePT : Prop :=","/- def OriginalHSReferencePT : Prop := -/ def Altered : Prop :=",1)
        with self.assertRaises(ValueError): self.check()
def change_spec(name):
    def test(self):
        needle="def "+name+" : Prop :="
        self.assertIn(needle,self.spec)
        self.spec=self.spec.replace(needle,needle+" True →",1)
        with self.assertRaises(ValueError): self.check()
    return test
def remove_target(name):
    def test(self):
        self.targets.remove("Mukanov.PaperSpecV29."+name)
        with self.assertRaises(ValueError): self.check()
    return test
for name,record in CONTRACTS.items():
    setattr(SourceScopeV29Guards,"test_proposition_"+name,change_spec(name))
    setattr(SourceScopeV29Guards,"test_target_"+name,remove_target(record["theorem"]))
def change_bridge(filename,token):
    def test(self):
        self.assertIn(token,self.sources[filename])
        self.sources[filename]=self.sources[filename].replace(token,"REMOVED_BRIDGE")
        with self.assertRaises(ValueError): self.check()
    return test
for filename,tokens in BRIDGES.items():
    setattr(SourceScopeV29Guards,"test_bridge_"+Path(filename).stem,change_bridge(filename,tokens[-1]))
def promote(key):
    def test(self):
        self.acceptance[key]=True
        with self.assertRaises(ValueError): self.check()
    return test
for key in PENDING:
    setattr(SourceScopeV29Guards,"test_pending_"+key,promote(key))
if __name__=="__main__": unittest.main()

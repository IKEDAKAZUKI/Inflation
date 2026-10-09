#!/usr/bin/env python3
"""Mutation checks for the latest-PDF analytic acceptance boundary."""
from pathlib import Path
import json,tempfile,unittest
from latest_pdf_core_audit import (check,load,sha,validate_spec_text,validate_boundary_text,
 validate_axioms_text,validate_types_text,verify_hashes,core_closure)
ROOT=Path(__file__).resolve().parents[1]

class LatestPDFCoreGuards(unittest.TestCase):
 @classmethod
 def setUpClass(cls):
  cls.manifest=load(ROOT/'paper/LATEST_PDF_V48_MANIFEST.json')
  cls.statements=load(ROOT/'paper/LATEST_PDF_V48_STATEMENTS.json')
  cls.spec=(ROOT/'Mukanov/Paper/LatestPDFCoreSpec.lean').read_text()
  cls.boundary=(ROOT/'Mukanov/Persistent/GeneralUVPositiveFrequency.lean').read_text()

 def test_current_source_and_all_protected_files(self):
  r=check(ROOT)
  self.assertEqual(r['full_type_specifications'],26)
  self.assertEqual(r['new_modules'],9)
  self.assertFalse(r['numerical_branches_built'])

 def test_each_complete_type_is_checked(self):
  self.assertEqual(validate_spec_text(self.spec,self.statements),26)
  for name in self.statements:
   with self.subTest(name=name):
    bad=self.spec.replace('def '+name+' : Prop :=','def '+name+' : Prop := True ∧',1)
    with self.assertRaises(ValueError):validate_spec_text(bad,self.statements)

 def test_nonpositive_boundary_keeps_zero(self):
  bad=self.spec.replace('Matrix.det data.X≤0','Matrix.det data.X<0',1)
  self.assertNotEqual(bad,self.spec)
  with self.assertRaises(ValueError):validate_spec_text(bad,self.statements)

 def test_joint_preparation_cannot_be_tied_to_environment(self):
  bad=self.spec.replace('∀ VE : Mat2,VE.PosSemidef →','∀ VE : Mat2,VE.PosSemidef → False →',1)
  with self.assertRaises(ValueError):validate_spec_text(bad,self.statements)

 def test_exact_epsilon_cannot_be_replaced(self):
  bad=self.spec.replace('C*d.epsUV t','C*(d.epsUV t+1)',1)
  self.assertNotEqual(bad,self.spec)
  with self.assertRaises(ValueError):validate_spec_text(bad,self.statements)

 def test_bd_boundary_is_independent(self):
  validate_boundary_text(self.boundary)
  bad=self.boundary.replace('LocallyACPositiveModes M ∧','LocallyACPositiveModes M ∧ modeCovariance (M 1)=0 ∧',1)
  with self.assertRaises(ValueError):validate_boundary_text(bad)

 def test_bd_raw_equation_required(self):
  bad=self.boundary.replace('HasDerivAt M (complexify4 (d.rawGenerator x)*M x) x','True',1)
  with self.assertRaises(ValueError):validate_boundary_text(bad)

 def test_fingerprint_rejects_modified_or_missing_source(self):
  with tempfile.TemporaryDirectory() as d:
   root=Path(d);p=root/'a.lean';p.write_text('original')
   expected={'a.lean':sha(p)};verify_hashes(root,expected)
   p.write_text('replacement')
   with self.assertRaises(ValueError):verify_hashes(root,expected)
   p.unlink()
   with self.assertRaises(ValueError):verify_hashes(root,expected)

 def test_whole_numerical_root_rejected(self):
  with self.assertRaises(ValueError):core_closure(ROOT,'Mukanov')

 def test_analytic_closure_exact(self):
  self.assertEqual(core_closure(ROOT,self.manifest['entry']),self.manifest['core_closure'])
  self.assertFalse(any('.FiniteTurn.Cells.' in x for x in self.manifest['core_closure']))

 def audit(self,inside):
  return 'LATEST_PDF_V48_AXIOMS_BEGIN\n'+inside+'\nLATEST_PDF_V48_AXIOMS_END\n'

 def test_allowed_axioms_and_universe_parameters(self):
  text=self.audit("'A' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]\n'B' does not depend on any axioms")
  self.assertTrue(validate_axioms_text(text,['A','B'])['passed'])

 def test_unapproved_axiom_rejected(self):
  with self.assertRaises(ValueError):validate_axioms_text(self.audit("'A' depends on axioms: [newOracle]"),['A'])

 def test_missing_duplicate_and_substituted_targets_rejected(self):
  for text in ["'A' does not depend on any axioms", "'A' does not depend on any axioms\n'A' does not depend on any axioms", "'A' does not depend on any axioms\n'C' does not depend on any axioms"]:
   with self.subTest(text=text):
    with self.assertRaises(ValueError):validate_axioms_text(self.audit(text),['A','B'])

 def test_incomplete_and_error_logs_rejected(self):
  for text in ['LATEST_PDF_V48_AXIOMS_BEGIN',self.audit("error: declaration failed\n'A' does not depend on any axioms"),self.audit("'A' depends on axioms: [sorryAx]")]:
   with self.assertRaises(ValueError):validate_axioms_text(text,['A'])

 def test_full_type_log_required(self):
  with self.assertRaises(ValueError):validate_types_text('LATEST_PDF_V48_TYPES_BEGIN\nLATEST_PDF_V48_TYPES_END',self.manifest['type_targets'])

 def test_source_registry_does_not_relabel_old_tex(self):
  r=load(ROOT/'paper/LATEST_PDF_SOURCE_V48.json')
  self.assertFalse(r['matching_TeX_obtained'])
  self.assertFalse(r['old_TeX_claimed_as_source_of_latest_PDF'])
  self.assertEqual(r['pdf']['pages'],21)
  self.assertEqual(r['authors'],['Kazuki Ikeda','Yaron Oz'])

if __name__=='__main__':unittest.main()

#!/usr/bin/env python3
"""Regression tests for the additive seventeenth audit block and original fail-closed parser."""
from pathlib import Path
import unittest
from v47_audit import V47_BEGIN,V47_END,validate_new_region,split_new_block,normalize
from check_axioms import validate_source

NAMES={'Example.alpha','Example.beta'}
GOOD=(V47_BEGIN+"\n'Example.alpha' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
      "'Example.beta' does not depend on any axioms\n"+V47_END+'\n')
SOURCE=('import Example\n#eval IO.println "'+V47_BEGIN+'"\n'
        '#print axioms Example.alpha\n#print axioms Example.beta\n'
        '#eval IO.println "'+V47_END+'"\n')

class AuditGuards(unittest.TestCase):
    def test_valid_output(self):
        self.assertEqual(validate_new_region(GOOD,NAMES),2)
    def test_valid_source(self):
        self.assertEqual(validate_source(normalize(SOURCE),NAMES),2)
    def test_valid_split(self):
        before,after=split_new_block('older audit\n'+GOOD)
        self.assertEqual(before,'older audit\n')
        self.assertEqual(after,GOOD)
    def test_empty_target_set(self):
        with self.assertRaises(ValueError): validate_new_region(GOOD,set())
    def test_commented_marker_not_active(self):
        bad=SOURCE.replace('#eval IO.println "'+V47_BEGIN+'"','-- #eval IO.println "'+V47_BEGIN+'"')
        with self.assertRaises(ValueError): validate_source(normalize(bad),NAMES)
    def test_nested_comment_hides_target(self):
        bad=SOURCE.replace('#print axioms Example.alpha','/- nested /- inner -/ #print axioms Example.alpha -/')
        with self.assertRaises(ValueError): validate_source(normalize(bad),NAMES)
    def test_unterminated_comment(self):
        with self.assertRaises(ValueError): validate_source(normalize(SOURCE+'/-'),NAMES)
    def test_source_target_outside_block(self):
        bad=SOURCE.replace('#print axioms Example.alpha\n','')+'#print axioms Example.alpha\n'
        with self.assertRaises(ValueError): validate_source(normalize(bad),NAMES)
    def test_source_duplicate_target(self):
        bad=SOURCE.replace('#print axioms Example.alpha','#print axioms Example.alpha\n#print axioms Example.alpha')
        with self.assertRaises(ValueError): validate_source(normalize(bad),NAMES)

MUTATIONS={
 'missing_begin':lambda s:s.replace(V47_BEGIN,''),
 'missing_end':lambda s:s.replace(V47_END,''),
 'duplicate_begin':lambda s:s+V47_BEGIN,
 'duplicate_end':lambda s:s+V47_END,
 'reverse_markers':lambda s:s.replace(V47_BEGIN,'TEMP').replace(V47_END,V47_BEGIN).replace('TEMP',V47_END),
 'missing_target':lambda s:s.replace("'Example.beta' does not depend on any axioms\n",''),
 'duplicate_target':lambda s:s.replace(V47_END,"'Example.beta' does not depend on any axioms\n"+V47_END),
 'unexpected_target':lambda s:s.replace('Example.beta','Example.gamma'),
 'sorry_dependency':lambda s:s.replace('propext','sorryAx'),
 'unapproved_dependency':lambda s:s.replace('propext','untrustedExtraAxiom'),
 'reduction_escape':lambda s:s.replace('propext','Lean.ofReduceBool'),
 'lean_error':lambda s:s+'error: bad proof\n',
 'lean_parenthesized_error':lambda s:s+'error(lean): bad proof\n',
 'panic':lambda s:s+'panic\n',
 'truncated_record':lambda s:s.replace("'Example.beta' does not depend on any axioms", "'Example.beta' depends on axioms: [propext"),
 'unparsed_record':lambda s:s.replace(V47_END,'bogus depends on axioms: [propext]\n'+V47_END),
 'record_outside':lambda s:s+"'Example.gamma' does not depend on any axioms\n",
}
for name,mutate in MUTATIONS.items():
    def test(self,mutate=mutate):
        with self.assertRaises(ValueError): validate_new_region(mutate(GOOD),NAMES)
    setattr(AuditGuards,'test_reject_'+name,test)

if __name__=='__main__': unittest.main()

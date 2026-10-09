#!/usr/bin/env python3
import unittest, json
from pathlib import Path
from test_source_version_guards import SourceVersionGateTests
from check_axioms import validate, validate_source, BEGIN, END
class AuditGuards(unittest.TestCase):
    def setUp(self):
        self.expected = {"Mukanov.a", "Mukanov.b"}
        self.good = BEGIN + "\n'Mukanov.a' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n'Mukanov.b' does not depend on any axioms\n" + END
    def rejects(self, text):
        with self.assertRaises(ValueError): validate(text, self.expected)
    def test_complete(self): self.assertEqual(validate(self.good, self.expected), 2)
    def test_error_after_valid(self): self.rejects(self.good + "\nerror: failed later")
    def test_partial_set(self): self.rejects(BEGIN + "\n'Mukanov.a' depends on axioms: [propext]\n" + END)
    def test_missing_end(self): self.rejects(self.good.replace(END, ""))
    def test_duplicate(self): self.rejects(self.good.replace(END, "'Mukanov.a' depends on axioms: []\n" + END))
    def test_unknown_axiom(self): self.rejects(self.good.replace("Quot.sound", "Mukanov.hiddenAssumption"))
    def test_sorry(self): self.rejects(self.good.replace("Quot.sound", "sorryAx"))
    def test_truncated_bracket(self): self.rejects(self.good.replace("Quot.sound]", "Quot.sound"))
    def test_out_of_region(self): self.rejects(self.good + "\n'Mukanov.c' depends on axioms: []")
    def test_misordered_markers(self): self.rejects(END + self.good.replace(END, ""))
class AuditSourceGuards(unittest.TestCase):
    def setUp(self):
        self.expected = {"Mukanov.a", "Mukanov.b"}
        self.begin = '#eval IO.println "AXIOM_AUDIT_BEGIN"\n'
        self.end = '#eval IO.println "AXIOM_AUDIT_END"\n'
        self.good = self.begin + '#print axioms Mukanov.a\n#print axioms Mukanov.b\n' + self.end
    def rejects(self, text):
        with self.assertRaises(ValueError): validate_source(text, self.expected)
    def test_current_project_source(self):
        targets = json.loads(Path("paper/AXIOM_TARGETS.json").read_text())
        self.assertEqual(validate_source(Path("AxiomAudit.lean").read_text(), set(targets)), len(targets))
    def test_complete_source(self): self.assertEqual(validate_source(self.good, self.expected), 2)
    def test_target_after_end(self):
        self.rejects(self.good.replace('#print axioms Mukanov.b\n', '') + '#print axioms Mukanov.b\n')
    def test_target_before_begin(self):
        self.rejects('#print axioms Mukanov.b\n' + self.good.replace('#print axioms Mukanov.b\n', ''))
    def test_missing_source_end(self): self.rejects(self.good.replace(self.end, ''))
    def test_commented_source_end(self): self.rejects(self.good.replace(self.end, '/- ' + self.end + ' -/'))
    def test_duplicate_source_end(self): self.rejects(self.good + self.end)
    def test_reversed_source_markers(self): self.rejects(self.end + self.good.replace(self.end, ''))
    def test_duplicate_source_target(self): self.rejects(self.good.replace(self.end, '#print axioms Mukanov.a\n' + self.end))
    def test_missing_source_target(self): self.rejects(self.good.replace('#print axioms Mukanov.b\n', ''))
    def test_comment_noise_ignored(self):
        text = '/- ' + self.end + ' #print axioms Mukanov.fake -/\n' + self.good
        self.assertEqual(validate_source(text, self.expected), 2)

if __name__ == "__main__": unittest.main()

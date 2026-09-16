#!/usr/bin/env python3
import unittest
from test_source_version_guards import SourceVersionGateTests
from check_axioms import validate, BEGIN, END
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
if __name__ == "__main__": unittest.main()

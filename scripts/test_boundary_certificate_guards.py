#!/usr/bin/env python3
"""Negative source-integrity guards; these do not replace Lean interval proofs."""
from pathlib import Path
import unittest
from check_boundary_certificate import ROOT, TARGET, generated_bytes, validate


class BoundaryCertificateGuards(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.expected = generated_bytes()
        cls.actual = (ROOT / TARGET).read_bytes()

    def test_current_reproduces(self):
        validate(self.expected, self.actual)

    def test_changed_input_bound_rejected(self):
        altered = self.actual.replace(b"46579622/100000", b"46579621/100000", 1)
        self.assertNotEqual(altered, self.actual)
        with self.assertRaises(ValueError):
            validate(self.expected, altered)

    def test_missing_proof_suffix_rejected(self):
        with self.assertRaises(ValueError):
            validate(self.expected, self.actual[:-100])

    def test_extra_declaration_rejected(self):
        with self.assertRaises(ValueError):
            validate(self.expected, self.actual + b"\naxiom unverified_bound : False\n")

    def test_empty_evidence_rejected(self):
        with self.assertRaises(ValueError):
            validate(self.expected, b"")


if __name__ == "__main__":
    unittest.main()

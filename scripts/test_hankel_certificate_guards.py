#!/usr/bin/env python3
"""Negative source-integrity tests, independent of mathematical Lean checks."""
from pathlib import Path
import unittest
from check_hankel_certificate import ROOT, generated_sources, validate


class HankelCertificateGuards(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.expected = generated_sources()
        cls.actual = {name: (ROOT / name).read_bytes() for name in cls.expected}

    def test_current_sources_reproduce(self):
        validate(self.expected, self.actual)

    def test_missing_module_rejected(self):
        actual = dict(self.actual)
        actual.pop(next(iter(actual)))
        with self.assertRaises(ValueError):
            validate(self.expected, actual)

    def test_altered_hankel_bound_rejected(self):
        actual = dict(self.actual)
        name = 'Mukanov/QSI/HankelBenchmark.lean'
        actual[name] = actual[name].replace(b'46579622/100000', b'46579621/100000', 1)
        self.assertNotEqual(actual[name], self.actual[name])
        with self.assertRaises(ValueError):
            validate(self.expected, actual)

    def test_truncated_gamma_proof_rejected(self):
        actual = dict(self.actual)
        name = 'Mukanov/QSI/HankelGammaNu.lean'
        actual[name] = actual[name][:-100]
        with self.assertRaises(ValueError):
            validate(self.expected, actual)

    def test_injected_axiom_rejected(self):
        actual = dict(self.actual)
        name = 'Mukanov/QSI/HankelBesselNu.lean'
        actual[name] += b'\naxiom unchecked_input : False\n'
        with self.assertRaises(ValueError):
            validate(self.expected, actual)

    def test_extra_module_rejected(self):
        actual = dict(self.actual)
        actual['Unexpected.lean'] = b'example : True := True.intro'
        with self.assertRaises(ValueError):
            validate(self.expected, actual)


if __name__ == '__main__':
    unittest.main()

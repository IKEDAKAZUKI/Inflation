#!/usr/bin/env python3
"""Negative guards against accidental weakening of source or audit coverage."""
import json
import unittest
from check_v21_contracts import ROOT, validate


class SourceScopeV21Guards(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.baseline = (ROOT / "paper/history/AXIOM_TARGETS_v20.json").read_bytes()
        cls.targets = json.loads((ROOT / "paper/AXIOM_TARGETS.json").read_text())
        cls.spec = (ROOT / "Mukanov/Paper/ReviewV21Spec.lean").read_text()

    def test_actual_contracts_pass(self):
        validate(self.baseline, self.targets, self.spec)

    def test_old_target_removal_rejected(self):
        with self.assertRaises(ValueError):
            validate(self.baseline, self.targets[1:], self.spec)

    def test_modified_baseline_rejected(self):
        with self.assertRaises(ValueError):
            validate(self.baseline + b" ", self.targets, self.spec)

    def test_duplicate_target_rejected(self):
        with self.assertRaises(ValueError):
            validate(self.baseline, self.targets + [self.targets[0]], self.spec)

    def test_continuous_coefficient_substitution_rejected(self):
        modified = self.spec.replace("LocallyIntegrableOn d.rawGenerator", "ContinuousOn d.rawGenerator")
        with self.assertRaises(ValueError):
            validate(self.baseline, self.targets, modified)

    def test_zero_environment_variation_rejected(self):
        modified = self.spec.replace("modeEnvironmentPeriodError N r t", "0")
        with self.assertRaises(ValueError):
            validate(self.baseline, self.targets, modified)

    def test_wrong_physical_mass_rejected(self):
        modified = self.spec.replace("massRatio^2+r^2", "massRatio^2")
        with self.assertRaises(ValueError):
            validate(self.baseline, self.targets, modified)


if __name__ == "__main__":
    unittest.main()

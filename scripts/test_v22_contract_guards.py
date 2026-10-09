#!/usr/bin/env python3
"""Textual regression guards are additional to, not replacements for, Lean."""
from pathlib import Path
import json
import unittest
from check_v22_contracts import validate

class SourceScopeV22Guards(unittest.TestCase):
    def setUp(self):
        self.raw=Path("paper/history/AXIOM_TARGETS_v21.json").read_bytes()
        self.targets=json.loads(Path("paper/AXIOM_TARGETS.json").read_text())
        self.spec=Path("Mukanov/Paper/ReviewV22Spec.lean").read_text()
    def test_current_v22(self):
        validate(self.raw,self.targets,self.spec)
    def test_baseline_bytes(self):
        with self.assertRaises(ValueError): validate(self.raw+b" ",self.targets,self.spec)
    def test_baseline_target_loss(self):
        with self.assertRaises(ValueError): validate(self.raw,self.targets[1:],self.spec)
    def test_duplicate_target(self):
        with self.assertRaises(ValueError): validate(self.raw,self.targets+[self.targets[0]],self.spec)
    def test_boundary_sign(self):
        with self.assertRaises(ValueError): validate(self.raw,self.targets,self.spec.replace("‖v+Complex.exp","‖v-Complex.exp"))
    def test_inverse_square_rate(self):
        with self.assertRaises(ValueError): validate(self.raw,self.targets,self.spec.replace("(8*X^2)","(8*X)"))
    def test_finite_L1_envelope(self):
        with self.assertRaises(ValueError): validate(self.raw,self.targets,self.spec.replace("∀ l>0, ∀ b≥l, ∃ M≥0, ∀ i","∀ i, ∀ l>0, ∀ b≥l, ∃ M≥0"))
    def test_supplied_instead_of_constructed_W(self):
        with self.assertRaises(ValueError): validate(self.raw,self.targets,self.spec.replace("∃ W : ι → ℝ → Mat4","∀ W : ι → ℝ → Mat4"))
    def test_continuity_substitution(self):
        bad=self.spec.replace("0≤cK → 0≤E", "(∀ i, Continuous (d i).rawGenerator) → 0≤cK → 0≤E")
        with self.assertRaises(ValueError): validate(self.raw,self.targets,bad)

if __name__ == "__main__": unittest.main()

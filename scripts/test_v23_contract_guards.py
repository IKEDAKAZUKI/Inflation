#!/usr/bin/env python3
"""Mutations target source scope, not just successful string searches."""
from pathlib import Path
import json
import unittest
from check_v23_contracts import validate

class SourceScopeV23Guards(unittest.TestCase):
    def setUp(self):
        self.baseline=Path("paper/history/AXIOM_TARGETS_v22.json").read_bytes()
        self.targets=json.loads(Path("paper/AXIOM_TARGETS.json").read_text())
        self.spec=Path("Mukanov/Paper/ReviewV23Spec.lean").read_text()
        self.op=Path("Mukanov/Bosonic/FockTrace.lean").read_text()
    def run_guard(self,spec=None,op=None,targets=None,baseline=None):
        validate(self.baseline if baseline is None else baseline,
                 self.targets if targets is None else targets,
                 self.spec if spec is None else spec,self.op if op is None else op)
    def test_current(self):self.run_guard()
    def test_baseline_replacement(self):
        with self.assertRaises(ValueError):self.run_guard(baseline=self.baseline+b" ")
    def test_baseline_target_removed(self):
        with self.assertRaises(ValueError):self.run_guard(targets=self.targets[1:])
    def test_duplicate(self):
        with self.assertRaises(ValueError):self.run_guard(targets=self.targets+[self.targets[0]])
    def test_supplied_W(self):
        with self.assertRaises(ValueError):self.run_guard(spec=self.spec.replace("∃ W : ι → ℝ → Mat4","∀ W : ι → ℝ → Mat4"))
    def test_wrong_mass_convention(self):
        with self.assertRaises(ValueError):self.run_guard(spec=self.spec.replace("((bare i)^2+(r i)^2)","((bare i)^2)"))
    def test_assumed_uv_certificate(self):
        with self.assertRaises(ValueError):self.run_guard(spec=self.spec.replace("0<ell → 0≤R", "UVHypotheses d ell c → 0<ell → 0≤R"))
    def test_retained_environment_frozen(self):
        with self.assertRaises(ValueError):self.run_guard(spec=self.spec.replace("modeEnvironment (N i) (periodShift (r i) t)","modeEnvironment (N i) t"))
    def test_quadratic_environment_rate_lost(self):
        with self.assertRaises(ValueError):self.run_guard(spec=self.spec.replace("2*K^2/t^2","2*K/t"))
    def test_input_vector_not_infinite(self):
        with self.assertRaises(ValueError):self.run_guard(spec=self.spec.replace("∑' k,(c k : ℂ) • ket (k,k)","ket (0,0)"))
    def test_truncation_renormalized(self):
        with self.assertRaises(ValueError):self.run_guard(spec=self.spec.replace("fockTrace rhoK=((1-lam^(2*K):ℝ):ℂ)","fockTrace rhoK=1"))
    def test_wrong_pt_tail(self):
        with self.assertRaises(ValueError):self.run_guard(spec=self.spec.replace("(2*lam^K-lam^(2*K))","lam^K"))
    def test_output_claim_substituted(self):
        with self.assertRaises(ValueError):self.run_guard(spec=self.spec.replace("def OriginalTMSVInput : Prop :=","def OriginalTMSVOutput : Prop :="))
    def test_weighted_domain_missing(self):
        with self.assertRaises(ValueError):self.run_guard(spec=self.spec.replace("CFC.abs pt","pt"))
    def test_trace_norm_not_actual_absolute_value(self):
        with self.assertRaises(ValueError):self.run_guard(op=self.op.replace("CFC.abs T (ket i)","T (ket i)"))
    def test_no_global_pt_target(self):
        with self.assertRaises(ValueError):self.run_guard(targets=[t for t in self.targets if t!="Mukanov.PaperSpecV23.noGlobalBoundedPT_checked"])

if __name__=="__main__":unittest.main()

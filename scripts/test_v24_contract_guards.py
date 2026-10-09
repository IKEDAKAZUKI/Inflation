#!/usr/bin/env python3
"""Mutations supplement the independent v24 Lean contracts; never prove them."""
from pathlib import Path
import copy
import json
import unittest
from check_v24_contracts import validate,SOURCE_PATHS,OPEN_FLAGS

class SourceScopeV24Guards(unittest.TestCase):
    def setUp(self):
        self.baseline=Path("paper/history/AXIOM_TARGETS_v23.json").read_bytes()
        self.targets=json.loads(Path("paper/AXIOM_TARGETS.json").read_text())
        self.sources={k:Path(p).read_text() for k,p in SOURCE_PATHS.items()}
        self.acceptance=json.loads(Path("paper/REVIEW_V24_ACCEPTANCE.json").read_text())
    def check(self,**changes):
        data=dict(baseline=self.baseline,targets=self.targets,sources=self.sources,acceptance=self.acceptance)
        data.update(changes)
        validate(**data)
    def mutated(self,key,old,new):
        self.assertIn(old,self.sources[key])
        s=copy.copy(self.sources);s[key]=s[key].replace(old,new)
        with self.assertRaises(ValueError):self.check(sources=s)
    def test_current(self):self.check()
    def test_baseline_bytes(self):
        with self.assertRaises(ValueError):self.check(baseline=self.baseline+b" ")
    def test_old_target_removed(self):
        with self.assertRaises(ValueError):self.check(targets=self.targets[1:])
    def test_duplicate_target(self):
        with self.assertRaises(ValueError):self.check(targets=self.targets+[self.targets[0]])
    def test_independent_target_removed(self):
        with self.assertRaises(ValueError):self.check(targets=[t for t in self.targets if t!="Mukanov.PaperSpecV24.originalActualPhaseOutput_checked"])
    def test_finite_domain_erased(self):
        self.mutated("spec","∀ ht : IsFockTraceClass T","∀ ht : True")
    def test_identity_infinity_erased(self):
        self.mutated("spec","extendedFockTraceNorm (1 : FockOperator ℕ)=∞","extendedFockTraceNorm (1 : FockOperator ℕ)=0")
    def test_raw_selector_global_norm(self):
        s=copy.copy(self.sources)
        s["domain"]+="\ninstance rawBad : Norm (FockOperator ℕ) := ⟨fockTraceNorm⟩\n"
        with self.assertRaises(ValueError):self.check(sources=s)
    def test_cross_moment_wrong(self):
        self.mutated("spec","(k+1:ℝ)*c k*c (k+1)","(k+1:ℝ)*c k*c k")
    def test_quadrature_domain_erased(self):
        self.mutated("spec","HasQuadratureImage i psi (R i)","True")
    def test_energy_convention_changed(self):
        self.mutated("spec","-omega/2=n*omega","=n*omega")
    def test_signed_operator_called_density(self):
        self.mutated("spec","let G : FockOperator ℕ := ∑' k","let G : FockDensity ℕ := ∑' k")
    def test_signed_branch_changed(self):
        self.mutated("spec","((2*nu-1)/(2*nu+1))^k","((2*nu+1)/(2*nu+1))^k")
    def test_absolute_value_not_proved(self):
        self.mutated("signed","CFC.sqrt_eq_iff","unprovedAbsoluteValue")
    def test_CP_replaced_by_plain_function(self):
        self.mutated("spec","∃ Phi : FockOperator ι →CP FockOperator κ","∃ Phi : FockOperator ι → FockOperator κ")
    def test_normality_erased(self):
        self.mutated("spec","IsLUB s A → IsLUB (Phi '' s) (Phi A)","True")
    def test_reference_type_fixed(self):
        self.mutated("spec","∀ (ι κ : Type) (u : ι → ℂ)","∀ (ι : Type) (u : ι → ℂ)")
    def test_second_limit_erased(self):
        self.mutated("spec","Tendsto (fun K=>fockTraceNorm (pt-tmsvPhasePTCutoff n z hz K)) atTop (𝓝 0)","True")
    def test_PT_difference_domain_erased(self):
        self.mutated("spec","IsFockTraceClass (pt-tmsvPhasePTCutoff n z hz K)","True")
    def test_cutoff_renormalized(self):
        self.mutated("spec","fockTrace (tmsvPhaseCutoff n z hz K)=((1-lam^(2*K):ℝ):ℂ)","fockTrace (tmsvPhaseCutoff n z hz K)=1")
    def test_actual_kernel_replaced(self):
        self.mutated("spec","improperIntegralAtTop (msDressedOscillation r xStar)","improperIntegralAtTop (replacementKernel r xStar)")
    def test_old_boundary_replaced(self):
        self.mutated("spec","X+msBoundaryTerm r xStar X","X+msSecondBoundary r xStar X")
    def test_unproved_scope_promotion(self):
        for flag in OPEN_FLAGS:
            with self.subTest(flag=flag):
                a=copy.copy(self.acceptance);a[flag]=True
                with self.assertRaises(ValueError):self.check(acceptance=a)

if __name__=="__main__":unittest.main()

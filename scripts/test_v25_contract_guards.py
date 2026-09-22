#!/usr/bin/env python3
"""Negative source-scope tests, additional to the complete Lean audit."""
from pathlib import Path
import copy,json,unittest
from check_v25_contracts import validate,NAMES

class SourceScopeV25Guards(unittest.TestCase):
    def setUp(self):
        self.old=Path("paper/history/AXIOM_TARGETS_v24.json").read_bytes()
        self.targets=json.loads(Path("paper/AXIOM_TARGETS.json").read_text())
        self.spec=Path("Mukanov/Paper/ReviewV25Spec.lean").read_text()
        self.sources={p.name:p.read_text() for p in Path("Mukanov/Bosonic").glob("*.lean")}
    def check(self,old=None,targets=None,spec=None,sources=None):
        validate(self.old if old is None else old,self.targets if targets is None else targets,
                 self.spec if spec is None else spec,self.sources if sources is None else sources)
    def bad_spec(self,old,new):
        changed=self.spec.replace(old,new)
        self.assertNotEqual(changed,self.spec)
        with self.assertRaises(ValueError):self.check(spec=changed)
    def bad_source(self,name,old,new):
        sources=copy.copy(self.sources);sources[name]=sources[name].replace(old,new)
        self.assertNotEqual(sources[name],self.sources[name])
        with self.assertRaises(ValueError):self.check(sources=sources)
    def test_current(self):self.check()
    def test_baseline_bytes(self):
        with self.assertRaises(ValueError):self.check(old=self.old+b" ")
    def test_previous_target_removed(self):
        with self.assertRaises(ValueError):self.check(targets=self.targets[1:])
    def test_duplicate(self):
        with self.assertRaises(ValueError):self.check(targets=self.targets+[self.targets[0]])
    def test_independent_witness_removed(self):
        with self.assertRaises(ValueError):self.check(targets=[t for t in self.targets if t!="Mukanov.PaperSpecV25.originalNoisyTMSVWitness_checked"])
    def test_supplied_isometry(self):self.bad_spec("∃ V : FockSpace","∀ V : FockSpace")
    def test_identity_only(self):self.bad_spec("(he0 : 0<eta) (he1 : eta ≤ 1)","(he0 : 0<eta) (he1 : eta=1)")
    def test_reference_restricted(self):self.bad_spec("∀ (κ : Type)","∀ (κ : Type) [Finite κ]")
    def test_wrong_binomial_amplitude(self):self.bad_spec("*eta^a*(1-eta)^ell","*eta^(2*a)*(1-eta)^ell")
    def test_missing_input_block_hermiticity(self):self.bad_spec("(∀ i j,star (M j i)=M i j) →","True →")
    def test_missing_output_block_hermiticity(self):self.bad_spec("(∀ i j,star (Psi (M j i))=Psi (M i j))","True")
    def test_no_predual_pairing(self):self.bad_spec("fockTrace (Psi A*T.val)","fockTrace (A*T.val)")
    def test_unrelated_input(self):self.bad_spec("(sourceTMSV n hn)","unrelatedInput")
    def test_missing_actual_PT_domain(self):self.bad_spec("∃ T : FockTraceClass (ℕ × ℕ)","∃ T : FockOperator (ℕ × ℕ)")
    def test_wrong_NPT_sign(self):self.bad_spec("-(1-lam^2)*eta*lam^2*(1+eta)","(1-lam^2)*eta*lam^2*(1+eta)")
    def test_renormalized_cutoff(self):self.bad_spec("1-lam^(2*K)","1")
    def test_PT_limit_omitted(self):self.bad_spec("2*((1+lam)/(1-lam))*lam^K","2*lam^K")
    def test_mixed_output_removed(self):self.bad_spec("rho ≠ rankOne ℂ psi psi","True")
    def test_pure_output_smuggled(self):self.bad_spec("0 ≤ rho ∧ fockTrace rho=1","HasPureFockCovariance rho V ∧ 0 ≤ rho ∧ fockTrace rho=1")
    def test_reset_endpoint_omitted(self):self.bad_spec("pureLoss 0","pureLoss 1")
    def test_false_order_triangle_route(self):self.bad_source("TraceNorm.lean","exists_fock_polar_contraction","unproved_abs_order_triangle")
    def test_disconnected_norm(self):self.bad_source("TraceBanach.lean","fockTraceNorm T.val","unrelatedAssignedNorm T.val")
    def test_missing_square_root_density(self):self.bad_source("MixedCovariance.lean","CFC.sqrt rho","rho")
    def test_no_actual_reduction(self):self.bad_source("PureLossChannel.lean","partialTrace.comp (isometryPush","assumedChannel.comp (isometryPush")
    def test_accretivity_called_positivity(self):self.bad_source("PureLossDual.lean","star (M j i)=M i j","True")

if __name__=="__main__":unittest.main()

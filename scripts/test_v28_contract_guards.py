#!/usr/bin/env python3
"""Mutations of scope contracts; separate from kernel theorem verification."""
import json,unittest
from pathlib import Path
from check_v28_contracts import validate,BRIDGES,PENDING
class SourceScopeV28Guards(unittest.TestCase):
 def setUp(self):
  self.old=Path('paper/history/AXIOM_TARGETS_v27.json').read_bytes()
  self.targets=json.loads(Path('paper/AXIOM_TARGETS.json').read_text())
  self.spec=Path('Mukanov/Paper/ReviewV28Spec.lean').read_text()
  self.sources={n:(Path('Mukanov/Bosonic')/n).read_text() for n in BRIDGES}
  self.acceptance=json.loads(Path('paper/REVIEW_V28_ACCEPTANCE.json').read_text())
 def check(self):validate(self.old,self.targets,self.spec,self.sources,self.acceptance)
 def test_current(self):self.check()
 def test_old_bytes_changed(self):
  self.old+=b' '
  with self.assertRaises(ValueError):self.check()
 def test_old_target_removed(self):
  self.targets.remove(json.loads(self.old)[0])
  with self.assertRaises(ValueError):self.check()
 def test_target_duplicated(self):
  self.targets.append(self.targets[0])
  with self.assertRaises(ValueError):self.check()
 def test_more_than_one_CI(self):
  self.acceptance['maximum_new_hosted_runs_requested']=2
  with self.assertRaises(ValueError):self.check()
 def test_weak_ccr_no_unit_norm_assumption(self):
  self.spec=self.spec.replace('(∀ s,HasAnnihilationImage s psi (a s)) →','‖psi‖=1 → (∀ s,HasAnnihilationImage s psi (a s)) →',1)
  with self.assertRaises(ValueError):self.check()
 def test_loss_no_Gaussian_input_assumption(self):
  self.spec=self.spec.replace('LiteralFiniteEnergy rho.operator → HasFockCovariance rho.operator d V →','IsGaussianState rho → LiteralFiniteEnergy rho.operator → HasFockCovariance rho.operator d V →',1)
  with self.assertRaises(ValueError):self.check()
def specification_mutation(old,new):
 def test(self):
  self.assertIn(old,self.spec)
  self.spec=self.spec.replace(old,new,1)
  with self.assertRaises(ValueError):self.check()
 return test
MUTATIONS={
 'weak_norm_factor':('(‖psi‖:ℂ)^2','1'),
 'weak_creation_graph':('HasCreationImage s psi (c s)','True'),
 'canonical_imaginary_sign':('Complex.I*(omega4 i j:ℂ)/2','-Complex.I*(omega4 i j:ℂ)/2'),
 'actual_gram':('fockHSInner (centeredDensityQuadrature rho he i)','fockHSInner (unrelatedImage i)'),
 'PT_positive':('→ 0≤T →','→ True →'),
 'PT_bounded_domain':('(T : FockOperator (ℕ × ℕ))','(T : FockTraceClass (ℕ × ℕ))'),
 'PT_coefficient_order':('rho.operator (ket (b,c))','rho.operator (ket (b,e))'),
 'PT_real_covariance':('literalPTSign i*V i j*literalPTSign j','V i j'),
 'loss_zero_endpoint':('(h0 : 0≤eta)','(h0 : 0<eta)'),
 'loss_unit_endpoint':('(h1 : eta≤1)','(h1 : eta<1)'),
 'loss_actual_output':('pureLossDensity eta h0 h1 rho','rho'),
 'loss_noise':('+literalLossNoise eta',''),
 'source_actual_density':('pureLossDensity eta h0 h1 (sourceTMSV n hn)','sourceTMSV n hn'),
 'source_vacuum_noise':('eta*n+1/2','eta*(n+1/2)'),
 'general_covariance_hypothesis':('HasFockCovariance rho.operator d (tmsvOutputCovariance Phi.toOneModeGaussianData n) →','True →')}
for name,args in MUTATIONS.items():setattr(SourceScopeV28Guards,'test_spec_'+name,specification_mutation(*args))
def source_mutation(file,token):
 def test(self):
  self.assertIn(token,self.sources[file]);self.sources[file]=self.sources[file].replace(token,'BROKEN_BRIDGE')
  with self.assertRaises(ValueError):self.check()
 return test
for name,tokens in BRIDGES.items():setattr(SourceScopeV28Guards,'test_bridge_'+Path(name).stem,source_mutation(name,tokens[-1]))
def pending_mutation(key):
 def test(self):
  self.acceptance[key]=True
  with self.assertRaises(ValueError):self.check()
 return test
for key in PENDING:setattr(SourceScopeV28Guards,'test_pending_'+key,pending_mutation(key))
if __name__=='__main__':unittest.main()

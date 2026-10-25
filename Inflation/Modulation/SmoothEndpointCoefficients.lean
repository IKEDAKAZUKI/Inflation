import Inflation.Modulation.EndpointSmooth
import Inflation.Modulation.EndpointRemainders

import Inflation.Modulation.LegendreParity

/-! The C2 coefficient data used by endpoint asymptotics are instantiated
by the same analytic Legendre functions, including terminating cases. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Set Filter Topology ComplexConjugate

def analyticEndpointData (kappa M : ℝ) : EndpointSmooth where
  value z := endpointFunction kappa M z
  first z := endpointFunctionFirst kappa M z
  second z := endpointFunctionSecond kappa M z
  derivative z hz := (endpointFunction_hasDerivAt kappa M (z := (z : ℂ)) (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1];linarith [hz.2])).comp_ofReal
  derivative_first z hz := (endpointFunctionFirst_hasDerivAt kappa M (z := (z : ℂ)) (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1];linarith [hz.2])).comp_ofReal
  second_continuous := by
    intro z hz
    have hnorm : ‖(z : ℂ)/2‖<1 := norm_half_lt_one (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1];linarith [hz.2])
    have h := ((ordinaryHypergeometric_analyticOn (endpointA M) (endpointB M) (endpointC kappa)).deriv.deriv
      ((z : ℂ)/2) hnorm).continuousAt
    have hc : ContinuousAt (fun t : ℝ => (t : ℂ)/2) z := by fun_prop
    exact (h.comp (f := fun t : ℝ => (t : ℂ)/2) (x := z) hc).div_const 4 |>.continuousWithinAt

def regularEndpointPhase (kappa z : ℝ) : ℂ :=
  Complex.exp (-Complex.I*(kappa/2 : ℝ)*(Real.log (1-z/2) : ℂ))

def regularEndpointSlope (kappa z : ℝ) : ℂ := Complex.I*kappa/(2*(2-(z : ℂ)))
def regularEndpointSlopeFirst (kappa z : ℝ) : ℂ := Complex.I*kappa/(2*(2-(z : ℂ))^2)

theorem regularEndpointPhase_hasDerivAt (kappa z : ℝ) (hz : z<2) :
    HasDerivAt (regularEndpointPhase kappa)
      (regularEndpointPhase kappa z*regularEndpointSlope kappa z) z := by
  have hp : 0<1-z/2 := by linarith
  have h := (((((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).div_const 2)).log hp.ne').ofReal_comp).const_mul (-Complex.I*(kappa/2 : ℝ))).cexp
  convert! h using 1
  dsimp [regularEndpointPhase,regularEndpointSlope]
  push_cast
  have h2 : 2-(z : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hz).ne'
  field_simp [Complex.ofReal_ne_zero.mpr hp.ne',h2]
  ; ring

theorem regularEndpointSlope_hasDerivAt (kappa z : ℝ) (hz : z<2) :
    HasDerivAt (regularEndpointSlope kappa) (regularEndpointSlopeFirst kappa z) z := by
  have hc := (hasDerivAt_id z).ofReal_comp
  have hden := ((hasDerivAt_const z (2 : ℂ)).sub hc).const_mul 2
  have hne : 2*(2-(z : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast (sub_pos.mpr hz).ne')
  have h := (hasDerivAt_const z (Complex.I*kappa)).div hden hne
  convert! h using 1
  dsimp [regularEndpointSlopeFirst]
  simp only [zero_mul,zero_sub]
  field_simp [show 2-(z : ℂ) ≠ 0 by exact_mod_cast (sub_pos.mpr hz).ne']


def regularPhaseData (kappa : ℝ) : EndpointSmooth where
  value z := regularEndpointPhase kappa z
  first z := regularEndpointPhase kappa z*regularEndpointSlope kappa z
  second z := regularEndpointPhase kappa z*((regularEndpointSlope kappa z)^2+regularEndpointSlopeFirst kappa z)
  derivative z hz := regularEndpointPhase_hasDerivAt kappa z (by linarith [hz.2])
  derivative_first z hz := by
    have h := (regularEndpointPhase_hasDerivAt kappa z (by linarith [hz.2])).mul
      (regularEndpointSlope_hasDerivAt kappa z (by linarith [hz.2]))
    convert! h using 1
    ring
  second_continuous := by
    intro z hz
    have hne : 2-(z : ℂ) ≠ 0 := by exact_mod_cast (show (2 : ℝ)-z ≠ 0 by linarith [hz.2])
    have h0 := (regularEndpointPhase_hasDerivAt kappa z (by linarith [hz.2])).continuousAt
    have h1 := (regularEndpointSlope_hasDerivAt kappa z (by linarith [hz.2])).continuousAt
    have h2 : ContinuousAt (regularEndpointSlopeFirst kappa) z := by
      unfold regularEndpointSlopeFirst
      exact continuousAt_const.div (continuousAt_const.mul
        ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hne))
    exact (h0.mul ((h1.pow 2).add h2)).continuousWithinAt

def regularEndpointData (kappa M : ℝ) : EndpointSmooth :=
  (regularPhaseData kappa).mul (analyticEndpointData kappa M)

@[simp] theorem regularEndpointData_zero (kappa M : ℝ) : (regularEndpointData kappa M).value 0=1 := by
  simp [regularEndpointData,EndpointSmooth.mul,regularPhaseData,analyticEndpointData,regularEndpointPhase]

theorem endpoint_phase_split (kappa z : ℝ) :
    endpointPhase kappa z=imaginaryPower (kappa/2) z*regularEndpointPhase kappa z := by
  unfold endpointPhase imaginaryPower regularEndpointPhase endpointLogPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem actual_endpoint_decomposition (kappa M z : ℝ) :
    endpointMode kappa M z=imaginaryPower (kappa/2) z*(regularEndpointData kappa M).value z := by
  rw [endpointMode,endpoint_phase_split]
  simp only [regularEndpointData,EndpointSmooth.mul,regularPhaseData,analyticEndpointData,mul_assoc]

def weightedEndpointData (r M : ℝ) (p : EndpointSmooth) : EndpointSmooth :=
  (p.mul (regularEndpointData r M)).scale (legendreEndpointCoefficient r M)

def oppositeWeightedEndpointData (r M : ℝ) (p : EndpointSmooth) : EndpointSmooth :=
  (p.mul (regularEndpointData (-r) M)).scale (conj (legendreEndpointCoefficient r M))

@[simp] theorem weightedEndpointData_zero (r M : ℝ) (p : EndpointSmooth) :
    (weightedEndpointData r M p).value 0=legendreEndpointCoefficient r M*p.value 0 := by
  simp [weightedEndpointData,EndpointSmooth.mul,EndpointSmooth.scale]

@[simp] theorem oppositeWeightedEndpointData_zero (r M : ℝ) (p : EndpointSmooth) :
    (oppositeWeightedEndpointData r M p).value 0=conj (legendreEndpointCoefficient r M)*p.value 0 := by
  simp [oppositeWeightedEndpointData,EndpointSmooth.mul,EndpointSmooth.scale]

end Inflation.Modulation

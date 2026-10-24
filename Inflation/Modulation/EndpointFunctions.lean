import Inflation.Modulation.HypergeometricEquation
import Inflation.Modulation.EndpointCoefficients

/-! Convergent endpoint series on |z|<2. The value and derivative functions
belong to the same analytic hypergeometric sum. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Set ComplexConjugate
open scoped ENNReal NNReal

lemma enorm_lt_one_of_norm_lt_one {z : ℂ} (hz : ‖z‖<1) : ‖z‖ₑ<1 := by
  exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hz)

lemma norm_half_lt_one {z : ℂ} (hz : ‖z‖<2) : ‖z/(2:ℂ)‖<1 := by
  rw [norm_div]
  norm_num
  linarith

theorem ordinaryHypergeometric_analyticOn (a b c : ℂ) :
    AnalyticOnNhd ℂ (ordinaryHypergeometric a b c : ℂ → ℂ) {z | ‖z‖<1} := by
  intro z hz
  exact (ordinaryHypergeometric_hasSeries a b c).analyticAt_of_mem
    (by simpa using enorm_lt_one_of_norm_lt_one hz)

def endpointFunction (kappa M : ℝ) (z : ℂ) : ℂ :=
  ordinaryHypergeometric (endpointA M) (endpointB M) (endpointC kappa) (z/2)

def endpointFunctionFirst (kappa M : ℝ) (z : ℂ) : ℂ :=
  deriv (ordinaryHypergeometric (endpointA M) (endpointB M) (endpointC kappa) : ℂ → ℂ) (z/2)/2

def endpointFunctionSecond (kappa M : ℝ) (z : ℂ) : ℂ :=
  deriv (deriv (ordinaryHypergeometric (endpointA M) (endpointB M) (endpointC kappa) : ℂ → ℂ)) (z/2)/4

@[simp] theorem endpointFunction_zero (kappa M : ℝ) : endpointFunction kappa M 0=1 := by
  simp [endpointFunction]

theorem endpointFunction_analyticAt (kappa M : ℝ) {z : ℂ} (hz : ‖z‖<2) :
    AnalyticAt ℂ (endpointFunction kappa M) z := by
  have hg : AnalyticAt ℂ (ordinaryHypergeometric (endpointA M) (endpointB M) (endpointC kappa) : ℂ → ℂ) (z/2) :=
    (ordinaryHypergeometric_analyticOn _ _ _) _ (norm_half_lt_one hz)
  have hd : AnalyticAt ℂ (fun t : ℂ => t/2) z := analyticAt_id.div_const
  exact hg.comp (f := fun t : ℂ => t/2) (x := z) hd

theorem endpointFunction_hasDerivAt (kappa M : ℝ) {z : ℂ} (hz : ‖z‖<2) :
    HasDerivAt (endpointFunction kappa M) (endpointFunctionFirst kappa M z) z := by
  have hg := ((ordinaryHypergeometric_analyticOn (endpointA M) (endpointB M) (endpointC kappa))
    (z/2) (norm_half_lt_one hz)).differentiableAt.hasDerivAt
  convert! hg.comp z ((hasDerivAt_id z).div_const (2:ℂ)) using 1 <;>
    simp only [endpointFunction,endpointFunctionFirst,Function.comp_def,one_div,mul_inv_rev,div_eq_mul_inv,one_mul]

theorem endpointFunctionFirst_hasDerivAt (kappa M : ℝ) {z : ℂ} (hz : ‖z‖<2) :
    HasDerivAt (endpointFunctionFirst kappa M) (endpointFunctionSecond kappa M z) z := by
  have hg := ((ordinaryHypergeometric_analyticOn (endpointA M) (endpointB M) (endpointC kappa)).deriv
    (z/2) (norm_half_lt_one hz)).differentiableAt.hasDerivAt
  convert! ((hg.comp z ((hasDerivAt_id z).div_const (2:ℂ))).div_const (2:ℂ)) using 1
  unfold endpointFunctionSecond
  ring

/-- The actual normalized analytic endpoint sum satisfies the conjugated equation. -/
theorem endpointFunction_equation (kappa M : ℝ) {z : ℂ} (hz : ‖z‖<2) :
    z*(2-z)*endpointFunctionSecond kappa M z+
      2*(1+Complex.I*kappa-z)*endpointFunctionFirst kappa M z+
      (2-(M:ℂ))*endpointFunction kappa M z=0 := by
  have h := ordinaryHypergeometric_equation (endpointA M) (endpointB M) (endpointC kappa)
    (endpointC_avoids_poles kappa) (norm_half_lt_one hz)
  obtain ⟨hs,hp⟩ := endpoint_parameters M
  dsimp only at h
  rw [hs,hp] at h
  dsimp [endpointFunction,endpointFunctionFirst,endpointFunctionSecond,endpointC] at *
  linear_combination h

/-- Exact convergent series with the explicit endpoint recurrence. -/
theorem endpointFunction_hasSum (kappa M : ℝ) {z : ℂ} (hz : ‖z‖<2) :
    HasSum (fun n => endpointCoefficient kappa M n*z^n) (endpointFunction kappa M z) := by
  have h := scalarSeries_hasSum (ordinaryHypergeometric_hasSeries
    (endpointA M) (endpointB M) (endpointC kappa))
    (enorm_lt_one_of_norm_lt_one (norm_half_lt_one hz))
  apply h.congr_fun
  intro n
  simp only [ordinaryHypergeometricSeries,FormalMultilinearSeries.coeff_ofScalars,
    endpoint_coefficients_hypergeometric,div_pow]
  ring

end Inflation.Modulation

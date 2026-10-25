import Inflation.Modulation.ScalarSeries

/-! Explicit nonresonant endpoint coefficients for the associated Legendre equation.
Their definition includes terminating numerator sequences. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open ComplexConjugate Filter Topology

/-- The sign of the endpoint is encoded by kappa = r or kappa = -r. -/
def endpointCoefficient (kappa M : ℝ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (((n : ℂ)*(n+1)+(M : ℂ)-2)/
      (2*(n+1)*(n+1+Complex.I*kappa)))*endpointCoefficient kappa M n

@[simp] theorem endpointCoefficient_zero (kappa M : ℝ) :
    endpointCoefficient kappa M 0=1 := rfl

theorem endpoint_denominator_ne_zero (kappa : ℝ) (n : ℕ) :
    2*(n+1 : ℂ)*(n+1+Complex.I*kappa) ≠ 0 := by
  have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hlast : (n+1 : ℂ)+Complex.I*kappa ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    have hn0 : 0≤(n : ℝ) := Nat.cast_nonneg n
    linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) hn) hlast

theorem endpoint_coefficient_recursion (kappa M : ℝ) (n : ℕ) :
    (2*(n+1 : ℂ)*(n+1+Complex.I*kappa))*endpointCoefficient kappa M (n+1)=
      ((n : ℂ)*(n+1)+(M : ℂ)-2)*endpointCoefficient kappa M n := by
  rw [endpointCoefficient]
  calc
    _ = (((n : ℂ)*(n+1)+(M : ℂ)-2)/(2*(n+1)*(n+1+Complex.I*kappa))*
        (2*(n+1)*(n+1+Complex.I*kappa)))*endpointCoefficient kappa M n := by ring
    _ = _ := by rw [div_mul_cancel₀ _ (endpoint_denominator_ne_zero kappa n)]

/-- Reality of the equation gives the conjugate endpoint branch coefficientwise. -/
theorem endpoint_coefficient_conjugate (kappa M : ℝ) (n : ℕ) :
    endpointCoefficient (-kappa) M n=conj (endpointCoefficient kappa M n) := by
  induction n with
  | zero => simp [endpointCoefficient]
  | succ n hn =>
    simp only [endpointCoefficient,hn,map_mul,map_div₀,map_add,map_sub,map_natCast,
      map_ofNat,map_one,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
    congr 2 ; ring

/-- The recurrence specifies every coefficient uniquely from the endpoint value. -/
theorem endpoint_coefficients_unique (kappa M : ℝ) (c : ℕ → ℂ) (hc : c 0=1)
    (hrec : ∀ n : ℕ,(2*(n+1 : ℂ)*(n+1+Complex.I*kappa))*c (n+1)=
      ((n : ℂ)*(n+1)+(M : ℂ)-2)*c n) : c=endpointCoefficient kappa M := by
  funext n
  induction n with
  | zero => simpa only [endpointCoefficient] using hc
  | succ n hn =>
    apply mul_left_cancel₀ (endpoint_denominator_ne_zero kappa n)
    rw [hrec,hn,endpoint_coefficient_recursion]

def endpointA (M : ℝ) : ℂ := 1/2+Complex.sqrt (9/4-(M : ℂ))
def endpointB (M : ℝ) : ℂ := 1/2-Complex.sqrt (9/4-(M : ℂ))
def endpointC (kappa : ℝ) : ℂ := 1+Complex.I*kappa

theorem endpoint_parameters (M : ℝ) :
    endpointA M+endpointB M=1 ∧ endpointA M*endpointB M=(M : ℂ)-2 := by
  have hs : (Complex.sqrt (9/4-(M : ℂ)))^2=9/4-(M : ℂ) := by
    simpa only [Complex.sqrt,Nat.cast_ofNat] using Complex.cpow_nat_inv_pow (9/4-(M : ℂ)) (n := 2) (by decide)
  constructor
  · unfold endpointA endpointB; ring
  · unfold endpointA endpointB
    linear_combination -hs

theorem endpointC_avoids_poles (kappa : ℝ) (n : ℕ) : endpointC kappa ≠ -(n : ℂ) := by
  intro h
  have he := congrArg Complex.re h
  simp [endpointC] at he
  have hn0 : 0≤(n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Identification with a convergent ordinary hypergeometric series. -/
theorem endpoint_coefficients_hypergeometric (kappa M : ℝ) (n : ℕ) :
    endpointCoefficient kappa M n=
      ordinaryHypergeometricCoefficient (endpointA M) (endpointB M) (endpointC kappa) n/(2 : ℂ)^n := by
  let c := fun n => ordinaryHypergeometricCoefficient (endpointA M) (endpointB M) (endpointC kappa) n/(2 : ℂ)^n
  have h0 : c 0=1 := by simp [c,ordinaryHypergeometricCoefficient]
  have hr (n : ℕ) : (2*(n+1 : ℂ)*(n+1+Complex.I*kappa))*c (n+1)=
      ((n : ℂ)*(n+1)+(M : ℂ)-2)*c n := by
    have hrec := ordinaryHypergeometric_coefficient_recurrence
      (endpointA M) (endpointB M) (endpointC kappa) (endpointC_avoids_poles kappa) n
    obtain ⟨hab,hm⟩ := endpoint_parameters M
    have hp : ((n : ℂ)+endpointA M)*(n+endpointB M)=(n : ℂ)*(n+1)+(M : ℂ)-2 := by
      linear_combination (n : ℂ)*hab+hm
    rw [hp] at hrec
    dsimp [c,endpointC]
    rw [pow_succ]
    have htwo : (2 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    dsimp [endpointC] at hrec
    linear_combination hrec
  exact (congrFun (endpoint_coefficients_unique kappa M c h0 hr) n).symm

end Inflation.Modulation

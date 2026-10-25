import Inflation.Modulation.RowInvariant
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Appendix E20-E24. Exact algebra of the manuscript's actual Gamma-valued
connection coefficients. Their identification with the endpoint expansion is
an independent analytic obligation, recorded in the full theorem specification. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features ComplexConjugate

def sech (x : ℝ) : ℝ := 1/Real.cosh x

def connectionMinus (c : ℂ) (r : ℝ) : ℂ :=
  -(c*Complex.Gamma (1+Complex.I*(r/2 : ℝ)))/(r : ℂ)*(Real.exp (Real.pi*r/4) : ℂ)

def connectionPlus (c : ℂ) (r : ℝ) : ℂ :=
  (conj c*Complex.Gamma (1-Complex.I*(r/2 : ℝ)))/(r : ℂ)*(Real.exp (-Real.pi*r/4) : ℂ)

theorem gamma_pair_conjugate (r : ℝ) :
    Complex.Gamma (1-Complex.I*(r/2 : ℝ))=conj (Complex.Gamma (1+Complex.I*(r/2 : ℝ))) := by
  rw [← Complex.Gamma_conj]
  congr 1
  simp only [map_add,map_one,map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem gamma_pair_nonzero (r : ℝ) :
    Complex.Gamma (1+Complex.I*(r/2 : ℝ)) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  norm_num

def connectionCommonNorm (c : ℂ) (r : ℝ) : ℝ :=
  ‖c‖*‖Complex.Gamma (1+Complex.I*(r/2 : ℝ))‖/|r|

theorem connection_common_pos (c : ℂ) (r : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    0<connectionCommonNorm c r :=
  div_pos (mul_pos (norm_pos_iff.mpr hc) (norm_pos_iff.mpr (gamma_pair_nonzero r)))
    (abs_pos.mpr hr)

theorem connection_norms (c : ℂ) (r : ℝ) :
    ‖connectionMinus c r‖=connectionCommonNorm c r*Real.exp (Real.pi*r/4) ∧
    ‖connectionPlus c r‖=connectionCommonNorm c r*Real.exp (-Real.pi*r/4) := by
  unfold connectionMinus connectionPlus connectionCommonNorm
  rw [gamma_pair_conjugate]
  simp only [norm_mul,norm_div,norm_neg,Complex.norm_conj,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  trivial

/-- E21 for both signs of the real nonzero coupling. -/
theorem connection_ratio (c : ℂ) (r : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    ‖connectionMinus c r‖/‖connectionPlus c r‖=Real.exp (Real.pi*r/2) := by
  obtain ⟨hm,hp⟩ := connection_norms c r
  rw [hm,hp,mul_div_mul_left _ _ (connection_common_pos c r hc hr).ne',← Real.exp_sub]
  congr 1
  ring

theorem connection_coefficients_nonzero (c : ℂ) (r : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    connectionMinus c r ≠ 0 ∧ connectionPlus c r ≠ 0 := by
  obtain ⟨hm,hp⟩ := connection_norms c r
  constructor
  · apply norm_pos_iff.mp
    rw [hm]
    exact mul_pos (connection_common_pos c r hc hr) (Real.exp_pos _)
  · apply norm_pos_iff.mp
    rw [hp]
    exact mul_pos (connection_common_pos c r hc hr) (Real.exp_pos _)

/-- The normalized coefficient expression is sech, with its exact sign symmetry. -/
theorem exponential_ratio_sech (x : ℝ) :
    2*Real.exp x/(1+Real.exp (2*x))=sech |x| := by
  rw [sech,Real.cosh_abs,Real.cosh_eq,Real.exp_neg]
  rw [show 2*x=x+x by ring,Real.exp_add]
  field_simp
  ring

theorem coefficient_interference_sech (P Q r : ℝ) (hP : 0<P)
    (hQ : Q/P=Real.exp (Real.pi*r/2)) :
    2*P*Q/(P^2+Q^2)=sech (Real.pi*|r|/2) := by
  have he : Q=P*Real.exp (Real.pi*r/2) := by
    have h := (div_eq_iff hP.ne').mp hQ
    linarith
  rw [he]
  have hExp := exponential_ratio_sech (Real.pi*r/2)
  rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0 : ℝ)<2)] at hExp
  have hexp : Real.exp (2*(Real.pi*r/2))=Real.exp (Real.pi*r/2)^2 := by
    rw [two_mul,Real.exp_add,pow_two]
  rw [hexp] at hExp
  calc
    _ = 2*Real.exp (Real.pi*r/2)/(1+Real.exp (Real.pi*r/2)^2) := by
      field_simp [hP.ne']
    _ = _ := by simpa only [pow_two] using hExp

/-- All endpoint-coefficient and normalization magnitudes cancel in E24. -/
theorem connection_mass_factor_cancels (c : ℂ) (r : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    2*‖connectionPlus c r‖*‖connectionMinus c r‖/
      (‖connectionPlus c r‖^2+‖connectionMinus c r‖^2)=sech (Real.pi*|r|/2) :=
  coefficient_interference_sech _ _ r
    (norm_pos_iff.mpr (connection_coefficients_nonzero c r hc hr).2)
    (connection_ratio c r hc hr)

end Inflation.Modulation

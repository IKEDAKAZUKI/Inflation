import Inflation.Modulation.AdjointReduction

/-! Algebraic steps in the Legendre/Fourier construction, E7-E11 and E18.
Endpoint solution existence and the Fourier remainder estimates are tracked
separately from these exact differential-operator computations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation

/-- The associated Legendre order is i r, giving the source's positive r² term. -/
theorem legendre_order_term (r xi : ℝ) :
    -((Complex.I*(r : ℂ))^2)/(1-(xi : ℂ)^2)=(r : ℂ)^2/(1-(xi : ℂ)^2) := by
  rw [mul_pow,Complex.I_sq]
  ring

/-- Leading endpoint polynomial after multiplication by (1-xi²). -/
theorem endpoint_indicial_polynomial (alpha : ℂ) (r : ℝ) :
    4*alpha*(alpha-1)+4*alpha+(r : ℂ)^2=4*alpha^2+(r : ℂ)^2 := by ring

theorem endpoint_indices (r : ℝ) :
    4*(Complex.I*(r : ℂ)/2)^2+(r : ℂ)^2=0 ∧
    4*(-Complex.I*(r : ℂ)/2)^2+(r : ℂ)^2=0 := by
  constructor <;> simp [div_pow,mul_pow,Complex.I_sq] <;> ring

/-- The two Frobenius indices differ by i r and are nonresonant for real r≠0. -/
theorem endpoint_indices_nonresonant (r : ℝ) (hr : r ≠ 0) (n : ℤ) :
    Complex.I*(r : ℂ)/2-(-Complex.I*(r : ℂ)/2) ≠ (n : ℂ) := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  exact hr (by linarith)

/-- The formal integration-by-parts coefficient multiplying exp(i x xi).
Its boundary justification is supplied by the endpoint estimates in E8. -/
def legendreFourierKernel (r m x xi : ℝ) : ℂ :=
  let A : ℂ := 1-(xi : ℂ)^2
  let A1 : ℂ := -2*xi
  A1^2-2*A+3*Complex.I*x*A*A1-(x : ℂ)^2*A^2+
    (2-(physicalMassSq r m : ℝ))*A+(r : ℂ)^2

theorem fourier_kernel_polynomial (r m x xi : ℝ) :
    legendreFourierKernel r m x xi=
      -(x : ℂ)^2*(xi : ℂ)^4+6*Complex.I*x*(xi : ℂ)^3+
      ((physicalMassSq r m : ℝ)+2*(x : ℂ)^2+4)*(xi : ℂ)^2-
      6*Complex.I*x*xi-(m : ℂ)^2-(x : ℂ)^2 := by
  simp only [legendreFourierKernel,physicalMassSq,Complex.ofReal_add,Complex.ofReal_pow]
  ring

/-- Fourier differentiation sends xi^k to i^(-k) times the kth derivative,
producing the negative of the exact source fourth-order operator. -/
theorem fourier_moment_polynomial (r m x : ℝ) (B B1 B2 B3 B4 : ℂ) :
    -(x : ℂ)^2*B4+6*Complex.I*x*(Complex.I*B3)+
      ((physicalMassSq r m : ℝ)+2*(x : ℂ)^2+4)*(-B2)-
      6*Complex.I*x*(-Complex.I*B1)-((m : ℂ)^2+(x : ℂ)^2)*B=
    -((x : ℂ)^2*B4+6*x*B3+(2*(x : ℂ)^2+(physicalMassSq r m : ℝ)+4)*B2+
      6*x*B1+((x : ℂ)^2+(m : ℂ)^2)*B) := by
  ring_nf
  simp [Complex.I_sq]
  ring

/-- E18 after inserting the two explicitly differentiated oscillatory powers.
The three arguments are their actual value and first two derivative values. -/
theorem phase_operator_jet (x : ℝ) (q f : ℂ) (M : ℝ) (hx : x ≠ 0) :
    (x : ℂ)^2*(f*((Complex.I+q/x)^2-q/(x : ℂ)^2))+
      2*x*(f*(Complex.I+q/x))+((x : ℂ)^2+M-2)*f=
    f*(2*Complex.I*(q+1)*x+q*(q+1)+M-2) := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hxc] ; ring_nf ; simp [Complex.I_sq]

end Inflation.Modulation

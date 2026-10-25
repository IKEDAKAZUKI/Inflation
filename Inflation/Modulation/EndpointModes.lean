import Inflation.Modulation.EndpointFunctions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Actual endpoint solutions of the source Legendre equation on 0<z<2.
The oscillatory factors have unit modulus on this open real interval. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Set Filter Topology ComplexConjugate

def endpointG (z : ℝ) : ℝ := z*(2-z)
def endpointLogPhase (z : ℝ) : ℝ := Real.log z-Real.log (1-z/2)
def endpointPhase (kappa z : ℝ) : ℂ :=
  Complex.exp (Complex.I*(kappa/2 : ℝ)*(endpointLogPhase z : ℂ))
def endpointLogDerivative (kappa z : ℝ) : ℂ := Complex.I*kappa/(endpointG z : ℂ)
def endpointMode (kappa M z : ℝ) : ℂ :=
  endpointPhase kappa z*endpointFunction kappa M (z : ℂ)
def endpointModeFirst (kappa M z : ℝ) : ℂ :=
  endpointPhase kappa z*(endpointFunctionFirst kappa M (z : ℂ)+
    endpointLogDerivative kappa z*endpointFunction kappa M (z : ℂ))
def endpointModeSecond (kappa M z : ℝ) : ℂ :=
  endpointPhase kappa z*(endpointFunctionSecond kappa M (z : ℂ)+
    2*endpointLogDerivative kappa z*endpointFunctionFirst kappa M (z : ℂ)+
    ((endpointLogDerivative kappa z)^2-Complex.I*kappa*(2-2*z)/(endpointG z : ℂ)^2)*
      endpointFunction kappa M (z : ℂ))

theorem endpointG_pos {z : ℝ} (hz : z ∈ Ioo 0 2) : 0<endpointG z :=
  mul_pos hz.1 (sub_pos.mpr hz.2)

theorem endpointLogPhase_hasDerivAt {z : ℝ} (hz : z ∈ Ioo 0 2) :
    HasDerivAt endpointLogPhase (2/endpointG z) z := by
  have ht : 1-z/2 ≠ 0 := ne_of_gt (by linarith [hz.2] : 0<1-z/2)
  have h := (Real.hasDerivAt_log hz.1.ne').sub
    (((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).div_const 2)).log ht)
  convert! h using 1
  dsimp [endpointG]
  field_simp [hz.1.ne',ht,(sub_pos.mpr hz.2).ne']
  ring

theorem endpointPhase_hasDerivAt (kappa : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 2) :
    HasDerivAt (endpointPhase kappa)
      (endpointLogDerivative kappa z*endpointPhase kappa z) z := by
  have h := (((endpointLogPhase_hasDerivAt hz).ofReal_comp).const_mul
    (Complex.I*(kappa/2 : ℝ))).cexp
  convert! h using 1
  dsimp [endpointLogDerivative,endpointPhase]
  push_cast
  ring

theorem endpointLogDerivative_hasDerivAt (kappa : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 2) :
    HasDerivAt (endpointLogDerivative kappa)
      (-Complex.I*kappa*(2-2*z)/(endpointG z : ℂ)^2) z := by
  have hg : HasDerivAt endpointG (2-2*z) z := by
    convert! (hasDerivAt_id z).mul ((hasDerivAt_const z (2 : ℝ)).sub (hasDerivAt_id z)) using 1 ;
      dsimp [endpointG] ; ring
  have h := (hasDerivAt_const z (Complex.I*(kappa : ℂ))).div hg.ofReal_comp
    (Complex.ofReal_ne_zero.mpr (endpointG_pos hz).ne')
  convert! h using 1 ; simp only [zero_mul,zero_sub,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

@[simp] theorem endpointPhase_norm (kappa z : ℝ) : ‖endpointPhase kappa z‖=1 := by
  rw [endpointPhase,Complex.norm_exp]
  simp

@[simp] theorem endpointPhase_mul_opposite (kappa z : ℝ) :
    endpointPhase kappa z*endpointPhase (-kappa) z=1 := by
  unfold endpointPhase
  rw [← Complex.exp_add]
  have he : Complex.I*(kappa/2 : ℝ)*(endpointLogPhase z : ℂ)+
      Complex.I*(-kappa/2 : ℝ)*(endpointLogPhase z : ℂ)=0 := by push_cast; ring
  rw [he,Complex.exp_zero]

theorem endpointPhase_conjugate (kappa z : ℝ) :
    endpointPhase (-kappa) z=conj (endpointPhase kappa z) := by
  unfold endpointPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,map_div₀,map_ofNat,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_ofNat]
  ring

theorem endpointMode_hasDerivAt (kappa M : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 2) :
    HasDerivAt (endpointMode kappa M) (endpointModeFirst kappa M z) z := by
  have hnorm : ‖(z : ℂ)‖<2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz.1] using hz.2
  have hF := (endpointFunction_hasDerivAt kappa M hnorm).comp_ofReal
  convert! (endpointPhase_hasDerivAt kappa hz).mul hF using 1
  dsimp [endpointModeFirst]
  ring

theorem endpointModeFirst_hasDerivAt (kappa M : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 2) :
    HasDerivAt (endpointModeFirst kappa M) (endpointModeSecond kappa M z) z := by
  have hnorm : ‖(z : ℂ)‖<2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz.1] using hz.2
  have hF := (endpointFunction_hasDerivAt kappa M hnorm).comp_ofReal
  have hF1 := (endpointFunctionFirst_hasDerivAt kappa M hnorm).comp_ofReal
  have h := (endpointPhase_hasDerivAt kappa hz).mul
    (hF1.add ((endpointLogDerivative_hasDerivAt kappa hz).mul hF))
  convert! h using 1
  dsimp [endpointModeSecond]
  ring

/-- A genuine solution of the associated Legendre equation in z=1-xi. -/
theorem endpointMode_equation (kappa M : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 2) :
    (endpointG z : ℂ)*endpointModeSecond kappa M z+(2-2*z)*endpointModeFirst kappa M z+
      (2-(M : ℂ)+(kappa : ℂ)^2/(endpointG z : ℂ))*endpointMode kappa M z=0 := by
  have hnorm : ‖(z : ℂ)‖<2 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz.1] using hz.2
  have h := endpointFunction_equation kappa M hnorm
  have hg : (endpointG z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (endpointG_pos hz).ne'
  have he : (endpointG z : ℂ)*endpointModeSecond kappa M z+(2-2*z)*endpointModeFirst kappa M z+
      (2-(M : ℂ)+(kappa : ℂ)^2/(endpointG z : ℂ))*endpointMode kappa M z=
      endpointPhase kappa z*((z : ℂ)*(2-z)*endpointFunctionSecond kappa M z+
        2*(1+Complex.I*kappa-z)*endpointFunctionFirst kappa M z+
        (2-(M : ℂ))*endpointFunction kappa M z) := by
    dsimp [endpointMode,endpointModeFirst,endpointModeSecond,endpointLogDerivative]
    field_simp [hg]
    dsimp [endpointG]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [he,h,mul_zero]

end Inflation.Modulation

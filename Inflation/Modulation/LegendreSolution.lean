import Inflation.Modulation.WeightedWronskian

/-! The real odd normalized Legendre solution constructed from its convergent
endpoint basis. Both signs of the nonzero real frequency are retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Set Filter Topology ComplexConjugate

def legendreA (x : ℝ) : ℂ := 1-(x:ℂ)^2
def legendreB (x : ℝ) : ℂ := -2*x
def legendreC (r M x : ℝ) : ℂ := 2-(M:ℂ)+(r:ℂ)^2/legendreA x

def endpointLegendreCurve (r M : ℝ) : SecondOrderCurve where
  value x := endpointMode r M (1-x)
  first x := -endpointModeFirst r M (1-x)
  second x := endpointModeSecond r M (1-x)

theorem legendreA_hasDerivAt (x : ℝ) : HasDerivAt legendreA (legendreB x) x := by
  have hc := (hasDerivAt_id x).ofReal_comp
  convert! (hasDerivAt_const x (1:ℂ)).sub (hc.pow 2) using 1 <;>
    dsimp [legendreA,legendreB] <;> ring

theorem endpointLegendreCurve_solves (r M : ℝ) :
    (endpointLegendreCurve r M).Solves legendreA legendreB (legendreC r M) (Ioo (-1) 1) := by
  intro x hx
  have hz : 1-x ∈ Ioo (0:ℝ) 2 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hc : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
    simpa only [Pi.sub_apply,id_eq,zero_sub] using! (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  have h0 := (endpointMode_hasDerivAt r M hz).scomp x hc
  have h1 := ((endpointModeFirst_hasDerivAt r M hz).scomp x hc).neg
  refine ⟨?_,?_,?_⟩
  · simpa only [endpointLegendreCurve,Function.comp_def,neg_smul,one_smul,mul_neg_one] using! h0
  · simpa only [endpointLegendreCurve,Function.comp_def,neg_smul,one_smul,mul_neg_one,neg_neg] using! h1
  · have h := endpointMode_equation r M hz
    have he : endpointG (1-x)=1-x^2 := by unfold endpointG;ring
    rw [he] at h
    dsimp [endpointLegendreCurve,legendreA,legendreB,legendreC]
    push_cast at h
    linear_combination h

theorem oppositeLegendreCurve_solves (r M : ℝ) :
    (endpointLegendreCurve (-r) M).Solves legendreA legendreB (legendreC r M) (Ioo (-1) 1) := by
  have h := endpointLegendreCurve_solves (-r) M
  simpa only [SecondOrderCurve.Solves,legendreC,Complex.ofReal_neg,neg_sq] using h

theorem legendre_basis_wronskian (r M x : ℝ) (hx : x ∈ Ioo (-1) 1) :
    weightedWronskian legendreA (endpointLegendreCurve r M) (endpointLegendreCurve (-r) M) x=
      2*Complex.I*r := by
  have hz : 1-x ∈ Ioo (0:ℝ) 2 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have h := endpointWronskian_exact r M hz
  have he : endpointG (1-x)=1-x^2 := by unfold endpointG;ring
  dsimp [endpointWronskian] at h
  rw [he] at h
  dsimp [weightedWronskian,endpointLegendreCurve,legendreA]
  push_cast at h
  linear_combination -h

def legendreEndpointCoefficient (r M : ℝ) : ℂ :=
  -endpointMode (-r) M 1/(2*Complex.I*r)

def normalizedLegendreCurve (r M : ℝ) : SecondOrderCurve :=
  ((endpointLegendreCurve r M).scale (legendreEndpointCoefficient r M)).add
    ((endpointLegendreCurve (-r) M).scale (conj (legendreEndpointCoefficient r M)))

def realOddLegendre (r M x : ℝ) : ℝ := ((normalizedLegendreCurve r M).value x).re

theorem legendreEndpointCoefficient_conjugate (r M : ℝ) :
    conj (legendreEndpointCoefficient r M)=endpointMode r M 1/(2*Complex.I*r) := by
  unfold legendreEndpointCoefficient
  rw [endpointMode_conjugate r M (z := 1) (by norm_num)]
  simp only [map_div₀,map_neg,map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring

theorem normalizedLegendreCurve_solves (r M : ℝ) :
    (normalizedLegendreCurve r M).Solves legendreA legendreB (legendreC r M) (Ioo (-1) 1) :=
  SecondOrderCurve.solves_add
    (SecondOrderCurve.solves_scale (endpointLegendreCurve_solves r M) _)
    (SecondOrderCurve.solves_scale (oppositeLegendreCurve_solves r M) _)

@[simp] theorem normalizedLegendreCurve_value_zero (r M : ℝ) :
    (normalizedLegendreCurve r M).value 0=0 := by
  dsimp [normalizedLegendreCurve,SecondOrderCurve.add,SecondOrderCurve.scale,endpointLegendreCurve]
  rw [legendreEndpointCoefficient_conjugate]
  simp only [sub_zero,legendreEndpointCoefficient]
  ring

theorem normalizedLegendreCurve_first_zero (r M : ℝ) (hr : r ≠ 0) :
    (normalizedLegendreCurve r M).first 0=1 := by
  have hD : (2*Complex.I*r:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hr)
  have hW := legendre_basis_wronskian r M 0 (by norm_num)
  dsimp [weightedWronskian,endpointLegendreCurve,legendreA] at hW
  norm_num at hW
  dsimp [normalizedLegendreCurve,SecondOrderCurve.add,SecondOrderCurve.scale,endpointLegendreCurve]
  rw [legendreEndpointCoefficient_conjugate]
  simp only [sub_zero,legendreEndpointCoefficient]
  have he : -endpointMode (-r) M 1/(2*Complex.I*r)*(-endpointModeFirst r M 1)+
      (endpointMode r M 1/(2*Complex.I*r))*(-endpointModeFirst (-r) M 1)=
      (-(endpointMode r M 1*endpointModeFirst (-r) M 1)+endpointModeFirst r M 1*endpointMode (-r) M 1)/(2*Complex.I*r) := by ring
  rw [he,hW,div_self hD]

theorem legendreEndpointCoefficient_ne_zero (r M : ℝ) (hr : r ≠ 0) :
    legendreEndpointCoefficient r M ≠ 0 := by
  have hD : (2*Complex.I*r:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hr)
  intro hc
  have hm : endpointMode (-r) M 1=0 := by
    have hd := (div_eq_zero_iff.mp hc)
    exact neg_eq_zero.mp (hd.resolve_right hD)
  have hp : endpointMode r M 1=0 := by
    rw [endpointMode_conjugate r M (z := 1) (by norm_num)] at hm
    have he := congrArg conj hm
    simpa only [starRingEnd_self_apply,map_zero] using he
  have h := endpointWronskian_exact r M (z := 1) (by norm_num)
  simp only [endpointWronskian,hp,hm,zero_mul,mul_zero,sub_zero] at h
  exact hD (by linear_combination h)

theorem normalizedLegendreCurve_real (r M x : ℝ) (hx : x ∈ Ioo (-1) 1) :
    ((realOddLegendre r M x:ℝ):ℂ)=(normalizedLegendreCurve r M).value x := by
  have hz : 1-x ∈ Ioo (0:ℝ) 2 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have he : conj ((normalizedLegendreCurve r M).value x)=(normalizedLegendreCurve r M).value x := by
    dsimp [normalizedLegendreCurve,SecondOrderCurve.add,SecondOrderCurve.scale,endpointLegendreCurve]
    rw [endpointMode_conjugate r M hz]
    simp only [map_add,map_mul,starRingEnd_self_apply]
    ring
  have hi := congrArg Complex.im he
  simp only [Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · dsimp [realOddLegendre]
    change 0=((normalizedLegendreCurve r M).value x).im
    linarith

end Inflation.Modulation

import Inflation.Modulation.PhysicalRegularity
import Inflation.Ultraviolet.NormalizedUniqueness

/-! The quantitative canonical ultraviolet tail is identified with every
normalized physical flow on its positive domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

def physicalDressedFlow (r m : ℝ) (W : ℝ → Mat4) (t : ℝ) : Mat4 :=
  ((physicalUVData r m).rawFrame t)⁻¹*W t

theorem physical_uv_inverse_rate (r m : ℝ) (hr : r ≠ 0) (W : ℝ → Mat4)
    (hW : NormalizedPhysicalFlow r m W) :
    ∃ C b : ℝ,0≤C ∧ 0<b ∧ ∀ t≥b,
      ‖physicalDressedFlow r m W t-1‖≤C/t ∧
      ‖(physicalDressedFlow r m W t)⁻¹-1‖≤C/t := by
  let d := physicalUVData r m
  let k := msMultiplierConstant r (physicalMassSq r m) 1
  have hUV : UVHypotheses d 1 k := msUV_hypotheses hr (by norm_num) (by norm_num)
  have he (t : ℝ) : d.rawGenerator t=msGenerator t r (physicalMassSq r m) :=
    msUVData_rawGenerator _ _ _ _ _
  have hham : ∀ᵐ t,0<t → (d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0 :=
    Eventually.of_forall (fun t _ => by rw [he];exact physical_generator_hamiltonian r m t)
  obtain ⟨a,ha,F,hFAC,hFae,hFsym,hFlim,hFb,hRAC,hRae,hRsym⟩ := uv_L1_tail_exists hUV hham
  have ha0 : 0<a := lt_trans (by norm_num) ha
  let V := restoredFundamental d.rawFrame F
  have hVlim : Tendsto (fun t => (d.rawFrame t)⁻¹*V t) atTop (𝓝 (1 : Mat4)) := by
    convert! hFlim using 1
    funext t
    dsimp [V,restoredFundamental]
    rw [← mul_assoc,paperSymplectic_inv_mul (uv_rawFrame_symplectic d t),one_mul]
  have hpair : Tendsto (fun t => (W t).transpose*omega4*V t) atTop (𝓝 omega4) := by
    have ht : Tendsto (fun t => ((d.rawFrame t)⁻¹*W t).transpose) atTop (𝓝 (1 : Mat4)) := by
      simpa only [Function.comp_def,transpose4CLM_apply,Matrix.transpose_one] using
        (transpose4CLM.continuous.tendsto (1 : Mat4)).comp hW.2.2.2
    have hh := (ht.mul (tendsto_const_nhds : Tendsto (fun _ : ℝ => omega4) atTop (𝓝 omega4))).mul hVlim
    simpa only [one_mul,mul_one,raw_pair_eq_dressed] using hh
  have hWAC : LocallyACMatrixOnIoi W a := fun b c hb hc => hW.1 b c (ha0.trans hb) (ha0.trans hc)
  have hWae : ∀ᵐ t,a<t → HasDerivAt W (d.rawGenerator t*W t) t := by
    filter_upwards [hW.2.1] with t ht
    intro hta
    simpa only [he] using ht (ha0.trans hta)
  have htail : ∀ t>a,W t=V t := by
    intro t ht
    have hp := ac_pair_form_of_limit hWAC hRAC hWae hRae
      (hham.mono (fun u hu hut => hu (ha0.trans hut))) hpair t ht
    exact symplectic_pair_cancel (paperSymplectic_transpose_form (hW.2.2.1 t (ha0.trans ht))) hp
  obtain ⟨b,hba,hbound⟩ := hFb
  let C := uvLinearConstant k*(msPrimitiveConstant r+msRemainderConstant (physicalMassSq r m))
  have hk : 0≤uvLinearConstant k := by
    have hkn := hUV.cK_nonneg
    unfold uvLinearConstant
    positivity
  have hC : 0≤C := mul_nonneg hk (add_nonneg (msPrimitiveConstant_nonneg r) (norm_nonneg _))
  refine ⟨C,max b (a+1),hC,by have hh := le_max_right b (a+1);linarith,?_⟩
  intro t ht
  have hta : a<t := by have hh := le_max_right b (a+1);linarith
  have hF : physicalDressedFlow r m W t=F t := by
    dsimp [physicalDressedFlow]
    rw [htail t hta]
    change (d.rawFrame t)⁻¹*(d.rawFrame t*F t)=F t
    rw [← mul_assoc,paperSymplectic_inv_mul (uv_rawFrame_symplectic d t),one_mul]
  rw [hF]
  have hh := hbound t ((le_max_left _ _).trans ht)
  have hcoef : uvLinearConstant k*(d.epsOsc t+d.epsRem t)=C/t := by
    dsimp [C,d,physicalUVData,msUVData]
    ring
  simpa only [hcoef] using hh

end Inflation.Modulation

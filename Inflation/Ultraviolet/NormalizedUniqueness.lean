import Inflation.Ultraviolet.GlobalStateChannel

set_option maxHeartbeats 800000

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

lemma ac_pair_form_of_limit {F G K : ℝ → Mat4} {a : ℝ}
    (hF : LocallyACMatrixOnIoi F a) (hG : LocallyACMatrixOnIoi G a)
    (hdF : ∀ᵐ t,a<t → HasDerivAt F (K t*F t) t)
    (hdG : ∀ᵐ t,a<t → HasDerivAt G (K t*G t) t)
    (hK : ∀ᵐ t,a<t → (K t).transpose*omega4+omega4*K t=0)
    (hlim : Tendsto (fun t => (F t).transpose*omega4*G t) atTop (𝓝 omega4)) :
    ∀ x>a,(F x).transpose*omega4*G x=omega4 := by
  intro x hx
  have he : ∀ y>a,(F x).transpose*omega4*G x=(F y).transpose*omega4*G y := by
    intro y hy
    exact ac_pair_form_endpoints (hF x y hx hy) (hG x y hx hy)
      (hdF.mono (fun t h ht => h (positive_of_mem_uIcc hx hy ht)))
      (hdG.mono (fun t h ht => h (positive_of_mem_uIcc hx hy ht)))
      (hK.mono (fun t h ht => h (positive_of_mem_uIcc hx hy ht)))
  have hc : Tendsto (fun t => (F t).transpose*omega4*G t) atTop
      (𝓝 ((F x).transpose*omega4*G x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop a] with y hy
    exact he y hy
  exact tendsto_nhds_unique hc hlim

lemma raw_pair_eq_dressed (d : UVKernelData) (W V : ℝ → Mat4) (t : ℝ) :
    (((d.rawFrame t)⁻¹*W t).transpose*omega4*((d.rawFrame t)⁻¹*V t))=
      (W t).transpose*omega4*V t := by
  rw [Matrix.transpose_mul]
  calc
    _ = (W t).transpose*((d.rawFrame t)⁻¹.transpose*omega4*(d.rawFrame t)⁻¹)*V t := by noncomm_ring
    _ = _ := by rw [paperSymplectic_transpose_form (paperSymplectic_inverse (uv_rawFrame_symplectic d t))]

/-- Uniqueness on the entire physical half-line among all locally AC raw
solutions normalized in the actual interaction frame, not only among the
particular countable-patch construction. No condition is imposed at x=0. -/
theorem uv_L1_normalized_global_unique (d : UVKernelData) {W V : ℝ → Mat4}
    (hW : LocallyACMatrixOnIoi W 0) (hV : LocallyACMatrixOnIoi V 0)
    (hdW : ∀ᵐ t,0<t → HasDerivAt W (d.rawGenerator t*W t) t)
    (hdV : ∀ᵐ t,0<t → HasDerivAt V (d.rawGenerator t*V t) t)
    (hK : ∀ᵐ t,0<t → (d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0)
    (htW : Tendsto (fun t => (d.rawFrame t)⁻¹*W t) atTop (𝓝 (1:Mat4)))
    (htV : Tendsto (fun t => (d.rawFrame t)⁻¹*V t) atTop (𝓝 (1:Mat4))) :
    ∀ x>0,W x=V x := by
  have hpair {U : ℝ → Mat4}
      (hu : Tendsto (fun t => (d.rawFrame t)⁻¹*U t) atTop (𝓝 (1:Mat4))) :
      Tendsto (fun t => (W t).transpose*omega4*U t) atTop (𝓝 omega4) := by
    have ht : Tendsto (fun t => ((d.rawFrame t)⁻¹*W t).transpose) atTop (𝓝 (1:Mat4)) := by
      simpa only [Function.comp_def,transpose4CLM_apply,Matrix.transpose_one] using
        (transpose4CLM.continuous.tendsto (1:Mat4)).comp htW
    have hh := (ht.mul (tendsto_const_nhds : Tendsto (fun _ : ℝ => omega4) atTop (𝓝 omega4))).mul hu
    simpa only [one_mul,mul_one,raw_pair_eq_dressed] using hh
  intro x hx
  exact symplectic_pair_cancel (ac_pair_form_of_limit hW hW hdW hdW hK (hpair htW) x hx)
    (ac_pair_form_of_limit hW hV hdW hdV hK (hpair htV) x hx)

end Inflation

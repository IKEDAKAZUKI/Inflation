import Inflation.Ultraviolet.NormalizedTail
import Inflation.Ultraviolet.InteractionFrame

set_option maxHeartbeats 800000

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

lemma scalarPrimitive_locallyAC {g : ℝ → ℝ} {a b : ℝ}
    (hg : LocallyIntervalIntegrableOnIci g a) (hb : a ≤ b) :
    ∀ c d : ℝ,a<c → a<d →
      AbsolutelyContinuousOnInterval (fun x => ∫ u in b..x,g u) c d := by
  intro c d hc hd
  have hp := (hg c hc.le d hd.le).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  apply ac_congr_on ((ac_constant (∫ u in b..c,g u) c d).fun_add hp)
  intro x hx
  exact intervalIntegral.integral_add_adjacent_intervals (hg b hb c hc.le)
    (hg c hc.le x (positive_of_mem_uIcc hc hd hx).le)

lemma scalarPrimitive_ae_derivative {g : ℝ → ℝ} {a b : ℝ}
    (hg : LocallyIntervalIntegrableOnIci g a) (hb : a ≤ b) :
    ∀ᵐ x,a<x → HasDerivAt (fun y => ∫ u in b..y,g u) (g x) x := by
  have hn (n : ℕ) : ∀ᵐ x,x ∈ uIcc a (b+n+1) →
      HasDerivAt (fun y => ∫ u in b..y,g u) (g x) x := by
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hi := (hg a le_rfl (b+n+1) (by linarith)).ae_hasDerivAt_integral
    filter_upwards [hi] with x hx
    intro ht
    apply hx ht b
    rw [uIcc_of_le (by linarith : a ≤ b+n+1)]
    constructor <;> linarith
  have hall := ae_all_iff.mpr hn
  filter_upwards [hall] with x hx
  intro hxa
  obtain ⟨n,hn⟩ := exists_nat_gt (x-b)
  apply hx n
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [uIcc_of_le (by linarith : a ≤ b+n+1)]
  constructor <;> linarith

lemma ac_comp_dist_bound {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : ℝ → E} {a b C : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (g : E → F) (hC : 0 ≤ C) (hg : ∀ u v,dist (g u) (g v) ≤ C*dist u v) :
    AbsolutelyContinuousOnInterval (fun t => g (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro e he
  have hCp : 0<C+1 := by linarith
  obtain ⟨d,hd,h⟩ := hf (e/(C+1)) (div_pos he hCp)
  refine ⟨d,hd,?_⟩
  intro p hp hsmall
  have hsum := h p hp hsmall
  calc
    _ ≤ C*(∑ i ∈ Finset.range p.1,dist (f (p.2 i).1) (f (p.2 i).2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hg _ _)
    _ ≤ (C+1)*(∑ i ∈ Finset.range p.1,dist (f (p.2 i).1) (f (p.2 i).2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg (fun _ _ => dist_nonneg))
    _ < (C+1)*(e/(C+1)) := mul_lt_mul_of_pos_left hsum hCp
    _ = e := mul_div_cancel₀ e hCp.ne'

lemma bsRotation_ac {theta : ℝ → ℝ} {a b : ℝ}
    (ht : AbsolutelyContinuousOnInterval theta a b) :
    AbsolutelyContinuousOnInterval (fun x => bsRotation4 (theta x)) a b := by
  apply ac_comp_dist_bound ht bsRotation4 (by norm_num : (0:ℝ) ≤ 1)
  intro u v
  simpa only [dist_eq_norm,Real.norm_eq_abs,one_mul] using bsRotation4_lipschitz u v

/-- The phase is the original integral of the actual locally-L1 turn. -/
theorem uv_theta_ac_and_ae {d : UVKernelData} {xMin cK : ℝ} (h : UVHypotheses d xMin cK) :
    (∀ b c : ℝ,xMin<b → xMin<c → AbsolutelyContinuousOnInterval d.theta b c) ∧
    (∀ᵐ x,xMin<x → HasDerivAt d.theta (d.r x/(2*x)) x) := by
  have hc := scalarPrimitive_locallyAC h.turnLocallyIntegrable h.xStar_mem
  have hd := scalarPrimitive_ae_derivative h.turnLocallyIntegrable h.xStar_mem
  constructor
  · intro b c hb hc0
    exact (hc b c hb hc0).const_mul (1/2:ℝ)
  · filter_upwards [hd] with x hx
    intro hxa
    have hder := (hx hxa).const_mul (1/2:ℝ)
    convert! hder using 1 <;> ring

lemma uv_freeFrame_ac (d : UVKernelData) (a b : ℝ) :
    AbsolutelyContinuousOnInterval d.freeFrame a b := by
  have h : ContDiff ℝ 1 d.freeFrame := by unfold UVKernelData.freeFrame freeRotation4; fun_prop
  exact h.contDiffOn.absolutelyContinuousOnInterval

/-- Actual orthogonal/symplectic free-and-turn frame at local AC regularity. -/
theorem uv_rawFrame_ac {d : UVKernelData} {xMin cK : ℝ} (h : UVHypotheses d xMin cK) :
    LocallyACMatrixOnIoi d.rawFrame xMin := by
  intro b c hb hc
  exact ac_matrix_mul (uv_freeFrame_ac d b c) (bsRotation_ac ((uv_theta_ac_and_ae h).1 b c hb hc))

/-- The source raw-frame derivative derived a.e.; no continuity of the turn
profile is needed to differentiate its accumulated phase. -/
theorem uv_rawFrame_ae_derivative {d : UVKernelData} {xMin cK : ℝ} (h : UVHypotheses d xMin cK) :
    ∀ᵐ x,xMin<x → HasDerivAt d.rawFrame
      (d.rawGenerator x*d.rawFrame x-d.rawFrame x*(d.KoscRot x+d.KremRot x)) x := by
  filter_upwards [(uv_theta_ac_and_ae h).2] with x hx
  intro hxa
  have hb0 := (bsRotation4_hasDerivAt (d.theta x)).scomp x (hx hxa)
  have hb : HasDerivAt (fun u => bsRotation4 (d.theta u))
      ((d.r x/(2*x)) • BS4.kBS4*bsRotation4 (d.theta x)) x := by
    simpa only [Function.comp_def,Matrix.smul_mul] using hb0
  have hd := (uv_freeFrame_hasDerivAt d x).mul hb
  have hu : (d.freeFrame x).transpose*d.freeFrame x=1 := freeRotation4_orthogonal (x-d.xStar)
  have he : (-omega4*d.freeFrame x)*bsRotation4 (d.theta x)+
      d.freeFrame x*((d.r x/(2*x)) • BS4.kBS4*bsRotation4 (d.theta x))=
      d.rawGenerator x*d.rawFrame x-d.rawFrame x*(d.KoscRot x+d.KremRot x) := by
    unfold UVKernelData.rawGenerator UVKernelData.rawFrame
    have hg : (-omega4+d.freeFrame x*d.Gtilde x*(d.freeFrame x).transpose)*
        (d.freeFrame x*bsRotation4 (d.theta x))=
        -omega4*d.freeFrame x*bsRotation4 (d.theta x)+d.freeFrame x*d.Gtilde x*bsRotation4 (d.theta x) := by
      rw [Matrix.add_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (d.freeFrame x).transpose,hu,one_mul]
    rw [hg,mul_assoc (d.freeFrame x) (bsRotation4 (d.theta x)),uv_rotation_kernel_cancellation]
    rw [h.decomposition x hxa.le]
    noncomm_ring
  rw [he] at hd
  exact hd

/-- Construct the original raw tail and restore the same Hamiltonian ODE. -/
theorem uv_L1_raw_tail {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ t∈Ici a,‖d.P t‖ ≤ (1/2:ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun t => nearIdentityGenerator (d.P t) (d.KoscRot t) (d.KremRot t)) (volume.restrict (Ici a)))
    (hK : ∀ᵐ t,a<t → (d.KoscRot t+d.KremRot t).transpose*omega4+omega4*(d.KoscRot t+d.KremRot t)=0) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
    LocallyACMatrixOnIoi (restoredFundamental d.rawFrame F) a ∧
    (∀ᵐ t,a<t → HasDerivAt (restoredFundamental d.rawFrame F)
      (d.rawGenerator t*restoredFundamental d.rawFrame F t) t) ∧
    (∀ t>a,IsPaperSymplectic (restoredFundamental d.rawFrame F t)) := by
  have hF := uv_L1_canonical_tail h ha hsmall hr hm hK
  have hFrame := uv_rawFrame_ac h
  constructor
  · intro b c hb hc
    exact ac_matrix_mul (hFrame b c (ha.trans_lt hb) (ha.trans_lt hc)) (hF.1 b c hb hc)
  constructor
  · filter_upwards [(uv_rawFrame_ae_derivative h),hF.2.1] with t hU hFt
    intro ht
    exact restoredFundamental_hasDerivAt (K := fun u => d.KoscRot u+d.KremRot u)
      (hU (ha.trans_lt ht)) (hFt ht)
  · intro t ht
    exact paperSymplectic_mul (uv_rawFrame_symplectic d t) (hF.2.2.1 t ht)

end Inflation

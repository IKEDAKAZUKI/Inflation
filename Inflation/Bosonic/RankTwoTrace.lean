import Inflation.Bosonic.TraceJordan

/-! Actual CFC trace norm for the difference between a pure state and an
unnormalized orthogonal cutoff. This does not assume the still-separate general
trace-class triangle/Banach API. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

lemma positive_trace_smul {ι : Type*} (c : ℝ) (hc : 0≤c) (T : FockOperator ι)
    (hT : 0≤T) (ht : IsFockTraceClass T) :
    0≤(c:ℂ) • T ∧ IsFockTraceClass ((c:ℂ) • T) ∧
    fockTraceNorm ((c:ℂ) • T)=c*fockTraceNorm T := by
  refine ⟨smul_nonneg (by exact_mod_cast hc) hT,fock_trace_class_smul _ _ ht,?_⟩
  rw [fock_trace_norm_smul _ _ ht,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]

def rankTwoDifference {ι : Type*} (u v : FockSpace ι) : FockOperator ι :=
  rankOne ℂ (u+v) (u+v)-rankOne ℂ u u

def rankTwoNumerator {ι : Type*} (u v : FockSpace ι) : FockOperator ι :=
  ((‖v‖^2 : ℝ):ℂ) • rankOne ℂ (u+v) (u+v)+
    ((‖v‖^2 : ℝ):ℂ) • rankOne ℂ u u+((2*‖u‖^2 : ℝ):ℂ) • rankOne ℂ v v

lemma rank_two_numerator_properties {ι : Type*} (u v : FockSpace ι) :
    0≤rankTwoNumerator u v ∧ IsFockTraceClass (rankTwoNumerator u v) ∧
    fockTraceNorm (rankTwoNumerator u v)=
      ‖v‖^2*‖u+v‖^2+‖v‖^2*‖u‖^2+2*‖u‖^2*‖v‖^2 := by
  have hP := positive_trace_smul (‖v‖^2) (sq_nonneg _) (rankOne ℂ (u+v) (u+v))
    (rank_one_nonneg _) (rank_one_trace_class _)
  have hQ := positive_trace_smul (‖v‖^2) (sq_nonneg _) (rankOne ℂ u u)
    (rank_one_nonneg _) (rank_one_trace_class _)
  have hR := positive_trace_smul (2*‖u‖^2) (by positivity) (rankOne ℂ v v)
    (rank_one_nonneg _) (rank_one_trace_class _)
  have hPQ := positive_trace_class_add _ _ hP.1 hQ.1 hP.2.1 hQ.2.1
  refine ⟨add_nonneg (add_nonneg hP.1 hQ.1) hR.1,
    positive_trace_class_add _ _ (add_nonneg hP.1 hQ.1) hR.1 hPQ hR.2.1,?_⟩
  unfold rankTwoNumerator
  rw [positive_trace_norm_add _ _ (add_nonneg hP.1 hQ.1) hR.1 hPQ hR.2.1,
    positive_trace_norm_add _ _ hP.1 hQ.1 hP.2.1 hQ.2.1]
  rw [hP.2.2,hQ.2.2,hR.2.2,rank_one_trace_norm,rank_one_trace_norm,rank_one_trace_norm]

lemma rank_two_numerator_square {ι : Type*} (u v : FockSpace ι) (huv : inner ℂ u v=0) :
    rankTwoNumerator u v*rankTwoNumerator u v=
      ((‖v‖^4+4*‖u‖^2*‖v‖^2 : ℝ):ℂ) • (rankTwoDifference u v*rankTwoDifference u v) := by
  have hvu : inner ℂ v u=0 := by rw [← inner_conj_symm,huv];simp
  apply operator_ext_ket
  intro i
  simp only [rankTwoNumerator,rankTwoDifference,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    rankOne_apply,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    inner_sub_left,inner_sub_right,map_smul,map_add,map_sub,huv,hvu,mul_zero,zero_mul,add_zero,zero_add]
  simp only [inner_self_eq_norm_sq_to_K,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  module

/-- An exact infinite-dimensional rank-two trace norm, using the actual CFC
absolute value and a positive finite-rank candidate for its square root. -/
theorem orthogonal_pure_cutoff_trace_norm {ι : Type*}
    (u v : FockSpace ι) (huv : inner ℂ u v=0) :
    IsFockTraceClass (rankTwoDifference u v) ∧
    fockTraceNorm (rankTwoDifference u v)=Real.sqrt (‖v‖^4+4*‖u‖^2*‖v‖^2) := by
  by_cases hv : v=0
  · subst v
    simp [rankTwoDifference,IsFockTraceClass,fockTraceNorm]
  have hvs : 0<‖v‖ := norm_pos_iff.mpr hv
  let D := Real.sqrt (‖v‖^4+4*‖u‖^2*‖v‖^2)
  have hd : 0<D := Real.sqrt_pos.mpr (by positivity)
  have hd2 : D^2=‖v‖^4+4*‖u‖^2*‖v‖^2 := Real.sq_sqrt (by positivity)
  have hN := rank_two_numerator_properties u v
  let B : FockOperator ι := ((1/D : ℝ):ℂ) • rankTwoNumerator u v
  have hB := positive_trace_smul (1/D) (by positivity) (rankTwoNumerator u v) hN.1 hN.2.1
  have hsa : IsSelfAdjoint (rankTwoDifference u v) :=
    (rank_one_nonneg (u+v)).isSelfAdjoint.sub (rank_one_nonneg u).isSelfAdjoint
  have hb2 : B*B=star (rankTwoDifference u v)*rankTwoDifference u v := by
    rw [hsa.star_eq]
    dsimp only [B]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,rank_two_numerator_square u v huv,smul_smul]
    have hcoef : ((1/D : ℝ):ℂ)*((1/D : ℝ):ℂ)*
        ((‖v‖^4+4*‖u‖^2*‖v‖^2 : ℝ):ℂ)=1 := by
      norm_cast
      rw [← hd2]
      field_simp
    rw [hcoef,one_smul]
  have habs : CFC.abs (rankTwoDifference u v)=B := by
    rw [CFC.abs,CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) hB.1]
    exact hb2
  have hTC : IsFockTraceClass (rankTwoDifference u v) := by
    have hs : IsFockTraceClass B := hB.2.1
    simpa only [IsFockTraceClass,habs,CFC.abs_of_nonneg B hB.1] using hs
  refine ⟨hTC,?_⟩
  have he : fockTraceNorm (rankTwoDifference u v)=fockTraceNorm B := by
    simp only [fockTraceNorm,habs,CFC.abs_of_nonneg B hB.1]
  rw [he,hB.2.2,hN.2.2,norm_add_sq (𝕜:=ℂ),huv]
  change (1/D)*(‖v‖^2*(‖u‖^2+2*(0:ℝ)+‖v‖^2)+‖v‖^2*‖u‖^2+2*‖u‖^2*‖v‖^2)=D
  field_simp [ne_of_gt hd]
  nlinarith [hd2]

/-- The unnormalized pure-state cutoff needs its OWN trace-norm convergence,
separate from the PT convergence. -/
theorem normalized_orthogonal_cutoff_bound {ι : Type*}
    (u v : FockSpace ι) (huv : inner ℂ u v=0) (hn : ‖u+v‖=1) :
    IsFockTraceClass (rankTwoDifference u v) ∧ fockTraceNorm (rankTwoDifference u v)≤2*‖v‖ := by
  have h := orthogonal_pure_cutoff_trace_norm u v huv
  refine ⟨h.1,?_⟩
  rw [h.2]
  have hs : ‖u‖^2+‖v‖^2=1 := by
    have hh := norm_add_sq (𝕜:=ℂ) u v
    rw [hn,huv] at hh
    simpa using hh.symm
  have hd := Real.sq_sqrt (show 0≤‖v‖^4+4*‖u‖^2*‖v‖^2 by positivity)
  have hp := Real.sqrt_nonneg (‖v‖^4+4*‖u‖^2*‖v‖^2)
  have hb : ‖v‖^4+4*‖u‖^2*‖v‖^2≤4*‖v‖^2 := by
    nlinarith [sq_nonneg (‖v‖^2)]
  nlinarith [norm_nonneg v]

end Inflation.Bosonic

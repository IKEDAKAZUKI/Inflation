import Inflation.Bosonic.TraceControl
import Mathlib.Analysis.Normed.Operator.Extend

/-! A contraction polar factor for actual bounded Fock operators.
The factor is extended from the range of the CFC absolute value and is zero
on its orthogonal complement. No spectral or trace-class premise is assumed. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

lemma abs_inner_map {ι : Type*} (T : FockOperator ι) (x y : FockSpace ι) :
    inner ℂ (CFC.abs T x) (CFC.abs T y)=inner ℂ (T x) (T y) := by
  have hs : IsSelfAdjoint (CFC.abs T) := (CFC.abs_nonneg T).isSelfAdjoint
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,hs.star_eq]
  rw [← ContinuousLinearMap.mul_apply,CFC.abs_mul_abs]
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

lemma abs_norm_map {ι : Type*} (T : FockOperator ι) (x : FockSpace ι) :
    ‖CFC.abs T x‖=‖T x‖ := by
  have hh (v : FockSpace ι) : inner ℂ v v=((‖v‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h := congrArg Complex.re (abs_inner_map T x x)
  rw [hh,hh,Complex.ofReal_re,Complex.ofReal_re] at h
  nlinarith [norm_nonneg (CFC.abs T x),norm_nonneg (T x)]

def closureInclusion {ι : Type*} (M : Submodule ℂ (FockSpace ι)) :
    M →L[ℂ] M.topologicalClosure :=
  (Submodule.inclusion M.le_topologicalClosure).mkContinuous 1 (by intro x; simp)

lemma closure_inclusion_dense {ι : Type*} (M : Submodule ℂ (FockSpace ι)) :
    DenseRange (closureInclusion M) := by
  intro y
  apply Metric.mem_closure_iff.mpr
  intro eps heps
  have hy : (y : FockSpace ι)∈closure (M : Set (FockSpace ι)) := y.property
  obtain ⟨x,hx,hxy⟩ := Metric.mem_closure_iff.mp hy eps heps
  exact ⟨closureInclusion M ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,hxy⟩

lemma closure_inclusion_isometry {ι : Type*} (M : Submodule ℂ (FockSpace ι)) :
    Isometry (closureInclusion M) := by intro x y; rfl

/-- The actual polar contraction, including the reverse identity used to
extract the CFC trace norm. The proof also covers zero and nonclosed range. -/
theorem exists_fock_polar_contraction {ι : Type*} (T : FockOperator ι) :
    ∃ U : FockOperator ι, ‖U‖≤1 ∧ T=U*CFC.abs T ∧ CFC.abs T=star U*T := by
  let M := LinearMap.range (CFC.abs T).toLinearMap
  let C := M.topologicalClosure
  letI : CompleteSpace C := M.isClosed_topologicalClosure.completeSpace_coe
  let e := closureInclusion M
  have hd : DenseRange e := closure_inclusion_dense M
  have he : IsUniformInducing e := (closure_inclusion_isometry M).isUniformInducing
  have hb : ∃ c : ℝ,∀ x : FockSpace ι,‖T x‖≤c*‖CFC.abs T x‖ :=
    ⟨1,fun x=>by rw [one_mul,abs_norm_map]⟩
  let F : M →L[ℂ] FockSpace ι := T.toLinearMap.compLeftInverse (CFC.abs T).toLinearMap
  have hF : ∀ x : FockSpace ι,F ⟨CFC.abs T x,⟨x,rfl⟩⟩=T x := by
    intro x
    exact LinearMap.compLeftInverse_apply_of_bdd _ _ hb x _ rfl
  have hnF : ∀ x : M,‖F x‖=‖x‖ := by
    intro z
    obtain ⟨x,hx⟩ := z.property
    have hh : F z=T x := LinearMap.compLeftInverse_apply_of_bdd _ _ hb x z.val hx
    rw [hh]
    change ‖T x‖=‖z.val‖
    rw [← hx]
    exact (abs_norm_map T x).symm
  let G : C →L[ℂ] FockSpace ι := F.extend e
  have hG : ∀ x : M,G (e x)=F x := fun x=>ContinuousLinearMap.extend_eq F hd he x
  have hnG : ∀ x : C,‖G x‖=‖x‖ := by
    intro z
    exact hd.induction (by
      rintro _ ⟨x,rfl⟩
      rw [hG,hnF]
      rfl) (isClosed_eq G.continuous.norm continuous_norm) z
  let V : C →ₗᵢ[ℂ] FockSpace ι := ⟨G.toLinearMap,hnG⟩
  let U : FockOperator ι := G.comp C.orthogonalProjectionOnto
  have hU : ∀ x : FockSpace ι,U (CFC.abs T x)=T x := by
    intro x
    have hc : CFC.abs T x∈C := M.le_topologicalClosure ⟨x,rfl⟩
    change G (C.orthogonalProjectionOnto (CFC.abs T x))=T x
    rw [show C.orthogonalProjectionOnto (CFC.abs T x)=e ⟨CFC.abs T x,⟨x,rfl⟩⟩ from
      C.orthogonalProjectionOnto_mem_subspace_eq_self ⟨CFC.abs T x,hc⟩,hG,hF]
  refine ⟨U,?_,?_,?_⟩
  · apply U.opNorm_le_bound (by norm_num)
    intro x
    change ‖G (C.orthogonalProjectionOnto x)‖≤1*‖x‖
    rw [hnG,one_mul]
    exact C.norm_orthogonalProjectionOnto_apply_le x
  · apply ContinuousLinearMap.ext
    intro x
    exact (hU x).symm
  · apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    have hc : CFC.abs T y∈C := M.le_topologicalClosure ⟨y,rfl⟩
    have hy : G ⟨CFC.abs T y,hc⟩=T y := by
      change G (e ⟨CFC.abs T y,⟨y,rfl⟩⟩)=T y
      rw [hG,hF]
    change inner ℂ x (CFC.abs T y)=inner ℂ x ((star U) (T y))
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    change _=inner ℂ (G (C.orthogonalProjectionOnto x)) (T y)
    rw [← hy]
    change _=inner ℂ (V (C.orthogonalProjectionOnto x)) (V ⟨CFC.abs T y,hc⟩)
    rw [V.inner_map_map]
    exact (C.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨CFC.abs T y,hc⟩ x).symm

end Inflation.Bosonic

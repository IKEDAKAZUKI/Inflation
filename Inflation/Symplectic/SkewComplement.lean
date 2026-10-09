import Inflation.Symplectic.SkewPlane
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Module

/-! A second oriented plane obtained by projecting an actual Gram eigenbasis.
No division by an eigenvalue difference occurs, so repeated roots are retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Inflation.Sp4
open InnerProductSpace

def planeProjectMatrix (e f : PhaseVec) : Phase :=
  1 - Matrix.vecMulVec e e - Matrix.vecMulVec f f

theorem act_plane_project (e f x : PhaseVec) :
    act (planeProjectMatrix e f) x = x - (inner ℝ e x) • e - (inner ℝ f x) • f := by
  ext i
  simp only [act_apply, planeProjectMatrix, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [Pi.sub_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.smul_apply,
    op_smul_eq_smul, smul_eq_mul]
  rw [dotProduct_comm (x : (Fin 2 × Fin 2) → ℝ) e,
    dotProduct_comm (x : (Fin 2 × Fin 2) → ℝ) f]

theorem plane_project_orthogonal (e f : PhaseVec) (he : ‖e‖=1) (hf : ‖f‖=1)
    (hef : inner ℝ e f=0) (x : PhaseVec) :
    inner ℝ e (act (planeProjectMatrix e f) x)=0 ∧
      inner ℝ f (act (planeProjectMatrix e f) x)=0 := by
  have hee : inner ℝ e e=1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hff : inner ℝ f f=1 := by rw [real_inner_self_eq_norm_sq, hf]; norm_num
  have hfe : inner ℝ f e=0 := by rw [real_inner_comm,hef]
  rw [act_plane_project]
  simp only [inner_sub_right,inner_smul_right,hee,hff,hef,hfe,mul_one,mul_zero,
    sub_self,sub_zero,zero_sub]
  constructor <;> trivial

theorem plane_project_nonzero (e f : PhaseVec) (he : ‖e‖=1) (hf : ‖f‖=1) :
    act (planeProjectMatrix e f) ≠ 0 := by
  have hee : (e : (Fin 2 × Fin 2) → ℝ) ⬝ᵥ e=1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,he,one_pow] using
      (real_inner_self_eq_norm_sq e)
  have hff : (f : (Fin 2 × Fin 2) → ℝ) ⬝ᵥ f=1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,hf,one_pow] using
      (real_inner_self_eq_norm_sq f)
  intro hz
  have hm : planeProjectMatrix e f=0 := (Matrix.toLpLin 2 2).injective (by simpa [act] using hz)
  have ht := congrArg Matrix.trace hm
  norm_num [planeProjectMatrix,Matrix.trace_sub,Matrix.trace_vecMulVec,hee,hff] at ht

theorem plane_project_commutes (K : Phase) (hK : K.transpose = -K)
    (nu : ℝ) (e f : PhaseVec) (he : act K e=(-nu) • f) (hf : act K f=nu • e)
    (x : PhaseVec) :
    act K (act (planeProjectMatrix e f) x)=act (planeProjectMatrix e f) (act K x) := by
  have hxe : inner ℝ e (act K x)=nu*inner ℝ f x := by
    calc
      _ = inner ℝ (act K.transpose e) x := by
        simpa only [Matrix.transpose_transpose] using (act_inner_left K.transpose e x).symm
      _ = _ := by rw [hK,act_neg,he,inner_neg_left,inner_smul_left]; simp
  have hxf : inner ℝ f (act K x)=(-nu)*inner ℝ e x := by
    calc
      _ = inner ℝ (act K.transpose f) x := by
        simpa only [Matrix.transpose_transpose] using (act_inner_left K.transpose f x).symm
      _ = _ := by rw [hK,act_neg,hf,inner_neg_left,inner_smul_left]; simp
  simp only [act_plane_project,map_sub,map_smul,he,hf,hxe,hxf]
  module

theorem plane_project_gram_commutes (K : Phase) (hK : K.transpose = -K)
    (nu : ℝ) (e f : PhaseVec) (he : act K e=(-nu) • f) (hf : act K f=nu • e)
    (x : PhaseVec) :
    act (K.transpose*K) (act (planeProjectMatrix e f) x)=
      act (planeProjectMatrix e f) (act (K.transpose*K) x) := by
  rw [hK,neg_mul]
  simp only [act_neg,← act_mul,plane_project_commutes K hK nu e f he hf,map_neg]

/-- A nonzero projected eigenvector remains an eigenvector, including equal roots. -/
theorem skew_complement_eigenvector (K : Phase) (hK : K.transpose = -K)
    (hd : Matrix.det K ≠ 0) (nu : ℝ) (e f : PhaseVec)
    (he : ‖e‖=1) (hf : ‖f‖=1) (hef : inner ℝ e f=0)
    (hKe : act K e=(-nu) • f) (hKf : act K f=nu • e) :
    ∃ (lam : ℝ) (g : PhaseVec), 0 < lam ∧ ‖g‖=1 ∧
      inner ℝ e g=0 ∧ inner ℝ f g=0 ∧ act (K.transpose*K) g=lam • g := by
  let G := K.transpose*K
  have hG : G.PosDef := gram_posDef_of_det K hd
  let b := hG.isHermitian.eigenvectorBasis
  let P := act (planeProjectMatrix e f)
  have hex : ∃ j : Fin 2 × Fin 2, P (b j) ≠ 0 := by
    by_contra! hz
    have hp : P=0 := b.toBasis.ext (fun j => hz j)
    exact plane_project_nonzero e f he hf hp
  obtain ⟨j,hj⟩ := hex
  let x := P (b j)
  let lam := hG.isHermitian.eigenvalues j
  have hl : 0 < lam := hG.eigenvalues_pos j
  have hx : x ≠ 0 := hj
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hb : act G (b j)=lam • b j := by
    ext i
    exact congrFun (hG.isHermitian.mulVec_eigenvectorBasis j) i
  have hgx : act G x=lam • x := by
    dsimp [x,P]
    rw [plane_project_gram_commutes K hK nu e f hKe hKf,hb,map_smul]
  let g := ‖x‖⁻¹ • x
  have hg : ‖g‖=1 := by
    simp only [g,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg x)]
    exact inv_mul_cancel₀ hnorm
  have horth := plane_project_orthogonal e f he hf hef (b j)
  refine ⟨lam,g,hl,hg,?_,?_,?_⟩
  · change inner ℝ e (‖x‖⁻¹ • x)=0
    rw [inner_smul_right,show inner ℝ e x=0 from horth.1,mul_zero]
  · change inner ℝ f (‖x‖⁻¹ • x)=0
    rw [inner_smul_right,show inner ℝ f x=0 from horth.2,mul_zero]
  · dsimp [g]
    rw [map_smul,hgx]
    module

end Inflation.Sp4

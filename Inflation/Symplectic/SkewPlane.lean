import Inflation.Symplectic.GroupedBlocks
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! A positive oriented invariant plane of an invertible real skew matrix.
The construction uses an eigenvector of KᵀK and divides only by its positive
frequency. Repeated eigenvalues are admitted throughout. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Sp4
open InnerProductSpace

abbrev PhaseVec := EuclideanSpace ℝ (Fin 2 × Fin 2)

def act (K : Phase) : PhaseVec →ₗ[ℝ] PhaseVec := Matrix.toLpLin 2 2 K

@[simp] theorem act_apply (K : Phase) (x : PhaseVec) (i : Fin 2 × Fin 2) :
    act K x i=K.mulVec x i := rfl

 theorem act_mul (K L : Phase) (x : PhaseVec) : act K (act L x)=act (K*L) x := by
  ext i
  exact congrFun (Matrix.mulVec_mulVec x K L) i

 theorem act_neg (K : Phase) (x : PhaseVec) : act (-K) x = -act K x := by
  ext i
  simp [act,Matrix.toLpLin_apply]

 theorem act_inner_left (K : Phase) (x y : PhaseVec) :
    inner ℝ (act K x) y=inner ℝ x (act K.transpose y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  change y ⬝ᵥ K.mulVec x=K.transpose.mulVec y ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]

 theorem skew_self_inner (K : Phase) (hK : K.transpose = -K) (x : PhaseVec) :
    inner ℝ x (act K x)=0 := by
  have h := act_inner_left K x x
  rw [hK,act_neg,inner_neg_right,real_inner_comm] at h
  linarith

 theorem gram_posDef_of_det (K : Phase) (hK : Matrix.det K ≠ 0) : (K.transpose*K).PosDef := by
  have hp : (K.transpose*K).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self K
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hp.isHermitian,?_⟩
  intro x hx
  have hi := Matrix.nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK)
  have hn : K.mulVec x ≠ 0 := by
    intro hz
    have he := congrArg (fun y => K⁻¹.mulVec y) hz
    rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec,Matrix.mulVec_zero] at he
    exact hx he
  rw [star_trivial,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  have hp0 : 0 ≤ K.mulVec x ⬝ᵥ K.mulVec x :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg (K.mulVec x i))
  have hp1 : K.mulVec x ⬝ᵥ K.mulVec x ≠ 0 := by
    intro hz
    exact hn (dotProduct_self_eq_zero.mp hz)
  exact lt_of_le_of_ne hp0 hp1.symm

/-- A genuine oriented orthonormal plane, without a simple-spectrum hypothesis. -/
 theorem skew_positive_plane (K : Phase) (hSkew : K.transpose = -K) (hK : Matrix.det K ≠ 0) :
    ∃ (nu : ℝ) (e f : PhaseVec), 0 < nu ∧ ‖e‖=1 ∧ ‖f‖=1 ∧ inner ℝ e f=0 ∧
      act K e=(-nu) • f ∧ act K f=nu • e := by
  let G := K.transpose*K
  have hG : G.PosDef := gram_posDef_of_det K hK
  let lam := hG.isHermitian.eigenvalues (0,0)
  let e := hG.isHermitian.eigenvectorBasis (0,0)
  let nu := Real.sqrt lam
  have hl : 0 < lam := hG.eigenvalues_pos (0,0)
  have hn : 0 < nu := Real.sqrt_pos.mpr hl
  have hn2 : nu^2=lam := Real.sq_sqrt hl.le
  have he : ‖e‖=1 := hG.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one (0,0)
  have heig : act G e=lam • e := by
    ext i
    exact congrFun (hG.isHermitian.mulVec_eigenvectorBasis (0,0)) i
  have hK2 : K*K = -G := by simp [G,hSkew,neg_mul]
  have hKe : act K (act K e)=(-lam) • e := by
    rw [act_mul,hK2,act_neg,heig,neg_smul]
  have hnorm : ‖act K e‖^2=lam := by
    rw [← real_inner_self_eq_norm_sq,act_inner_left,act_mul,heig,
      inner_smul_right,real_inner_self_eq_norm_sq,he]
    ring
  let f := (-nu⁻¹) • act K e
  have hf2 : ‖f‖^2=1 := by
    dsimp [f]
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,inv_pow,hnorm,hn2]
    exact inv_mul_cancel₀ hl.ne'
  have hf : ‖f‖=1 := by nlinarith only [hf2,norm_nonneg f]
  have hef : inner ℝ e f=0 := by
    dsimp [f]
    rw [inner_smul_right,skew_self_inner K hSkew e,mul_zero]
  refine ⟨nu,e,f,hn,he,hf,hef,?_,?_⟩
  · dsimp [f]
    rw [smul_smul]
    have hc : (-nu)*(-nu⁻¹)=1 := by field_simp
    rw [hc,one_smul]
  · dsimp [f]
    rw [map_smul,hKe,smul_smul]
    have hc : (-nu⁻¹)*(-lam)=nu := by rw [← hn2]; field_simp
    rw [hc]

end Inflation.Sp4

import Inflation.Symplectic.GroupedBlocks
import Mathlib.Analysis.Matrix.PosDef

/-! Three exact shear charts cover every original real symplectic matrix.
The determinant identity below is the real-algebra form of the complex
Gram argument, including every rank of the original q block. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Sp4

 theorem right_blocks (A B C D : Block) (h : IsPaperSymplectic (qp A B C D)) :
    A*B.transpose=B*A.transpose ∧ A*D.transpose-B*C.transpose=1 := by
  change qp A B C D*omega4*(qp A B C D).transpose=omega4 at h
  rw [← qp_omega,qp_transpose,qp_mul,qp_mul] at h
  have h00 := congrArg (fun S : Phase => block S 0 0) h
  have h01 := congrArg (fun S : Phase => block S 0 1) h
  simp only [block_qp_00,block_qp_01,mul_zero,zero_mul,mul_one,mul_neg,
    zero_add,add_zero,one_mul] at h00 h01
  constructor
  · apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg,neg_mul,add_comm] using h00
  · simpa only [sub_eq_add_neg,neg_mul,add_comm] using h01

 theorem left_blocks (A B C D : Block) (h : IsPaperSymplectic (qp A B C D)) :
    A.transpose*C=C.transpose*A ∧ A.transpose*D-C.transpose*B=1 := by
  have hl := symplectic_transpose_law (qp A B C D) h
  rw [← qp_omega,qp_transpose,qp_mul,qp_mul] at hl
  have h00 := congrArg (fun S : Phase => block S 0 0) hl
  have h01 := congrArg (fun S : Phase => block S 0 1) hl
  simp only [block_qp_00,block_qp_01,mul_zero,zero_mul,mul_one,mul_neg,
    zero_add,add_zero,one_mul] at h00 h01
  constructor
  · apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg,neg_mul,add_comm] using h00
  · simpa only [sub_eq_add_neg,neg_mul,add_comm] using h01

 theorem top_row_gram_posDef (A B C D : Block)
    (h : A*D.transpose-B*C.transpose=1) : (A*A.transpose+B*B.transpose).PosDef := by
  have hp : (A*A.transpose+B*B.transpose).PosSemidef := by
    simpa using (Matrix.posSemidef_self_mul_conjTranspose A).add
      (Matrix.posSemidef_self_mul_conjTranspose B)
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hp.isHermitian,?_⟩
  intro x hx
  have ht : D*A.transpose-C*B.transpose=1 := by
    have hh := congrArg Matrix.transpose h
    simpa only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.transpose_one] using hh
  have hf : star x ⬝ᵥ (A*A.transpose+B*B.transpose).mulVec x =
      (A.transpose.mulVec x 0)^2+(A.transpose.mulVec x 1)^2+
      (B.transpose.mulVec x 0)^2+(B.transpose.mulVec x 1)^2 := by
    simp only [star_trivial,Matrix.mulVec,Matrix.mul_apply,Matrix.add_apply,
      Matrix.transpose_apply,dotProduct,Fin.sum_univ_two]
    ring
  rw [hf]
  by_contra! hh
  have ha0 : (A.transpose.mulVec x 0)^2=0 := le_antisymm
    (by linarith only [hh,sq_nonneg (A.transpose.mulVec x 1),
      sq_nonneg (B.transpose.mulVec x 0),sq_nonneg (B.transpose.mulVec x 1)]) (sq_nonneg _)
  have ha1 : (A.transpose.mulVec x 1)^2=0 := le_antisymm
    (by linarith only [hh,sq_nonneg (A.transpose.mulVec x 0),
      sq_nonneg (B.transpose.mulVec x 0),sq_nonneg (B.transpose.mulVec x 1)]) (sq_nonneg _)
  have hb0 : (B.transpose.mulVec x 0)^2=0 := le_antisymm
    (by linarith only [hh,sq_nonneg (A.transpose.mulVec x 0),
      sq_nonneg (A.transpose.mulVec x 1),sq_nonneg (B.transpose.mulVec x 1)]) (sq_nonneg _)
  have hb1 : (B.transpose.mulVec x 1)^2=0 := le_antisymm
    (by linarith only [hh,sq_nonneg (A.transpose.mulVec x 0),
      sq_nonneg (A.transpose.mulVec x 1),sq_nonneg (B.transpose.mulVec x 0)]) (sq_nonneg _)
  have ha : A.transpose.mulVec x=0 := by
    funext i
    fin_cases i
    · exact sq_eq_zero_iff.mp ha0
    · exact sq_eq_zero_iff.mp ha1
  have hb : B.transpose.mulVec x=0 := by
    funext i
    fin_cases i
    · exact sq_eq_zero_iff.mp hb0
    · exact sq_eq_zero_iff.mp hb1
  have hi := congrArg (fun M : Block => M.mulVec x) ht
  rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ha,hb,
    Matrix.mulVec_zero,Matrix.mulVec_zero,sub_self,Matrix.one_mulVec] at hi
  exact hx hi.symm

def detCross (A B : Block) : ℝ :=
  A 0 0*B 1 1+B 0 0*A 1 1-A 0 1*B 1 0-B 0 1*A 1 0

 theorem determinant_pencil (A B : Block) (t : ℝ) :
    Matrix.det (A+t • B)=Matrix.det A+t*detCross A B+t^2*Matrix.det B := by
  simp only [Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,detCross]
  ring

 theorem top_row_gram_determinant (A B : Block) (h : A*B.transpose=B*A.transpose) :
    Matrix.det (A*A.transpose+B*B.transpose)=(Matrix.det A-Matrix.det B)^2+(detCross A B)^2 := by
  have hc := congrArg (fun M : Block => M 0 1) h
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two] at hc
  have hz : A 0 0*B 1 0+A 0 1*B 1 1-B 0 0*A 1 0-B 0 1*A 1 1=0 := by linarith
  calc
    _ = (Matrix.det A-Matrix.det B)^2+(detCross A B)^2+
        (A 0 0*B 1 0+A 0 1*B 1 1-B 0 0*A 1 0-B 0 1*A 1 1)^2 := by
      simp only [Matrix.det_fin_two,Matrix.mul_apply,Matrix.transpose_apply,
        Matrix.add_apply,Fin.sum_univ_two,detCross]
      ring
    _ = _ := by rw [hz]; ring

/-- One of these three EXACT charts has an invertible q block. -/
 theorem three_chart_exists (A B C D : Block) (h : IsPaperSymplectic (qp A B C D)) :
    ∃ t : ℝ, (t=0 ∨ t=1 ∨ t = -1) ∧ Matrix.det (A+t • B) ≠ 0 := by
  by_cases h0 : Matrix.det A ≠ 0
  · exact ⟨0,Or.inl rfl,by simpa using h0⟩
  by_cases h1 : Matrix.det (A+(1 : ℝ) • B) ≠ 0
  · exact ⟨1,Or.inr (Or.inl rfl),h1⟩
  refine ⟨-1,Or.inr (Or.inr rfl),?_⟩
  intro hm
  obtain ⟨hc,hi⟩ := right_blocks A B C D h
  have hg := (top_row_gram_posDef A B C D hi).det_pos
  rw [top_row_gram_determinant A B hc] at hg
  have hzero : Matrix.det A=0 := not_ne_iff.mp h0
  have hone : Matrix.det (A+(1 : ℝ) • B)=0 := not_ne_iff.mp h1
  rw [determinant_pencil] at hone hm
  norm_num [hzero] at hone hm
  have hd : Matrix.det B=0 := by linarith
  have hx : detCross A B=0 := by linarith
  rw [hzero,hd,hx] at hg
  norm_num at hg

/-- Same original interleaved S and original symplecticity, all ranks included. -/
 theorem original_three_chart (S : Phase) (h : IsPaperSymplectic S) :
    ∃ t : ℝ, (t=0 ∨ t=1 ∨ t = -1) ∧
      Matrix.det (block S 0 0+t • block S 0 1) ≠ 0 := by
  exact three_chart_exists (block S 0 0) (block S 0 1) (block S 1 0) (block S 1 1)
    (by rw [qp_blocks]; exact h)

end Inflation.Sp4

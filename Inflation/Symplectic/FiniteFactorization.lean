import Inflation.Symplectic.ThreeChart

/-! Exact finite lower/diagonal/upper word after an exhaustively selected chart.
All blocks are grouped q/p blocks of the original interleaved matrix. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Sp4

def lower (H : Block) : Phase := qp 1 0 H 1
def upper (H : Block) : Phase := qp 1 H 0 1
def linearLift (A : Block) : Phase := qp A 0 0 A⁻¹.transpose

 theorem lower_symplectic (H : Block) (hH : H.transpose=H) : IsPaperSymplectic (lower H) := by
  unfold IsPaperSymplectic lower
  rw [← qp_omega,qp_transpose,qp_mul,qp_mul]
  simp [hH]

 theorem lower_add (H K : Block) : lower H*lower K=lower (H+K) := by
  unfold lower
  rw [qp_mul]
  simp

@[simp] theorem lower_zero : lower 0=(1 : Phase) := qp_one

 theorem lower_inverse (H : Block) : lower H*lower (-H)=1 := by
  rw [lower_add,add_neg_cancel,lower_zero]

 theorem linear_lift_mul (A B : Block) : linearLift (A*B)=linearLift A*linearLift B := by
  unfold linearLift
  rw [Matrix.mul_inv_rev,Matrix.transpose_mul,qp_mul]
  simp

 theorem inverse_relations (A : Block) (hA : Matrix.det A ≠ 0) :
    A*A⁻¹=1 ∧ A⁻¹*A=1 ∧ A.transpose*A⁻¹.transpose=1 ∧ A⁻¹.transpose*A.transpose=1 := by
  have h1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  have h2 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  refine ⟨h1,h2,?_,?_⟩
  · have ht := congrArg Matrix.transpose h2
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using ht
  · have ht := congrArg Matrix.transpose h1
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using ht

 theorem upper_ratio_symmetric (A B : Block) (hA : Matrix.det A ≠ 0)
    (h : A*B.transpose=B*A.transpose) : (A⁻¹*B).transpose=A⁻¹*B := by
  obtain ⟨h1,h2,h3,h4⟩ := inverse_relations A hA
  rw [Matrix.transpose_mul]
  calc
    B.transpose*A⁻¹.transpose = A⁻¹*(A*B.transpose)*A⁻¹.transpose := by
      rw [← mul_assoc A⁻¹ A B.transpose,h2,one_mul]
    _ = A⁻¹*(B*A.transpose)*A⁻¹.transpose := by rw [h]
    _ = A⁻¹*B := by rw [← mul_assoc A⁻¹ B A.transpose,mul_assoc (A⁻¹*B),h3,mul_one]

 theorem lower_ratio_symmetric (A C : Block) (hA : Matrix.det A ≠ 0)
    (h : A.transpose*C=C.transpose*A) : (C*A⁻¹).transpose=C*A⁻¹ := by
  obtain ⟨h1,h2,h3,h4⟩ := inverse_relations A hA
  rw [Matrix.transpose_mul]
  calc
    A⁻¹.transpose*C.transpose = A⁻¹.transpose*(C.transpose*A)*A⁻¹ := by
      rw [mul_assoc A⁻¹.transpose (C.transpose*A) A⁻¹, mul_assoc C.transpose A A⁻¹,h1,mul_one]
    _ = A⁻¹.transpose*(A.transpose*C)*A⁻¹ := by rw [← h]
    _ = C*A⁻¹ := by rw [← mul_assoc A⁻¹.transpose A.transpose C,h4,one_mul]

 theorem lower_right_reconstruction (A B C D : Block) (hA : Matrix.det A ≠ 0)
    (h : IsPaperSymplectic (qp A B C D)) : D=C*(A⁻¹*B)+A⁻¹.transpose := by
  obtain ⟨hab,had⟩ := right_blocks A B C D h
  have hQ := upper_ratio_symmetric A B hA hab
  obtain ⟨h1,h2,h3,h4⟩ := inverse_relations A hA
  have ht : D*A.transpose-C*B.transpose=1 := by
    have he := congrArg Matrix.transpose had
    simpa only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.transpose_one] using he
  have he := congrArg (fun M : Block => M*A⁻¹.transpose) ht
  rw [sub_mul,mul_assoc D A.transpose,h3,mul_one,one_mul,
    mul_assoc C B.transpose,← Matrix.transpose_mul,hQ] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

 theorem invertible_chart_factorization (A B C D : Block) (hA : Matrix.det A ≠ 0)
    (h : IsPaperSymplectic (qp A B C D)) :
    (C*A⁻¹).transpose=C*A⁻¹ ∧ (A⁻¹*B).transpose=A⁻¹*B ∧
      qp A B C D=lower (C*A⁻¹)*linearLift A*upper (A⁻¹*B) := by
  have hP := lower_ratio_symmetric A C hA (left_blocks A B C D h).1
  have hQ := upper_ratio_symmetric A B hA (right_blocks A B C D h).1
  refine ⟨hP,hQ,?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := inverse_relations A hA
  have hAB : A*(A⁻¹*B)=B := by rw [← mul_assoc,h1,one_mul]
  have hCA : C*A⁻¹*A=C := by rw [mul_assoc,h2,mul_one]
  have hD := lower_right_reconstruction A B C D hA h
  unfold lower linearLift upper
  rw [qp_mul,qp_mul]
  simp only [one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero,hAB,hCA]
  rw [← hD]

 theorem right_scalar_shear (A B C D : Block) (t : ℝ) :
    qp A B C D*lower (t • (1 : Block))=qp (A+t • B) B (C+t • D) D := by
  unfold lower
  rw [qp_mul]
  simp

/-- Four explicit factors, a proved admissible chart, and both proved symmetries. -/
 theorem original_finite_factorization (S : Phase) (hS : IsPaperSymplectic S) :
    ∃ (t : ℝ) (A P Q : Block),
      (t=0 ∨ t=1 ∨ t = -1) ∧ Matrix.det A ≠ 0 ∧ P.transpose=P ∧ Q.transpose=Q ∧
      S=lower P*linearLift A*upper Q*lower (-t • (1 : Block)) := by
  obtain ⟨t,ht,hA⟩ := original_three_chart S hS
  let A := block S 0 0+t • block S 0 1
  let B := block S 0 1
  let C := block S 1 0+t • block S 1 1
  let D := block S 1 1
  have he : S*lower (t • (1 : Block))=qp A B C D := by
    conv_lhs => lhs; rw [← qp_blocks S]
    exact right_scalar_shear _ _ _ _ t
  have hc : IsPaperSymplectic (qp A B C D) := by
    rw [← he]
    exact symplectic_mul S _ hS (lower_symplectic _ (by simp))
  obtain ⟨hp,hq,hf⟩ := invertible_chart_factorization A B C D hA hc
  refine ⟨t,A,C*A⁻¹,A⁻¹*B,ht,hA,hp,hq,?_⟩
  calc
    S = S*lower (t • (1 : Block))*lower (-t • (1 : Block)) := by
      rw [mul_assoc,neg_smul,lower_inverse,mul_one]
    _ = _ := by rw [he,hf]

end Inflation.Sp4

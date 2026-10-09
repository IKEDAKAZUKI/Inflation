import Inflation.Symplectic.GLTwoWord
import Inflation.Bosonic.CrossShearImplementation

/-! Finite actual Hilbert-unitary words for the grouped shear and GL(2) factors.
Every existence witness is assembled from the original implemented gates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Inflation.Bosonic
open Inflation.Sp4

 def HasActualWord (S : JointPhaseMatrix) : Prop :=
  ∃ U : JointFockUnitary, ImplementsJoint U S

 theorem actual_word_mul (S T : JointPhaseMatrix) (hS : HasActualWord S) (hT : HasActualWord T) :
    HasActualWord (S*T) := by
  obtain ⟨U,hU⟩ := hS
  obtain ⟨V,hV⟩ := hT
  exact ⟨V.trans U,implements_joint_comp U V S T hU hV⟩

 theorem actual_word_inverse (S T : JointPhaseMatrix) (hS : HasActualWord S) (hTS : T*S=1) :
    HasActualWord T := by
  obtain ⟨U,hU⟩ := hS
  exact ⟨U.symm,implements_joint_inverse U S T hU hTS⟩

 theorem actual_word_one : HasActualWord 1 := ⟨_,implements_joint_identity⟩

 def localPhaseMatrix (s : Fin 2) (M : OnePhaseMatrix) : JointPhaseMatrix := fun i j =>
  if i.1=j.1 then (if i.1=s then M i.2 j.2 else if i.2=j.2 then 1 else 0) else 0

 theorem local_first_matrix (M : OnePhaseMatrix) : localPhaseMatrix 0 M=firstModeMatrix M := rfl

 theorem local_second_factorization (M : OnePhaseMatrix) :
    localPhaseMatrix 1 M=passiveMixMatrix 0 1*firstModeMatrix M*passiveMixMatrix 0 (-1) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [localPhaseMatrix,firstModeMatrix,passiveMixMatrix,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

 theorem actual_local_word (s : Fin 2) (M : OnePhaseMatrix) (hM : Matrix.det M=1) :
    HasActualWord (localPhaseMatrix s M) := by
  have hf : HasActualWord (firstModeMatrix M) :=
    ⟨referenceUnitary (symplecticOneUnitary M hM) ℕ,
      reference_unitary_joint_law _ M (symplectic_one_implements M hM)⟩
  fin_cases s
  · exact hf
  · change HasActualWord (localPhaseMatrix 1 M)
    rw [local_second_factorization]
    exact actual_word_mul _ _
      (actual_word_mul _ _ ⟨_,implements_joint_passive_mix 0 1 (by norm_num)⟩ hf)
      ⟨_,implements_joint_passive_mix 0 (-1) (by norm_num)⟩

 theorem actual_cross_word (r : ℝ) : HasActualWord (crossShearMatrix r) :=
  ⟨crossShearUnitary r,cross_shear_implements r⟩

 theorem lower_gate_factorization (H : Block) (hH : H.transpose=H) :
    lower H = localPhaseMatrix 0 (momentumShearMatrix (H 0 0))*
      localPhaseMatrix 1 (momentumShearMatrix (H 1 1))*crossShearMatrix (-H 0 1) := by
  have ho : H 1 0=H 0 1 := congrArg (fun M : Block => M 0 1) hH
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [lower,qp,localPhaseMatrix,momentumShearMatrix,crossShearMatrix,
      Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,ho]

 theorem actual_lower_word (H : Block) (hH : H.transpose=H) : HasActualWord (lower H) := by
  rw [lower_gate_factorization H hH]
  exact actual_word_mul _ _
    (actual_word_mul _ _ (actual_local_word 0 _ (momentum_shear_det _))
      (actual_local_word 1 _ (momentum_shear_det _))) (actual_cross_word _)

 theorem omega_local_factorization :
    omega4=localPhaseMatrix 0 Mat2.omega*localPhaseMatrix 1 Mat2.omega := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [omega4,Mat2.omega,localPhaseMatrix,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

 theorem local_omega_det : Matrix.det Mat2.omega=1 := by norm_num [Mat2.omega,Matrix.det_fin_two]
 theorem local_negative_omega_det : Matrix.det (-Mat2.omega)=1 := by
  norm_num [Mat2.omega,Matrix.det_fin_two]

 theorem actual_omega_word : HasActualWord omega4 := by
  rw [omega_local_factorization]
  exact actual_word_mul _ _ (actual_local_word 0 _ local_omega_det)
    (actual_local_word 1 _ local_omega_det)

 theorem actual_negative_omega_word : HasActualWord (-omega4) :=
  actual_word_inverse _ _ actual_omega_word (by rw [neg_mul,omega_square,neg_neg])

 theorem upper_gate_factorization (H : Block) : upper H=omega4*lower (-H)*(-omega4) := by
  rw [← qp_omega,lower,qp_neg,qp_mul,qp_mul]
  simp [upper]

 theorem actual_upper_word (H : Block) (hH : H.transpose=H) : HasActualWord (upper H) := by
  rw [upper_gate_factorization]
  exact actual_word_mul _ _
    (actual_word_mul _ _ actual_omega_word (actual_lower_word (-H) (by simp [hH])))
    actual_negative_omega_word

 theorem e12_gate_factorization (t : ℝ) :
    linearLift (e12 t)=localPhaseMatrix 0 Mat2.omega*crossShearMatrix (-t)*
      localPhaseMatrix 0 (-Mat2.omega) := by
  rw [linearLift,e12_inv]
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [qp,e12,localPhaseMatrix,Mat2.omega,crossShearMatrix,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

 theorem e21_gate_factorization (t : ℝ) :
    linearLift (e21 t)=localPhaseMatrix 1 Mat2.omega*crossShearMatrix (-t)*
      localPhaseMatrix 1 (-Mat2.omega) := by
  rw [linearLift,e21_inv]
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [qp,e21,localPhaseMatrix,Mat2.omega,crossShearMatrix,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

 theorem actual_e12_word (t : ℝ) : HasActualWord (linearLift (e12 t)) := by
  rw [e12_gate_factorization]
  exact actual_word_mul _ _
    (actual_word_mul _ _ (actual_local_word 0 _ local_omega_det) (actual_cross_word (-t)))
    (actual_local_word 0 _ local_negative_omega_det)

 theorem actual_e21_word (t : ℝ) : HasActualWord (linearLift (e21 t)) := by
  rw [e21_gate_factorization]
  exact actual_word_mul _ _
    (actual_word_mul _ _ (actual_local_word 1 _ local_omega_det) (actual_cross_word (-t)))
    (actual_local_word 1 _ local_negative_omega_det)

 theorem diagonal_gate_factorization (a d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    linearLift (diag2 a d)=localPhaseMatrix 0 (diag2 a a⁻¹)*localPhaseMatrix 1 (diag2 d d⁻¹) := by
  rw [linearLift,diag2_inv a d ha hd]
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [qp,diag2,localPhaseMatrix,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

 theorem actual_diagonal_word (a d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    HasActualWord (linearLift (diag2 a d)) := by
  rw [diagonal_gate_factorization a d ha hd]
  exact actual_word_mul _ _
    (actual_local_word 0 _ (by simp [diag2,Matrix.det_fin_two,ha]))
    (actual_local_word 1 _ (by simp [diag2,Matrix.det_fin_two,hd]))

 theorem row_swap_gate_factorization : linearLift (-rowSwap)=passiveMixMatrix 0 (-1) := by
  rw [linearLift,row_swap_neg_inv]
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [qp,rowSwap,passiveMixMatrix]

 theorem actual_pivot_linear_word (A : Block) (hd : Matrix.det A ≠ 0) (ha : A 0 0 ≠ 0) :
    HasActualWord (linearLift A) := by
  rw [pivot_factorization A ha,linear_lift_mul,linear_lift_mul]
  exact actual_word_mul _ _
    (actual_word_mul _ _ (actual_e21_word _) (actual_diagonal_word _ _ ha (div_ne_zero hd ha)))
    (actual_e12_word _)

/-- Every invertible real q block, including negative determinant and zero pivot. -/
 theorem actual_linear_word (A : Block) (hd : Matrix.det A ≠ 0) : HasActualWord (linearLift A) := by
  by_cases ha : A 0 0=0
  · have hp := actual_pivot_linear_word (rowSwap*A) (swapped_det_nonzero A hd)
      (swapped_pivot_nonzero A hd ha)
    have hs : HasActualWord (linearLift (-rowSwap)) := by
      rw [row_swap_gate_factorization]
      exact ⟨_,implements_joint_passive_mix 0 (-1) (by norm_num)⟩
    have hw := actual_word_mul _ _ hs hp
    rw [← linear_lift_mul,swap_restore] at hw
    exact hw
  · exact actual_pivot_linear_word A hd ha

end Inflation.Bosonic

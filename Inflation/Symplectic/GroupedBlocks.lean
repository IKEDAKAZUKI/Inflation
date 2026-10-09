import Inflation.Symplectic.Omega
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Grouped q/p blocks of the original interleaved two-mode phase space.
This is a coordinate reindexing, and never an extra physical gate. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Sp4

abbrev Block := Matrix (Fin 2) (Fin 2) ℝ
abbrev Phase := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ

def grouped (S : Phase) : Phase := fun i j => S (i.2,i.1) (j.2,j.1)

def qp (A B C D : Block) : Phase := fun i j =>
  if i.2=0 then (if j.2=0 then A i.1 j.1 else B i.1 j.1)
  else (if j.2=0 then C i.1 j.1 else D i.1 j.1)

def block (S : Phase) (a b : Fin 2) : Block := fun i j => S (i,a) (j,b)

@[simp] theorem grouped_involution (S : Phase) : grouped (grouped S)=S := rfl

theorem grouped_mul (S T : Phase) : grouped (S*T)=grouped S*grouped T := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [grouped,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

@[simp] theorem grouped_transpose (S : Phase) : grouped S.transpose=(grouped S).transpose := rfl

theorem grouped_omega : grouped omega4=fun i j =>
    if i.1=j.1 then 0 else if i.1=0 then (1 : Block) i.2 j.2 else -(1 : Block) i.2 j.2 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [grouped,omega4,Mat2.omega]

@[simp] theorem block_qp_00 (A B C D : Block) : block (qp A B C D) 0 0=A := by ext i j; simp [block,qp]
@[simp] theorem block_qp_01 (A B C D : Block) : block (qp A B C D) 0 1=B := by ext i j; simp [block,qp]
@[simp] theorem block_qp_10 (A B C D : Block) : block (qp A B C D) 1 0=C := by ext i j; simp [block,qp]
@[simp] theorem block_qp_11 (A B C D : Block) : block (qp A B C D) 1 1=D := by ext i j; simp [block,qp]

theorem qp_blocks (S : Phase) : qp (block S 0 0) (block S 0 1) (block S 1 0) (block S 1 1)=S := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;> simp [block,qp]

@[simp] theorem qp_one : qp 1 0 0 1=(1 : Phase) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;> simp [qp,Matrix.one_apply,Prod.mk.injEq]

@[simp] theorem qp_omega : qp 0 1 (-1) 0=omega4 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;> simp [qp,omega4,Mat2.omega,Matrix.one_apply] <;> split_ifs <;> norm_num

theorem qp_mul (A B C D E F G H : Block) :
    qp A B C D * qp E F G H = qp (A*E+B*G) (A*F+B*H) (C*E+D*G) (C*F+D*H) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [qp,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

@[simp] theorem qp_transpose (A B C D : Block) :
    (qp A B C D).transpose=qp A.transpose C.transpose B.transpose D.transpose := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;> simp [qp]

theorem qp_neg (A B C D : Block) : -qp A B C D=qp (-A) (-B) (-C) (-D) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;> simp [qp]

theorem omega_square : omega4*omega4=-(1 : Phase) := by
  rw [← qp_omega,qp_mul]
  simp only [zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one]
  rw [← qp_one,qp_neg]
  simp

theorem omega_transpose : omega4.transpose=-omega4 := by
  rw [← qp_omega,qp_transpose,qp_neg]
  simp

theorem symplectic_right_inverse (S : Phase) (h : IsPaperSymplectic S) :
    S*(-omega4*S.transpose*omega4)=1 := by
  change S*omega4*S.transpose=omega4 at h
  calc
    S*(-omega4*S.transpose*omega4) = -(S*omega4*S.transpose)*omega4 := by noncomm_ring
    _ = -omega4*omega4 := by rw [h]
    _ = 1 := by rw [neg_mul,omega_square,neg_neg]

theorem symplectic_transpose_law (S : Phase) (h : IsPaperSymplectic S) :
    S.transpose*omega4*S=omega4 := by
  have hi := (mul_eq_one_comm).mp (symplectic_right_inverse S h)
  have he := congrArg (fun T : Phase => omega4*T) hi
  have hk : omega4*(-omega4*S.transpose*omega4*S)=S.transpose*omega4*S := by
    calc
      _ = -(omega4*omega4)*S.transpose*omega4*S := by noncomm_ring
      _ = _ := by rw [omega_square,neg_neg,one_mul]
  rw [hk,mul_one] at he
  exact he

theorem symplectic_mul (S T : Phase) (hS : IsPaperSymplectic S) (hT : IsPaperSymplectic T) :
    IsPaperSymplectic (S*T) := by
  unfold IsPaperSymplectic at *
  rw [Matrix.transpose_mul]
  calc
    _ = S*(T*omega4*T.transpose)*S.transpose := by noncomm_ring
    _ = omega4 := by rw [hT,hS]

end Inflation.Sp4

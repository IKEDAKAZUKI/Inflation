import Inflation.Modulation.LateResidue
import Inflation.Modulation.RowInvariant

/-! The exact center/stable splitting of the source late residue. The
normalization is obtained from the original parameters at every positive M². -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features
open scoped Matrix.Norms.L2Operator

def lateLeft (r m : ℝ) : Row4 := fun i =>
  (![1,m^2/(3*physicalMassSq r m),-3*r/physicalMassSq r m,-r/physicalMassSq r m]) (phaseIndex i)

def lateCenter (r m : ℝ) : Mat4 := fun i j => if i=q then lateLeft r m j else 0

def lateStable (r m : ℝ) : Mat4 := 1-lateCenter r m

@[simp] theorem lateLeft_curvature (r m : ℝ) : lateLeft r m q=1 := by
  simp [lateLeft,phaseIndex,q]

/-- The manuscript's explicit left zero-eigenvector. -/
theorem lateLeft_residue_zero (r m : ℝ) (hr : r ≠ 0) :
    Matrix.vecMul (lateLeft r m) (lateResidue r m)=0 := by
  have hM : physicalMassSq r m ≠ 0 := (physicalMassSq_pos r m hr).ne'
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMul,dotProduct,lateLeft,lateResidue,phaseIndex,
      Fintype.sum_prod_type,Fin.sum_univ_two]
  all_goals field_simp
  all_goals try simp only [physicalMassSq]
  all_goals ring

/-- P0 is a genuine projection with range the original curvature field axis. -/
theorem lateCenter_idempotent (r m : ℝ) :
    lateCenter r m*lateCenter r m=lateCenter r m := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [lateCenter,lateLeft,phaseIndex,q,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

theorem residue_mul_lateCenter (r m : ℝ) :
    lateResidue r m*lateCenter r m=0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [lateResidue,lateCenter,phaseIndex,q,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

theorem lateCenter_mul_residue (r m : ℝ) (hr : r ≠ 0) :
    lateCenter r m*lateResidue r m=0 := by
  ext i j
  by_cases hi : i=q
  · subst i
    have h := congrFun (lateLeft_residue_zero r m hr) j
    simpa only [lateCenter,Matrix.mul_apply,ite_true,Matrix.vecMul,dotProduct,Pi.zero_apply,Matrix.zero_apply] using h
  · simp [lateCenter,Matrix.mul_apply,hi]

theorem lateStable_idempotent (r m : ℝ) :
    lateStable r m*lateStable r m=lateStable r m := by
  unfold lateStable
  calc
    _ = 1-lateCenter r m-lateCenter r m+lateCenter r m*lateCenter r m := by noncomm_ring
    _ = _ := by rw [lateCenter_idempotent]; abel

theorem late_spectral_splitting (r m : ℝ) (hr : r ≠ 0) :
    lateCenter r m+lateStable r m=1 ∧
    lateCenter r m*lateStable r m=0 ∧
    lateStable r m*lateCenter r m=0 ∧
    lateResidue r m*lateStable r m=lateResidue r m ∧
    lateStable r m*lateResidue r m=lateResidue r m := by
  unfold lateStable
  simp [mul_sub,sub_mul,lateCenter_idempotent,residue_mul_lateCenter,
    lateCenter_mul_residue r m hr]

/-- The center functional is nonzero throughout the full source domain. -/
theorem lateLeft_ne_zero (r m : ℝ) : lateLeft r m ≠ 0 := by
  intro h
  have he := congrFun h q
  simp at he

/-- Restriction to the stable component reduces to one scalar decay mode
and the original two-dimensional damped entropy oscillator. -/
theorem late_stable_coordinates (r m : ℝ) (z : Row4) :
    (lateResidue r m).mulVec z (0,1)=3*z (0,1) ∧
    (lateResidue r m).mulVec z (1,0)= -z (1,1) ∧
    (lateResidue r m).mulVec z (1,1)=
      -r*z (0,1)+physicalMassSq r m*z (1,0)+3*z (1,1) := by
  simp [Matrix.mulVec,dotProduct,lateResidue,phaseIndex,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

end Inflation.Modulation

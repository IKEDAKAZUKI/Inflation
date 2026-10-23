import Inflation.Symplectic.Omega

/-! Exact localized curvature kick in Cosmology.pdf, equations (60)-(65).
The full correlated covariance and the same subsequent propagator are retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Inflation.Features

abbrev q : Phase := (0,0)
abbrev p : Phase := (0,1)

def kickGenerator : Mat4 := fun i j => if i=p ∧ j=q then 1 else 0

def kick (g : ℝ) : Mat4 := 1-g • kickGenerator

theorem kick_generator_square : kickGenerator*kickGenerator=0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [kickGenerator,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem kick_symplectic (g : ℝ) : IsPaperSymplectic (kick g) := by
  unfold IsPaperSymplectic
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [kick,kickGenerator,omega4,Mat2.omega,Matrix.mul_apply,
      Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

theorem kick_inverse (g : ℝ) : kick g*kick (-g)=1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [kick,kickGenerator,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

/-- Change of the full propagated covariance in equation (61). -/
def covarianceChange (S V : Mat4) (g : ℝ) : Mat4 :=
  S*(kick g*V*(kick g).transpose-V)*S.transpose

theorem equation61 (S V : Mat4) (g : ℝ) :
    (S*kick g)*V*(S*kick g).transpose-S*V*S.transpose=covarianceChange S V g := by
  unfold covarianceChange
  rw [Matrix.transpose_mul]
  noncomm_ring

/-- Coefficients from equation (63), including curvature-entropy correlations. -/
def responseA (S : Mat4) : ℝ := S q p
def responseB (S V : Mat4) : ℝ := (S*V) q q
def featureVariance (V : Mat4) : ℝ := V q q

theorem equation63 (S V : Mat4) :
    responseA S=S (0,0) (0,1) ∧
    responseB S V=∑ i : Phase,S (0,0) i*V i (0,0) ∧
    featureVariance V=V (0,0) (0,0) := by
  exact ⟨rfl,rfl,rfl⟩

/-- Equation (62) holds for every real g and every symmetric full covariance. -/
theorem equation62 (S V : Mat4) (hV : V.transpose=V) (g : ℝ) :
    covarianceChange S V g q q=
      -2*g*responseA S*responseB S V+g^2*(responseA S)^2*featureVariance V := by
  have h01 : V (0,0) (0,1)=V (0,1) (0,0) := congrFun (congrFun hV (0,1)) (0,0)
  have h02 : V (0,0) (1,0)=V (1,0) (0,0) := congrFun (congrFun hV (1,0)) (0,0)
  have h03 : V (0,0) (1,1)=V (1,1) (0,0) := congrFun (congrFun hV (1,1)) (0,0)
  simp [covarianceChange,kick,kickGenerator,responseA,responseB,featureVariance,
    Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two,h01,h02,h03]
  ring

theorem equation65 (S E : Mat4) :
    responseB S ((1/2:ℝ) • (1:Mat4)+E)=S q q/2+responseB S E ∧
      featureVariance ((1/2:ℝ) • (1:Mat4)+E)=1/2+featureVariance E := by
  constructor
  · simp [responseB,Matrix.mul_add,Matrix.mul_smul]
    ring
  · simp [featureVariance]

/-- Applies to the exact BD trajectory while retaining its same full covariance. -/
theorem transported_state_change (S V Vlate : Mat4) (htransport : S*V*S.transpose=Vlate)
    (g : ℝ) : (S*kick g)*V*(S*kick g).transpose-Vlate=covarianceChange S V g := by
  rw [← htransport]
  exact equation61 S V g

theorem cross_covariance_contribution (S V : Mat4) :
    responseB S V=S q (0,0)*V (0,0) q+S q (0,1)*V (0,1) q+
      S q (1,0)*V (1,0) q+S q (1,1)*V (1,1) q := by
  simp [responseB,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

end Inflation.Features

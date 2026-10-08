import Mukanov.FiniteTurn.InitialData
import Mukanov.Gaussian.ConstructedCovariance

/-! Finite algebra in the original (qS,pS,qE,pE) order. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
namespace Mukanov

/-- Exact original e-fold generator in block form. -/
theorem finite_turn_N_generator_entries (alpha r m2 : ℝ) :
    omega4*finiteTurnNHamiltonian alpha r m2=
      blockMat4 (Mat2.ofEntries 1 alpha (-alpha) (-1))
        (Mat2.ofEntries (-r) 0 0 0) (Mat2.ofEntries 0 0 0 r)
        (Mat2.ofEntries 1 alpha (-alpha-m2/alpha) (-1)) := by
  ext ⟨s,i⟩ ⟨t,j⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases j <;>
    simp [finiteTurnNHamiltonian,blockMat4,omega4,Mat2.omega,Mat2.ofEntries,
      Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

def curvatureCorrelationFactor (V : Mat4) : ℝ :=
  V (0,0) (0,1)*V (0,1) (1,0)-V (0,1) (0,1)*V (0,0) (1,0)

theorem finite_turn_covariance_slope_factored (alpha r m2 : ℝ) (V : Mat4)
    (h01 : V (0,1) (0,0)=V (0,0) (0,1))
    (h02 : V (1,0) (0,0)=V (0,0) (1,0))
    (h12 : V (1,0) (0,1)=V (0,1) (1,0)) :
    let G := omega4*finiteTurnNHamiltonian alpha r m2
    let dV := G*V+V*G.transpose
    dV (0,0) (0,0)*V (0,1) (0,1)+V (0,0) (0,0)*dV (0,1) (0,1)-
      (dV (0,0) (0,1)*V (0,1) (0,0)+V (0,0) (0,1)*dV (0,1) (0,0))=
        2*r*curvatureCorrelationFactor V := by
  dsimp only
  rw [finite_turn_N_generator_entries]
  simp [curvatureCorrelationFactor,blockMat4,Mat2.ofEntries,Matrix.mul_apply,
    Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two,h01,h02,h12]
  ring

def responseSlopeFactor (S : Mat4) : ℝ :=
  S (0,1) (0,0)*S (1,0) (0,1)-S (0,1) (0,1)*S (1,0) (0,0)

theorem finite_turn_response_slope_factored (alpha r m2 : ℝ) (S : Mat4) :
    let dS := (omega4*finiteTurnNHamiltonian alpha r m2)*S
    dS (0,0) (0,0)*S (0,1) (0,1)+S (0,0) (0,0)*dS (0,1) (0,1)-
      (dS (0,0) (0,1)*S (0,1) (0,0)+S (0,0) (0,1)*dS (0,1) (0,0))=
        r*responseSlopeFactor S := by
  dsimp only
  rw [finite_turn_N_generator_entries]
  simp [responseSlopeFactor,blockMat4,Mat2.ofEntries,Matrix.mul_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

/-- An oriented minor with explicit row and column indices. -/
def phaseMinor (F : Mat4) (a b i j : Phase) : ℝ := F a i*F b j-F a j*F b i

def wedgePairing (F : Mat4) (a b c d : Phase) : ℝ :=
  phaseMinor F a b (0,0) (0,1)*phaseMinor F c d (0,0) (0,1)+
  phaseMinor F a b (0,0) (1,0)*phaseMinor F c d (0,0) (1,0)+
  phaseMinor F a b (0,0) (1,1)*phaseMinor F c d (0,0) (1,1)+
  phaseMinor F a b (0,1) (1,0)*phaseMinor F c d (0,1) (1,0)+
  phaseMinor F a b (0,1) (1,1)*phaseMinor F c d (0,1) (1,1)+
  phaseMinor F a b (1,0) (1,1)*phaseMinor F c d (1,0) (1,1)

/-- Cauchy--Binet for the actual two-row curvature Gram matrix. -/
theorem curvature_determinant_wedge (F : Mat4) :
    Matrix.det (block11 (symplecticVacuumCovariance F))=
      (1/4:ℝ)*wedgePairing F (0,0) (0,1) (0,0) (0,1) := by
  simp [Matrix.det_fin_two,block11,symplecticVacuumCovariance,
    Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    wedgePairing,phaseMinor]
  ring

/-- The same oriented pairing supplies the purity-sign factor. -/
theorem curvature_correlation_wedge (F : Mat4) :
    curvatureCorrelationFactor (symplecticVacuumCovariance F)=
      (1/4:ℝ)*wedgePairing F (0,0) (0,1) (0,1) (1,0) := by
  simp [curvatureCorrelationFactor,symplecticVacuumCovariance,
    Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    wedgePairing,phaseMinor]
  ring

theorem wedge_self_nonnegative (F : Mat4) (a b : Phase) :
    0 ≤ wedgePairing F a b a b := by
  unfold wedgePairing
  nlinarith [sq_nonneg (phaseMinor F a b (0,0) (0,1)),
    sq_nonneg (phaseMinor F a b (0,0) (1,0)),sq_nonneg (phaseMinor F a b (0,0) (1,1)),
    sq_nonneg (phaseMinor F a b (0,1) (1,0)),sq_nonneg (phaseMinor F a b (0,1) (1,1)),
    sq_nonneg (phaseMinor F a b (1,0) (1,1))]

end Mukanov

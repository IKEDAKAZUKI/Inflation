import Mukanov.Bosonic.FiniteTurnSigns

/-! A rational auxiliary normalization for numerical certificates. Exact
identities recover the original vacuum at x_i=250 and replacement at x=20. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open Set
open scoped Matrix.Norms.L2Operator

theorem finite_turn_N_fundamental_symplectic (p : FiniteTurnParameters) (N : ℝ) :
    IsPaperSymplectic (finiteTurnNFundamental p N) :=
  finite_turn_fundamental_symplectic p (finiteTurnAtEfold p N)

def finiteTurnCertificateFrame (p : FiniteTurnParameters) (N : ℝ) : Mat4 :=
  finiteTurnNFundamental p N*(finiteTurnNFundamental p (-6))⁻¹

theorem finite_turn_certificate_frame_initial (p : FiniteTurnParameters) :
    finiteTurnCertificateFrame p (-6)=1 :=
  paperSymplectic_mul_inv (finite_turn_N_fundamental_symplectic p (-6))

theorem finite_turn_certificate_frame_derivative (p : FiniteTurnParameters) (N : ℝ) :
    HasDerivAt (finiteTurnCertificateFrame p)
      (finiteTurnNGenerator p N*finiteTurnCertificateFrame p N) N := by
  have h := (finite_turn_original_N_ode p N).mul_const ((finiteTurnNFundamental p (-6))⁻¹)
  convert! h using 1 <;> simp only [finiteTurnCertificateFrame,mul_assoc]

theorem finite_turn_certificate_frame_symplectic (p : FiniteTurnParameters) (N : ℝ) :
    IsPaperSymplectic (finiteTurnCertificateFrame p N) := by
  have hS := finite_turn_N_fundamental_symplectic p (-6)
  have hi : IsPaperSymplectic ((finiteTurnNFundamental p (-6))⁻¹) := by
    let A := finiteTurnNFundamental p (-6)
    change A⁻¹*omega4*A⁻¹.transpose=omega4
    calc
      _ = A⁻¹*(A*omega4*A.transpose)*A⁻¹.transpose := by rw [hS]
      _ = (A⁻¹*A)*omega4*(A⁻¹*A).transpose := by rw [Matrix.transpose_mul]; noncomm_ring
      _ = _ := by rw [paperSymplectic_inv_mul hS]; simp
  exact paperSymplectic_mul (finite_turn_N_fundamental_symplectic p N) hi

theorem finite_turn_certificate_frame_two_time (p : FiniteTurnParameters) (a b : ℝ) :
    finiteTurnCertificateFrame p a*(finiteTurnCertificateFrame p b)⁻¹=
      finiteTurnNFundamental p a*(finiteTurnNFundamental p b)⁻¹ := by
  have hbase := finite_turn_N_fundamental_symplectic p (-6)
  have hb := finite_turn_N_fundamental_symplectic p b
  have hi : (finiteTurnCertificateFrame p b)⁻¹=
      finiteTurnNFundamental p (-6)*(finiteTurnNFundamental p b)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    unfold finiteTurnCertificateFrame
    calc
      _ = finiteTurnNFundamental p b*((finiteTurnNFundamental p (-6))⁻¹*
        finiteTurnNFundamental p (-6))*(finiteTurnNFundamental p b)⁻¹ := by noncomm_ring
      _ = 1 := by rw [paperSymplectic_inv_mul hbase,mul_one,paperSymplectic_mul_inv hb]
  rw [hi,finiteTurnCertificateFrame]
  calc
    _ = finiteTurnNFundamental p a*((finiteTurnNFundamental p (-6))⁻¹*
      finiteTurnNFundamental p (-6))*(finiteTurnNFundamental p b)⁻¹ := by noncomm_ring
    _ = _ := by rw [paperSymplectic_inv_mul hbase,mul_one]

theorem finite_turn_certificate_frame_original_reference (p : FiniteTurnParameters) (N : ℝ) :
    finiteTurnCertificateFrame p N*
      (finiteTurnCertificateFrame p (finiteN p.epsilon 250))⁻¹=finiteTurnNFundamental p N := by
  rw [finite_turn_certificate_frame_two_time,finite_turn_original_N_initial]
  simp

theorem finite_turn_certificate_frame_original_replacement (p : FiniteTurnParameters) (N : ℝ) :
    finiteTurnCertificateFrame p N*
      (finiteTurnCertificateFrame p (finiteN p.epsilon 20))⁻¹=
        finiteTurnFlow p (finiteTurnAtEfold p N) := by
  rw [finite_turn_certificate_frame_two_time]
  unfold finiteTurnFlow fundamentalFlow finiteTurnAtEfold finiteTurnReplacement
  rw [finiteTurnNFundamental,finiteTurnNFundamental,finiteX_finiteN p.epsilon_lt_one (by norm_num)]

/-- Explicit scalar functions of the unchanged original e-fold generator. -/
theorem original_finite_turn_generator_exponential (N : ℝ) :
    finiteTurnNGenerator originalFiniteTurn N=
      blockMat4 (Mat2.ofEntries 1 (Real.exp (-(9999/10000:ℝ)*N))
        (-Real.exp (-(9999/10000:ℝ)*N)) (-1))
      (Mat2.ofEntries (-finiteTurnProfile (6/5) (-5/2) (3/2) (3/10) N) 0 0 0)
      (Mat2.ofEntries 0 0 0 (finiteTurnProfile (6/5) (-5/2) (3/2) (3/10) N))
      (Mat2.ofEntries 1 (Real.exp (-(9999/10000:ℝ)*N))
        (-Real.exp (-(9999/10000:ℝ)*N)-
          (1/4+(finiteTurnProfile (6/5) (-5/2) (3/2) (3/10) N)^2)*
          Real.exp ((9999/10000:ℝ)*N)) (-1)) := by
  unfold finiteTurnNGenerator
  rw [finite_turn_N_generator_entries]
  norm_num only [originalFiniteTurn,finiteX,show (1:ℝ)-1/10000=9999/10000 by norm_num,
    show (1/2:ℝ)^2=1/4 by norm_num]
  have ha : (9999/10000:ℝ)*(Real.exp (-(9999/10000:ℝ)*N)/(9999/10000))=
      Real.exp (-(9999/10000:ℝ)*N) := by ring
  rw [ha]
  have hi : (Real.exp (-(9999/10000:ℝ)*N))⁻¹=Real.exp ((9999/10000:ℝ)*N) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  simp only [div_eq_mul_inv]
  simp only [div_eq_mul_inv] at hi
  rw [hi]

end Mukanov.Bosonic

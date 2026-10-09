import Mukanov.Bosonic.PureLossCovariance
import Mukanov.Paper.OperatorSourceBridge
import Mukanov.Gaussian.TMSVOutput

/-! The same noisy source density has the manuscript's explicit X,Y covariance.
This is a moment theorem, not a claim of an all-input Weyl representation. -/
noncomputable section
namespace Mukanov
open Bosonic
open scoped ComplexOrder

def lossGaussianData (eta : ℝ) : OneModeGaussianData where
  X := Real.sqrt eta • (1:Mat2)
  Y := ((1-eta)/2) • (1:Mat2)
  y_symm := by
    change (((1-eta)/2) • (1:Mat2)).transpose=((1-eta)/2) • (1:Mat2)
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

lemma loss_response_block (eta : ℝ) :
    lossJointResponse eta=fromBlocks (lossGaussianData eta).X 0 0 1 := by
  ext ⟨s,b⟩ ⟨t,d⟩
  fin_cases s <;> fin_cases t <;> fin_cases b <;> fin_cases d <;>
    norm_num [lossJointResponse,lossQuadratureScale,lossGaussianData,fromBlocks,Matrix.diagonal_apply]

lemma loss_noise_block (eta : ℝ) :
    lossJointNoise eta=fromBlocks (lossGaussianData eta).Y 0 0 0 := by
  ext ⟨s,b⟩ ⟨t,d⟩
  fin_cases s <;> fin_cases t <;> fin_cases b <;> fin_cases d <;>
    norm_num [lossJointNoise,lossGaussianData,fromBlocks]

lemma loss_covariance_eq_source (eta n : ℝ) :
    lossCovariance eta (tmsvCovariance n)=tmsvOutputCovariance (lossGaussianData eta) n := by
  rw [loss_covariance_matrix,loss_response_block,loss_noise_block]
  rfl

/-- The existing source TMSV is passed through the SAME infinite noisy channel. -/
theorem source_tmsv_actual_loss_covariance (n eta : ℝ) (hn : 0<n)
    (h0 : 0≤eta) (h1 : eta≤1) :
    HasFockCovariance (pureLossDensity eta h0 h1 (sourceTMSV n hn)).operator 0
      (tmsvOutputCovariance (lossGaussianData eta) n) := by
  have h := pure_loss_covariance_action (sourceTMSV n hn)
    (source_tmsv_energy_sum n hn).summable eta h0 h1
    (pure_fock_covariance_is_mixed (source_tmsv_operator_covariance hn))
  have hz : Bosonic.lossMean eta (0 : Phase → ℝ)=0 := by
    funext i
    change lossQuadratureScale eta i*(0:ℝ)=0
    exact mul_zero _
  rw [hz,loss_covariance_eq_source] at h
  exact h

/-- Literal sixteen-entry output, including both eta endpoints. -/
def lossTMSVMatrix (n eta : ℝ) : Mat4 := fun i j=>
  if i.1=j.1 then
    (if i.1=0 then eta*n+1/2 else n+1/2)*(1:Mat2) i.2 j.2
  else Real.sqrt eta*Real.sqrt (n*(n+1))*tmsvZ i.2 j.2

lemma loss_tmsv_matrix_entries (n eta : ℝ) (h0 : 0≤eta) :
    tmsvOutputCovariance (lossGaussianData eta) n=lossTMSVMatrix n eta := by
  rw [← loss_covariance_eq_source]
  have hs : Real.sqrt eta^2=eta := Real.sq_sqrt h0
  ext ⟨s,b⟩ ⟨t,d⟩
  fin_cases s <;> fin_cases t <;> fin_cases b <;> fin_cases d <;>
    norm_num [lossCovariance,lossQuadratureScale,lossJointNoise,tmsvCovariance,
      tmsvV,tmsvC,tmsvZ,Mat2.ofEntries,lossTMSVMatrix] <;> ring_nf <;> simp only [hs] <;> ring

/-- Identify the previously constructed intrinsic covariance by uniqueness. -/
theorem source_tmsv_intrinsic_loss_matrix (n eta : ℝ) (hn : 0<n)
    (h0 : 0≤eta) (h1 : eta≤1)
    (he : HasFiniteFockEnergy (pureLossDensity eta h0 h1 (sourceTMSV n hn)).operator) :
    densityQuadratureMean (pureLossDensity eta h0 h1 (sourceTMSV n hn)) he=0 ∧
    finiteEnergyCovariance (pureLossDensity eta h0 h1 (sourceTMSV n hn)) he=lossTMSVMatrix n eta := by
  have h := source_tmsv_actual_loss_covariance n eta hn h0 h1
  rw [loss_tmsv_matrix_entries n eta h0] at h
  exact mixed_fock_moments_unique
    (finite_energy_density_covariance (pureLossDensity eta h0 h1 (sourceTMSV n hn)) he) h

end Mukanov

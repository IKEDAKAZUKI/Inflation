import Mukanov.Analysis.IntervalMatrix
import Mukanov.FiniteTurn.RationalCellData
import Mukanov.Bosonic.FiniteTurnRationalFrame

/-! Interval operations preserve the exact symplectic inverse, original
reference preparation at x_i=250 and retained entropy marginal at x=20. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open scoped Matrix.Norms.L2Operator

theorem original_symplectic_inverse_formula (M : Mat4) (hM : IsPaperSymplectic M) :
    M⁻¹=-omega4*M.transpose*omega4 := by
  apply Matrix.inv_eq_right_inv
  calc
    _ = -(M*omega4*M.transpose)*omega4 := by noncomm_ring
    _ = 1 := by rw [hM]; simp only [neg_mul,omega4_mul_self,neg_neg]

def MatrixInterval.symplecticInverse (P : MatrixInterval) : MatrixInterval := fun i j =>
  (P (phaseFlip j) (phaseFlip i)).scale ((phaseSign i*phaseSign j:ℤ):ℚ)

theorem symplectic_inverse_entry (M : Mat4) (hM : IsPaperSymplectic M) (i j : Phase) :
    M⁻¹ i j=(phaseSign i*phaseSign j:ℤ)*M (phaseFlip j) (phaseFlip i) := by
  rw [original_symplectic_inverse_formula M hM]
  rcases i with ⟨s,i⟩
  rcases j with ⟨t,j⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases j <;>
    simp [phaseFlip,phaseSign,omega4,Mat2.omega,Matrix.mul_apply,Matrix.transpose_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

theorem MatrixInterval.symplecticInverse_sound {P : MatrixInterval} {M : Mat4}
    (hP : P.Contains M) (hM : IsPaperSymplectic M) : P.symplecticInverse.Contains M⁻¹ := by
  intro i j
  rw [symplectic_inverse_entry M hM]
  have h := DyadicInterval.scale_sound (((phaseSign i*phaseSign j:ℤ):ℚ))
    (hP (phaseFlip j) (phaseFlip i))
  simpa only [MatrixInterval.symplecticInverse,Rat.cast_intCast] using h

def MatrixInterval.responseSlope (bits : ℕ) (P : MatrixInterval) : DyadicInterval :=
  ((P (0,1) (0,0)).rmul bits (P (1,0) (0,1))).sub
    ((P (0,1) (0,1)).rmul bits (P (1,0) (0,0)))

theorem MatrixInterval.responseSlope_sound (bits : ℕ) {P : MatrixInterval} {M : Mat4}
    (hP : P.Contains M) : (P.responseSlope bits).Contains (responseSlopeFactor M) :=
  DyadicInterval.sub_sound
    (DyadicInterval.rmul_sound bits (hP (0,1) (0,0)) (hP (1,0) (0,1)))
    (DyadicInterval.rmul_sound bits (hP (0,1) (0,1)) (hP (1,0) (0,0)))

namespace Bosonic

def certificateReplacementInterval (F L : MatrixInterval) : MatrixInterval :=
  F.mul cellBits L.symplecticInverse

theorem certificate_replacement_interval_sound {F L : MatrixInterval} {N : ℝ}
    (hF : F.Contains (finiteTurnCertificateFrame originalFiniteTurn N))
    (hL : L.Contains (finiteTurnCertificateFrame originalFiniteTurn (finiteN originalFiniteTurn.epsilon 20))) :
    (certificateReplacementInterval F L).Contains
      (finiteTurnFlow originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)) := by
  have h := MatrixInterval.mul_sound cellBits hF
    (MatrixInterval.symplecticInverse_sound hL (finite_turn_certificate_frame_symplectic _ _))
  rw [finite_turn_certificate_frame_original_replacement] at h
  exact h

def certificateReferenceInterval (F I : MatrixInterval) : MatrixInterval :=
  F.mul cellBits I.symplecticInverse

theorem certificate_reference_interval_sound {F I : MatrixInterval} {N : ℝ}
    (hF : F.Contains (finiteTurnCertificateFrame originalFiniteTurn N))
    (hI : I.Contains (finiteTurnCertificateFrame originalFiniteTurn (finiteN originalFiniteTurn.epsilon 250))) :
    (certificateReferenceInterval F I).Contains (finiteTurnNFundamental originalFiniteTurn N) := by
  have h := MatrixInterval.mul_sound cellBits hF
    (MatrixInterval.symplecticInverse_sound hI (finite_turn_certificate_frame_symplectic _ _))
  rw [finite_turn_certificate_frame_original_reference] at h
  exact h

def certificateCovarianceInterval (F : MatrixInterval) : MatrixInterval :=
  (F.mul cellBits F.transpose).scale (1/2)

theorem certificate_covariance_interval_sound {P : MatrixInterval} {F : Mat4}
    (hP : P.Contains F) : (certificateCovarianceInterval P).Contains (symplecticVacuumCovariance F) := by
  have h := MatrixInterval.scale_sound (1/2)
    (MatrixInterval.mul_sound cellBits hP (MatrixInterval.transpose_sound hP))
  simpa only [certificateCovarianceInterval,symplecticVacuumCovariance,Rat.cast_div,
    Rat.cast_one,Rat.cast_ofNat] using h

theorem certificate_response_interval_sound {F L : MatrixInterval} {N : ℝ}
    (hF : F.Contains (finiteTurnCertificateFrame originalFiniteTurn N))
    (hL : L.Contains (finiteTurnCertificateFrame originalFiniteTurn (finiteN originalFiniteTurn.epsilon 20))) :
    ((certificateReplacementInterval F L).blockDet cellBits 0).Contains
      (finiteTurnResponseDet originalFiniteTurn N) := by
  have h := MatrixInterval.blockDet_sound cellBits 0 (certificate_replacement_interval_sound hF hL)
  simpa only [finiteTurnResponseDet,Matrix.det_fin_two,systemBlock] using h

theorem certificate_environment_interval_sound {I L : MatrixInterval}
    (hI : I.Contains (finiteTurnCertificateFrame originalFiniteTurn (finiteN originalFiniteTurn.epsilon 250)))
    (hL : L.Contains (finiteTurnCertificateFrame originalFiniteTurn (finiteN originalFiniteTurn.epsilon 20))) :
    ((certificateCovarianceInterval (certificateReferenceInterval L I)).blockDet cellBits 1).Contains
      (Matrix.det (finiteTurnEnvironmentCovariance originalFiniteTurn)) := by
  have h := MatrixInterval.blockDet_sound cellBits 1
    (certificate_covariance_interval_sound (certificate_reference_interval_sound hL hI))
  have he : finiteTurnNFundamental originalFiniteTurn (finiteN originalFiniteTurn.epsilon 20)=
      finiteTurnFundamental originalFiniteTurn 20 := by
    rw [finiteTurnNFundamental,finiteX_finiteN originalFiniteTurn.epsilon_lt_one (by norm_num)]
  rw [he] at h
  simpa only [finiteTurnEnvironmentCovariance,finiteTurnReferenceCovariance,finiteTurnReplacement,
    Matrix.det_fin_two,block22] using h

end Bosonic
end Mukanov

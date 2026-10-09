import Inflation.Bosonic.QuarterPhase

/-! A word in constructed passive mixing, two-mode squeezing and ancillary
quarter phases implements a squeeze on the first mode and the identity on the
second. All matrices are explicitly typed to use matrix multiplication. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Inflation.Bosonic

def balancedAmplitude : ℝ := Real.sqrt 2 / 2
lemma balanced_amplitude_square : balancedAmplitude^2 = 1/2 := by
  unfold balancedAmplitude
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
lemma balanced_amplitude_normalized : balancedAmplitude^2 + balancedAmplitude^2 = 1 := by
  rw [balanced_amplitude_square]
  norm_num

def balancedMixUnitary := passiveMix balancedAmplitude balancedAmplitude balanced_amplitude_normalized

def pairedSqueezeMatrix (c s : ℝ) : JointPhaseMatrix :=
  Matrix.diagonal (fun i : Fin 2 × Fin 2 => if i.1=i.2 then c+s else c-s)

def hyperbolicPairMatrix (c s : ℝ) : JointPhaseMatrix := fun i j =>
  if i.1=j.1 then (if i.2=j.2 then c else 0)
  else if i.2=j.2 then s*(if i.2=0 then 1 else -1) else 0

lemma balanced_squeezing_matrix (c s : ℝ) :
    passiveMixMatrix balancedAmplitude balancedAmplitude * hyperbolicPairMatrix c s *
      passiveMixMatrix balancedAmplitude (-balancedAmplitude) = pairedSqueezeMatrix c s := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Matrix.mul_apply, passiveMixMatrix, hyperbolicPairMatrix, pairedSqueezeMatrix,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [balanced_amplitude_square] <;> ring

def pairedSqueezeUnitary (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :=
  (balancedMixUnitary.symm.trans (twoModeSqueezing lam h0 h1)).trans balancedMixUnitary

lemma implements_joint_paired_squeeze (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ImplementsJoint (pairedSqueezeUnitary lam h0 h1)
      (pairedSqueezeMatrix (squeezingScale lam) (squeezingScale lam*lam)) := by
  have hB := implements_joint_passive_mix balancedAmplitude balancedAmplitude balanced_amplitude_normalized
  have hi : passiveMixMatrix balancedAmplitude (-balancedAmplitude) *
      passiveMixMatrix balancedAmplitude balancedAmplitude = 1 := by
    simpa using passive_mix_matrix_inverse balancedAmplitude (-balancedAmplitude)
      (by simpa using balanced_amplitude_normalized)
  have hBi := implements_joint_inverse balancedMixUnitary _ _ hB hi
  have hs := implements_joint_squeezing lam h0 h1
  have h := implements_joint_comp balancedMixUnitary
    (balancedMixUnitary.symm.trans (twoModeSqueezing lam h0 h1)) _ _ hB
    (implements_joint_comp (twoModeSqueezing lam h0 h1) balancedMixUnitary.symm _ _ hs hBi)
  rw [← mul_assoc] at h
  change ImplementsJoint (pairedSqueezeUnitary lam h0 h1)
    (passiveMixMatrix balancedAmplitude balancedAmplitude *
      hyperbolicPairMatrix (squeezingScale lam) (squeezingScale lam*lam) *
      passiveMixMatrix balancedAmplitude (-balancedAmplitude)) at h
  rw [balanced_squeezing_matrix] at h
  exact h

def firstDiagonalMatrix (d e : ℝ) : JointPhaseMatrix :=
  Matrix.diagonal (fun i : Fin 2 × Fin 2 => if i.1=0 then (if i.2=0 then d else e) else 1)

lemma paired_squeezing_echo_matrix (c s : ℝ) (h : c^2-s^2=1) :
    pairedSqueezeMatrix c s * ancillaryQuarterMatrix * pairedSqueezeMatrix c s *
      ancillaryQuarterMatrix.transpose = firstDiagonalMatrix ((c+s)^2) ((c-s)^2) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Matrix.mul_apply, pairedSqueezeMatrix, ancillaryQuarterMatrix,
      firstDiagonalMatrix, phaseOmega, Fintype.sum_prod_type, Fin.sum_univ_two] <;> nlinarith

/-- A genuine finite word of already constructed Hilbert unitaries. -/
def squeezingEchoUnitary (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :=
  (((ancillaryQuarterUnitary.symm.trans (pairedSqueezeUnitary lam h0 h1)).trans
    ancillaryQuarterUnitary).trans (pairedSqueezeUnitary lam h0 h1))

lemma implements_joint_squeezing_echo (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ImplementsJoint (squeezingEchoUnitary lam h0 h1)
      (firstDiagonalMatrix ((squeezingScale lam+squeezingScale lam*lam)^2)
        ((squeezingScale lam-squeezingScale lam*lam)^2)) := by
  have hK := implements_joint_paired_squeeze lam h0 h1
  have hP := implements_joint_ancillary_quarter
  have hPi := implements_joint_inverse ancillaryQuarterUnitary _ _ hP ancillary_quarter_matrix_inverse
  have h := implements_joint_comp (pairedSqueezeUnitary lam h0 h1)
    ((ancillaryQuarterUnitary.symm.trans (pairedSqueezeUnitary lam h0 h1)).trans ancillaryQuarterUnitary)
    _ _ hK (implements_joint_comp ancillaryQuarterUnitary
      (ancillaryQuarterUnitary.symm.trans (pairedSqueezeUnitary lam h0 h1))
      _ _ hP (implements_joint_comp (pairedSqueezeUnitary lam h0 h1) ancillaryQuarterUnitary.symm _ _ hK hPi))
  have hc : (squeezingScale lam)^2 * (1-lam^2) = 1 := by
    exact_mod_cast squeezing_scale_identity lam h0 h1
  have hs : (squeezingScale lam)^2 - (squeezingScale lam*lam)^2 = 1 := by nlinarith only [hc]
  simp only [← mul_assoc] at h
  rw [paired_squeezing_echo_matrix _ _ hs] at h
  exact h

end Inflation.Bosonic

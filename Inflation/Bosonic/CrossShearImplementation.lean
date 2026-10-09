import Inflation.Symplectic.Omega
import Inflation.Bosonic.ReferenceUnitary
import Inflation.Bosonic.SymplecticOneMode

/-! Actual two-mode QND shear built from original one-mode shears and passive
mixers. This explicit nonlocal word supplies a singular-noise dilation without
assuming a general symplectic implementer or taking a channel limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Inflation.Bosonic

def momentumShearMatrix (r : ℝ) : OnePhaseMatrix := !![1,0;r,1]
lemma momentum_shear_det (r : ℝ) : Matrix.det (momentumShearMatrix r)=1 := by
  simp [momentumShearMatrix,Matrix.det_fin_two]

def firstShearUnitary (r : ℝ) : JointFockUnitary :=
  referenceUnitary (symplecticOneUnitary (momentumShearMatrix r) (momentum_shear_det r)) ℕ

lemma first_shear_implements (r : ℝ) :
    ImplementsJoint (firstShearUnitary r) (firstModeMatrix (momentumShearMatrix r)) :=
  reference_unitary_joint_law _ _ (symplectic_one_implements _ (momentum_shear_det r))

def shearSwapUnitary : JointFockUnitary := passiveMix 0 1 (by norm_num)

def pairedShearUnitary (r : ℝ) : JointFockUnitary :=
  ((shearSwapUnitary.symm.trans (firstShearUnitary (-r))).trans shearSwapUnitary).trans (firstShearUnitary r)

def pairedShearMatrix (r : ℝ) : JointPhaseMatrix := fun i j =>
  if i.1=j.1 then momentumShearMatrix (if i.1=0 then r else -r) i.2 j.2 else 0

lemma paired_shear_factorization (r : ℝ) :
    firstModeMatrix (momentumShearMatrix r)*passiveMixMatrix 0 1*
      firstModeMatrix (momentumShearMatrix (-r))*passiveMixMatrix 0 (-1)=pairedShearMatrix r := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Matrix.mul_apply,firstModeMatrix,passiveMixMatrix,momentumShearMatrix,pairedShearMatrix,
      Fintype.sum_prod_type,Fin.sum_univ_two]

lemma paired_shear_implements (r : ℝ) : ImplementsJoint (pairedShearUnitary r) (pairedShearMatrix r) := by
  have hP := implements_joint_passive_mix 0 1 (by norm_num)
  have hi : passiveMixMatrix 0 (-1)*passiveMixMatrix 0 1=1 := by
    simpa using passive_mix_matrix_inverse 0 (-1) (by norm_num)
  have hPi := implements_joint_inverse shearSwapUnitary _ _ hP hi
  have hm := implements_joint_comp shearSwapUnitary (shearSwapUnitary.symm.trans (firstShearUnitary (-r)))
    _ _ hP (implements_joint_comp (firstShearUnitary (-r)) shearSwapUnitary.symm _ _ (first_shear_implements (-r)) hPi)
  have hf := implements_joint_comp (firstShearUnitary r)
    ((shearSwapUnitary.symm.trans (firstShearUnitary (-r))).trans shearSwapUnitary) _ _ (first_shear_implements r) hm
  simp only [← mul_assoc] at hf
  rw [paired_shear_factorization] at hf
  exact hf

def crossShearMatrix (r : ℝ) : JointPhaseMatrix := fun i j =>
  if i.1=j.1 then (if i.2=j.2 then 1 else 0)
  else if i.2=1 ∧ j.2=0 then -r else 0

def crossShearUnitary (r : ℝ) : JointFockUnitary :=
  (balancedMixUnitary.symm.trans (pairedShearUnitary r)).trans balancedMixUnitary

lemma cross_shear_factorization (r : ℝ) :
    passiveMixMatrix balancedAmplitude balancedAmplitude*pairedShearMatrix r*
      passiveMixMatrix balancedAmplitude (-balancedAmplitude)=crossShearMatrix r := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Matrix.mul_apply,passiveMixMatrix,pairedShearMatrix,momentumShearMatrix,crossShearMatrix,
      Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    ring_nf <;> simp only [balanced_amplitude_square] <;> ring

/-- Same actual nonlocal two-mode Hilbert unitary on every original vector. -/
theorem cross_shear_implements (r : ℝ) : ImplementsJoint (crossShearUnitary r) (crossShearMatrix r) := by
  have hB := implements_joint_passive_mix balancedAmplitude balancedAmplitude balanced_amplitude_normalized
  have hi : passiveMixMatrix balancedAmplitude (-balancedAmplitude)*passiveMixMatrix balancedAmplitude balancedAmplitude=1 := by
    simpa using passive_mix_matrix_inverse balancedAmplitude (-balancedAmplitude) (by simpa using balanced_amplitude_normalized)
  have hBi := implements_joint_inverse balancedMixUnitary _ _ hB hi
  have h := implements_joint_comp balancedMixUnitary (balancedMixUnitary.symm.trans (pairedShearUnitary r))
    _ _ hB (implements_joint_comp (pairedShearUnitary r) balancedMixUnitary.symm _ _ (paired_shear_implements r) hBi)
  rw [← mul_assoc,cross_shear_factorization] at h
  exact h

lemma cross_shear_inverse_matrix (r : ℝ) : crossShearMatrix (-r)*crossShearMatrix r=1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [crossShearMatrix,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma cross_shear_symplectic (r : ℝ) :
    crossShearMatrix r*Inflation.omega4*(crossShearMatrix r).transpose=Inflation.omega4 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [crossShearMatrix,Inflation.omega4,Mat2.omega,Matrix.mul_apply,Matrix.transpose_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

end Inflation.Bosonic

import Inflation.Bosonic.JointImplementation

/-! The ancillary quarter phase is an actual passive Fock unitary. Its sign
is fixed by the original Weyl convention to implement I plus Omega. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace

def pairQuarterEquiv : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun p := (p.1,-Complex.I*p.2)
  invFun p := (p.1,Complex.I*p.2)
  left_inv p := by ext <;> simp [← mul_assoc]
  right_inv p := by ext <;> simp [← mul_assoc]
  map_add' p q := by ext <;> simp <;> ring
  map_smul' z p := by ext <;> simp <;> ring

lemma pair_quarter_hermitian (p q : ℂ × ℂ) :
    pairHermitian (pairQuarterEquiv p) (pairQuarterEquiv q) = pairHermitian p q := by
  simp only [pairHermitian, pairQuarterEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  ring_nf
  simp [Complex.I_sq]

def ancillaryQuarterUnitary :
    FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ) :=
  passivePairUnitary pairQuarterEquiv pair_quarter_hermitian

def ancillaryQuarterMatrix : JointPhaseMatrix := fun i j =>
  if i.1 = j.1 then
    if i.1 = 0 then (if i.2=j.2 then 1 else 0) else phaseOmega i.2 j.2
  else 0

lemma ancillary_quarter_amplitude (a : JointQuadratureDirection) :
    (jointWeylAmplitude (jointWeylPullback ancillaryQuarterMatrix a) 0,
      jointWeylAmplitude (jointWeylPullback ancillaryQuarterMatrix a) 1) =
      pairQuarterEquiv.symm (jointWeylAmplitude a 0,jointWeylAmplitude a 1) := by
  ext <;> simp [jointWeylAmplitude, jointWeylPullback, ancillaryQuarterMatrix,
    pairQuarterEquiv, weylAmplitude, phaseOmega, Fintype.sum_prod_type,
    Fin.sum_univ_two] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

lemma implements_joint_ancillary_quarter :
    ImplementsJoint ancillaryQuarterUnitary ancillaryQuarterMatrix := by
  intro a x
  have h := passive_pair_displacement pairQuarterEquiv pair_quarter_hermitian
    (pairQuarterEquiv.symm (jointWeylAmplitude a 0,jointWeylAmplitude a 1)) x
  rw [pairQuarterEquiv.apply_symm_apply] at h
  have ha := ancillary_quarter_amplitude a
  have h0 := congrArg Prod.fst ha
  have h1 := congrArg Prod.snd ha
  simp only [Prod.fst, Prod.snd] at h0 h1
  simpa only [jointWeyl, h0, h1, ancillaryQuarterUnitary] using h

lemma ancillary_quarter_matrix_inverse :
    ancillaryQuarterMatrix.transpose * ancillaryQuarterMatrix = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, ancillaryQuarterMatrix, phaseOmega,
      Fintype.sum_prod_type, Fin.sum_univ_two]

end Inflation.Bosonic

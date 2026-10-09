import Mathlib.LinearAlgebra.Matrix.Notation
import Inflation.Bosonic.SqueezingGraph
import Inflation.Bosonic.PassivePair

/-! Bookkeeping for actual joint Hilbert unitaries implementing finite real
matrices, with the original positive-i Weyl convention and multiplication order. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace

abbrev OnePhaseMatrix := Matrix (Fin 2) (Fin 2) ℝ
abbrev JointPhaseMatrix := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ
def phaseOmega : OnePhaseMatrix := !![0,1; -1,0]

def ImplementsJoint (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ)) (S : JointPhaseMatrix) : Prop :=
  ∀ a x, jointWeyl a (U x) = U (jointWeyl (jointWeylPullback S a) x)

lemma joint_pullback_one (a : JointQuadratureDirection) : jointWeylPullback (1 : JointPhaseMatrix) a = a := by
  funext j
  simp [jointWeylPullback, Matrix.one_apply]

lemma joint_pullback_mul (S T : JointPhaseMatrix) (a : JointQuadratureDirection) :
    jointWeylPullback T (jointWeylPullback S a) = jointWeylPullback (S*T) a := by
  funext j
  simp only [jointWeylPullback, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma implements_joint_comp
    (U V : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S T : JointPhaseMatrix) (hU : ImplementsJoint U S) (hV : ImplementsJoint V T) :
    ImplementsJoint (V.trans U) (S*T) := by
  intro a x
  change jointWeyl a (U (V x)) = U (V (jointWeyl (jointWeylPullback (S*T) a) x))
  rw [hU, hV, joint_pullback_mul]

lemma implements_joint_inverse
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S T : JointPhaseMatrix) (hU : ImplementsJoint U S) (hTS : T*S=1) :
    ImplementsJoint U.symm T := by
  intro a x
  apply U.injective
  have h := hU (jointWeylPullback T a) (U.symm x)
  rw [joint_pullback_mul, hTS, joint_pullback_one, U.apply_symm_apply] at h
  simpa only [U.apply_symm_apply] using h.symm

lemma implements_joint_identity :
    ImplementsJoint (LinearIsometryEquiv.refl ℂ (FockSpace (ℕ × ℕ))) 1 := by
  intro a x
  simp [joint_pullback_one]

lemma implements_joint_squeezing (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ImplementsJoint (twoModeSqueezing lam h0 h1) (squeezingSymplectic lam) :=
  squeezing_joint_weyl_law lam h0 h1

def passiveMixMatrix (c s : ℝ) : JointPhaseMatrix := fun i j =>
  if i.2 = j.2 then
    if i.1 = j.1 then c else if i.1 = 0 then s else -s
  else 0

lemma passive_mix_amplitude (c s : ℝ) (a : JointQuadratureDirection) :
    (jointWeylAmplitude (jointWeylPullback (passiveMixMatrix c s) a) 0,
      jointWeylAmplitude (jointWeylPullback (passiveMixMatrix c s) a) 1) =
      pairMix c (-s) (jointWeylAmplitude a 0,jointWeylAmplitude a 1) := by
  ext <;> simp [jointWeylAmplitude, jointWeylPullback, passiveMixMatrix, pairMix,
    weylAmplitude, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

lemma implements_joint_passive_mix (c s : ℝ) (h : c^2+s^2=1) :
    ImplementsJoint (passiveMix c s h) (passiveMixMatrix c s) := by
  intro a x
  let p := (jointWeylAmplitude a 0,jointWeylAmplitude a 1)
  have hf := passive_pair_displacement (pairMixEquiv c s h) (pair_mix_hermitian c s h)
    ((pairMixEquiv c s h).symm p) x
  rw [(pairMixEquiv c s h).apply_symm_apply] at hf
  have ha := passive_mix_amplitude c s a
  have h0 := congrArg Prod.fst ha
  have h1 := congrArg Prod.snd ha
  simp only [Prod.fst, Prod.snd] at h0 h1
  simpa only [jointWeyl, h0, h1, passiveMix, pairMixEquiv,
    LinearEquiv.coe_symm_mk, p] using hf

/-- The original passive matrix has its proved inverse, including both signs. -/
lemma passive_mix_matrix_inverse (c s : ℝ) (h : c^2+s^2=1) :
    (passiveMixMatrix c s : JointPhaseMatrix) * passiveMixMatrix c (-s) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Matrix.mul_apply, passiveMixMatrix, Fintype.sum_prod_type, Fin.sum_univ_two] <;> nlinarith

end Inflation.Bosonic

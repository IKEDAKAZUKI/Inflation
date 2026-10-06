import Mukanov.Bosonic.ChannelMomentLaw
import Mukanov.Bosonic.WeylAffineTransport

/-! Finite directional forms in the original two-mode coordinate convention.
These identities keep every cross moment and distinguish means from centered
covariances. They supply polarization after the actual domains are established. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic

/-- The original real four-dimensional quadratic contraction. -/
def jointQuadraticForm (V : JointPhaseMatrix) (a : JointQuadratureDirection) : ℝ :=
  ∑ i, ∑ j, a i*V i j*a j

def jointRawMatrix (V : JointPhaseMatrix) (d : JointQuadratureDirection) : JointPhaseMatrix :=
  fun i j => V i j+d i*d j

lemma joint_weyl_pullback_smul (K : JointPhaseMatrix) (a : JointQuadratureDirection) (t : ℝ) :
    jointWeylPullback K (t • a) = t • jointWeylPullback K a := by
  funext j
  simp [jointWeylPullback,Finset.mul_sum,mul_assoc]

lemma joint_quadratic_form_smul (V : JointPhaseMatrix) (a : JointQuadratureDirection) (t : ℝ) :
    jointQuadraticForm V (t • a)=t^2*jointQuadraticForm V a := by
  simp only [jointQuadraticForm,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma joint_quadratic_form_add_matrix (V W : JointPhaseMatrix) (a : JointQuadratureDirection) :
    jointQuadraticForm (V+W) a = jointQuadraticForm V a+jointQuadraticForm W a := by
  simp [jointQuadraticForm,mul_add,add_mul,Finset.sum_add_distrib]

lemma joint_quadratic_form_congruence (K V : JointPhaseMatrix) (a : JointQuadratureDirection) :
    jointQuadraticForm (K*V*K.transpose) a = jointQuadraticForm V (jointWeylPullback K a) := by
  simp [jointQuadraticForm,jointWeylPullback,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

lemma joint_pullback_mean (K : JointPhaseMatrix) (a d : JointQuadratureDirection) :
    (∑ i, jointWeylPullback K a i*d i) = ∑ i, a i*(K.mulVec d) i := by
  simp only [jointWeylPullback,Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma joint_raw_matrix_transport (K V N : JointPhaseMatrix) (d : JointQuadratureDirection) :
    jointRawMatrix (K*V*K.transpose+N) (K.mulVec d) = K*jointRawMatrix V d*K.transpose+N := by
  ext i j
  simp [jointRawMatrix,Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

lemma joint_raw_form_transport (K V N : JointPhaseMatrix) (d a : JointQuadratureDirection) :
    jointQuadraticForm (jointRawMatrix (K*V*K.transpose+N) (K.mulVec d)) a =
      jointQuadraticForm (jointRawMatrix V d) (jointWeylPullback K a)+jointQuadraticForm N a := by
  rw [joint_raw_matrix_transport,joint_quadratic_form_add_matrix,joint_quadratic_form_congruence]

lemma joint_quadratic_form_coordinate (V : JointPhaseMatrix) (i : TwoModeQuadratureIndex) :
    jointQuadraticForm V (quadratureDirection i) = V i i := by
  simp [jointQuadraticForm,quadratureDirection]

lemma joint_quadratic_form_coordinate_pair (V : JointPhaseMatrix) (i j : TwoModeQuadratureIndex) :
    jointQuadraticForm V (quadratureDirection i+quadratureDirection j) =
      V i i+V i j+V j i+V j j := by
  simp [jointQuadraticForm,quadratureDirection,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  ring

/-- Real polarization recovers all cross entries from the bounded-direction limits. -/
theorem joint_symmetric_matrix_of_quadratic_form (V W : JointPhaseMatrix)
    (hV : ∀ i j, V i j=V j i) (hW : ∀ i j, W i j=W j i)
    (hq : ∀ a : JointQuadratureDirection, jointQuadraticForm V a=jointQuadraticForm W a) : V=W := by
  have hd (i) : V i i=W i i := by
    simpa only [joint_quadratic_form_coordinate] using hq (quadratureDirection i)
  ext i j
  have hp := hq (quadratureDirection i+quadratureDirection j)
  rw [joint_quadratic_form_coordinate_pair,joint_quadratic_form_coordinate_pair,
    hV j i,hW j i] at hp
  linarith [hd i,hd j]

end Mukanov.Bosonic

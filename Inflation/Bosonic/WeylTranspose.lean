import Inflation.Bosonic.JointCharacteristic
import Inflation.Bosonic.HilbertSchmidtGram

/-! Ordinary transpose of bounded operators in the original number basis.
The reference Weyl transpose keeps position and reverses momentum. No global
bounded partial-transpose map on bipartite trace class is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass

lemma fock_conjugate_add {ι : Type*} (x y : FockSpace ι) :
    fockConjugate (x+y)=fockConjugate x+fockConjugate y := by
  apply lp.ext
  funext i
  simp [fock_conjugate_apply]

lemma fock_conjugate_smul {ι : Type*} (c : ℂ) (x : FockSpace ι) :
    fockConjugate (c • x)=star c • fockConjugate x := by
  apply lp.ext
  funext i
  simp [fock_conjugate_apply]

lemma fock_conjugate_ket {ι : Type*} [DecidableEq ι] (i : ι) :
    fockConjugate (ket i)=ket i := by
  apply lp.ext
  funext j
  simp [fock_conjugate_apply,ket_apply]

/-- Conjugation by the basis real structure gives a genuine bounded complex-linear operator. -/
def conjugatedFockOperator {ι : Type*} (A : FockOperator ι) : FockOperator ι :=
  ({ toFun := fun x => fockConjugate (A (fockConjugate x))
     map_add' := by intro x y; simp [fock_conjugate_add]
     map_smul' := by intro c x; simp [fock_conjugate_smul] } :
    FockSpace ι →ₗ[ℂ] FockSpace ι).mkContinuous ‖A‖ (by
      intro x
      change ‖fockConjugate (A (fockConjugate x))‖ ≤ ‖A‖*‖x‖
      simpa only [fock_conjugate_norm] using A.le_opNorm (fockConjugate x))

lemma conjugated_fock_operator_apply {ι : Type*} (A : FockOperator ι) (x : FockSpace ι) :
    conjugatedFockOperator A x=fockConjugate (A (fockConjugate x)) := rfl

def fockTranspose {ι : Type*} (A : FockOperator ι) : FockOperator ι := conjugatedFockOperator A.adjoint

/-- Literal matrix transposition with respect to the same basis used in the PT predicate. -/
theorem fock_transpose_coordinate {ι : Type*} [DecidableEq ι] (A : FockOperator ι) (i j : ι) :
    fockTranspose A (ket j) i = A (ket i) j := by
  simp only [fockTranspose,conjugated_fock_operator_apply,fock_conjugate_ket,
    fock_conjugate_apply,fock_rectangular_adjoint_entry,star_star]

lemma fock_conjugate_exponential (z : ℂ) :
    fockConjugate (exponentialVector z)=exponentialVector (star z) := by
  apply lp.ext
  funext n
  simp [fock_conjugate_apply,exponentialCoefficient,Complex.star_def]

lemma conjugated_fock_displacement (a : ℂ) :
    conjugatedFockOperator (displacement a)=displacement (star a) := by
  apply fock_operator_ext_exponential
  intro z
  simp only [conjugated_fock_operator_apply,fock_conjugate_exponential,
    displacement_exponential,displacedExponential,fock_conjugate_smul,star_add,star_star]
  congr 1
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ _
  simp [displacementMultiplier,← Complex.exp_conj,Complex.star_def,h2]

lemma original_displacement_adjoint (a : ℂ) : (displacement a).adjoint=displacement (-a) := by
  change (displacementUnitary a : FockOperator ℕ).adjoint = displacement (-a)
  rw [(displacementUnitary a).adjoint_eq_symm]
  rfl

def referenceTransposeParameter (xi : WeylSpace) : WeylSpace :=
  WithLp.toLp 2 ![xi 0,-xi 1]

lemma reference_transpose_amplitude (xi : WeylSpace) :
    weylAmplitude (referenceTransposeParameter xi) = -star (weylAmplitude xi) := by
  apply Complex.ext <;> simp [weylAmplitude,referenceTransposeParameter,Complex.star_def] <;> ring

/-- This is the actual bounded Weyl operator identity, not a covariance relabeling. -/
theorem original_weyl_transpose (xi : WeylSpace) :
    fockTranspose (weyl xi)=weyl (referenceTransposeParameter xi) := by
  simp only [weyl,fockTranspose,original_displacement_adjoint,conjugated_fock_displacement,
    star_neg,reference_transpose_amplitude]

theorem original_weyl_transpose_coefficient (xi : WeylSpace) (i j : ℕ) :
    inner ℂ (ket i) (weyl (referenceTransposeParameter xi) (ket j)) =
      inner ℂ (ket j) (weyl xi (ket i)) := by
  rw [← original_weyl_transpose,ket_inner,ket_inner,fock_transpose_coordinate]

lemma reference_transpose_parameter_involution (xi : WeylSpace) :
    referenceTransposeParameter (referenceTransposeParameter xi)=xi := by
  ext i
  fin_cases i <;> simp [referenceTransposeParameter]

end Inflation.Bosonic

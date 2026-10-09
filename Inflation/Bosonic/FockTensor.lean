import Inflation.Bosonic.FockSlices
import Inflation.Bosonic.PartialTransposeDomain
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Actual Hilbert tensor vectors and conjugation in the fixed reference basis.
All vectors are in l2; no finite-support or finite-reference assumption is used. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma fock_product_square_sum {ι κ : Type*} (x : FockSpace ι) (y : FockSpace κ) :
    HasSum (fun p : ι × κ => ‖x p.1 * y p.2‖^2) ((‖x‖*‖y‖)^2) := by
  have hx := fock_coordinate_square_sum x
  have hy := fock_coordinate_square_sum y
  have h := hx.mul hy (hx.summable.mul_of_nonneg hy.summable
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _))
  simpa only [norm_mul,mul_pow] using h

/-- The tensor vector has the literal product coordinates. -/
def fockProduct {ι κ : Type*} (x : FockSpace ι) (y : FockSpace κ) : FockSpace (ι × κ) :=
  ⟨fun p => x p.1 * y p.2, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (fock_product_square_sum x y).summable)⟩

@[simp] theorem fock_product_apply {ι κ : Type*} (x : FockSpace ι) (y : FockSpace κ)
    (i : ι) (k : κ) : fockProduct x y (i,k)=x i*y k := rfl

@[simp] theorem fock_product_norm {ι κ : Type*} (x : FockSpace ι) (y : FockSpace κ) :
    ‖fockProduct x y‖=‖x‖*‖y‖ := by
  have h := (fock_coordinate_square_sum (fockProduct x y)).unique (fock_product_square_sum x y)
  nlinarith [norm_nonneg (fockProduct x y),mul_nonneg (norm_nonneg x) (norm_nonneg y)]

@[simp] theorem fock_product_smul_left {ι κ : Type*} (z : ℂ) (x : FockSpace ι) (y : FockSpace κ) :
    fockProduct (z • x) y=z • fockProduct x y := by
  apply lp.ext; funext p
  simp only [fockProduct,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_assoc _ _ _

@[simp] theorem fock_product_smul_right {ι κ : Type*} (z : ℂ) (x : FockSpace ι) (y : FockSpace κ) :
    fockProduct x (z • y)=z • fockProduct x y := by
  apply lp.ext; funext p
  change x p.1*(z*y p.2)=z*(x p.1*y p.2)
  ring

/-- Complex conjugation is attached to the same basis as the PT relation. -/
def fockConjugate {ι : Type*} (x : FockSpace ι) : FockSpace ι :=
  ⟨fun i => star (x i),memℓp_gen (by
    simpa only [norm_star,ENNReal.toReal_ofNat,Real.rpow_two] using
      (fock_coordinate_square_sum x).summable)⟩

@[simp] theorem fock_conjugate_apply {ι : Type*} (x : FockSpace ι) (i : ι) :
    fockConjugate x i=star (x i) := rfl

@[simp] theorem fock_conjugate_norm {ι : Type*} (x : FockSpace ι) : ‖fockConjugate x‖=‖x‖ := by
  have h := (fock_coordinate_square_sum (fockConjugate x)).tsum_eq
  simp only [fock_conjugate_apply,norm_star,(fock_coordinate_square_sum x).tsum_eq] at h
  nlinarith [norm_nonneg x,norm_nonneg (fockConjugate x)]

@[simp] theorem fock_conjugate_involutive {ι : Type*} (x : FockSpace ι) :
    fockConjugate (fockConjugate x)=x := by
  apply lp.ext; funext i; exact star_star (x i)

lemma rank_one_coefficient {ι : Type*} (x y : FockSpace ι) (i j : ι) :
    inner ℂ (ket i) (rankOne ℂ x y (ket j))=star (y j)*x i := by
  simp only [rankOne_apply,inner_smul_right,inner_ket,ket_inner]

/-- Partial transpose of a product pure state is a genuine positive rank-one
operator. Its existence is proved only on this domain, not postulated globally. -/
theorem product_rank_one_partial_transpose {ι κ : Type*} (x : FockSpace ι) (y : FockSpace κ) :
    HasReferencePartialTranspose (rankOne ℂ (fockProduct x y) (fockProduct x y))
      (rankOne ℂ (fockProduct x (fockConjugate y)) (fockProduct x (fockConjugate y))) := by
  intro i j k l
  simp only [rank_one_coefficient,fock_product_apply,fock_conjugate_apply,star_mul,star_star]
  ring

end Inflation.Bosonic

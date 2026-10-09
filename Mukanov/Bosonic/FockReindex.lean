import Mukanov.Bosonic.FockSlices
import Mukanov.Bosonic.ProductStates

/-! Actual coordinate relabeling on the original square-summable Fock space.
The norm and inverse are proved; tensor-factor exchanges are not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open InnerProductSpace

def fockReindexVector {ι κ : Type*} (e : ι ≃ κ) (x : FockSpace ι) : FockSpace κ :=
  ⟨fun k => x (e.symm k), memℓp_gen (by
    have hs := e.symm.hasSum_iff.mpr (fock_coordinate_square_sum x)
    simpa only [Function.comp_def, ENNReal.toReal_ofNat, Real.rpow_two] using hs.summable)⟩

lemma fock_reindex_norm {ι κ : Type*} (e : ι ≃ κ) (x : FockSpace ι) :
    ‖fockReindexVector e x‖ = ‖x‖ := by
  have hs := e.symm.hasSum_iff.mpr (fock_coordinate_square_sum x)
  have ht := fock_coordinate_square_sum (fockReindexVector e x)
  have he : ‖fockReindexVector e x‖ ^ 2 = ‖x‖ ^ 2 := ht.unique hs
  nlinarith [norm_nonneg (fockReindexVector e x), norm_nonneg x]

/-- A concrete unitary between the coordinate Hilbert spaces. -/
def fockReindex {ι κ : Type*} (e : ι ≃ κ) : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ where
  toFun := fockReindexVector e
  invFun := fockReindexVector e.symm
  left_inv := by intro x; apply lp.ext; funext i; simp [fockReindexVector]
  right_inv := by intro x; apply lp.ext; funext i; simp [fockReindexVector]
  map_add' := by intro x y; apply lp.ext; funext i; rfl
  map_smul' := by intro z x; apply lp.ext; funext i; rfl
  norm_map' := fock_reindex_norm e

@[simp] lemma fock_reindex_apply {ι κ : Type*} (e : ι ≃ κ)
    (x : FockSpace ι) (k : κ) : fockReindex e x k = x (e.symm k) := rfl

@[simp] lemma fock_reindex_symm_apply {ι κ : Type*} (e : ι ≃ κ)
    (x : FockSpace κ) (i : ι) : (fockReindex e).symm x i = x (e i) := rfl

@[simp] lemma fock_reindex_ket {ι κ : Type*} (e : ι ≃ κ) (i : ι) :
    fockReindex e (ket i) = ket (e i) := by
  classical
  apply lp.ext
  funext k
  simp only [fock_reindex_apply, ket_apply]
  congr 1
  exact propext e.eq_symm_apply

/-- Swap the actual system and reference coordinates. -/
def fockSwap {ι κ : Type*} : FockSpace (ι × κ) ≃ₗᵢ[ℂ] FockSpace (κ × ι) :=
  fockReindex (Equiv.prodComm ι κ)

@[simp] lemma fock_swap_apply {ι κ : Type*} (x : FockSpace (ι × κ)) (k : κ) (i : ι) :
    fockSwap x (k,i) = x (i,k) := rfl

@[simp] lemma fock_swap_symm_apply {ι κ : Type*} (x : FockSpace (κ × ι)) (i : ι) (k : κ) :
    fockSwap.symm x (i,k) = x (k,i) := rfl

@[simp] lemma fock_swap_product {ι κ : Type*} (x : FockSpace ι) (y : FockSpace κ) :
    fockSwap (fockProduct x y) = fockProduct y x := by
  apply lp.ext
  funext p
  rcases p with ⟨k,i⟩
  simp only [fock_swap_apply, fock_product_apply, mul_comm]

@[simp] lemma fock_swap_symm_product {ι κ : Type*} (x : FockSpace κ) (y : FockSpace ι) :
    fockSwap.symm (fockProduct x y) = fockProduct y x := by
  apply lp.ext
  funext p
  rcases p with ⟨i,k⟩
  simp only [fock_swap_symm_apply, fock_product_apply, mul_comm]

end Mukanov.Bosonic

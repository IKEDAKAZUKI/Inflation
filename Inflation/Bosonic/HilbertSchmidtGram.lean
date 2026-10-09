import Inflation.Bosonic.HilbertSchmidtRows

/-! Absolute matrix-entry summability justifies the Hilbert--Schmidt Fubini
identity. It identifies row Grams without assuming cyclic traces of HS factors. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma hs_entry_square_summable {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) : Summable (fun p : ι × κ=>‖A (ket p.1) p.2‖^2) := by
  apply (summable_prod_of_nonneg (fun p=>sq_nonneg ‖A (ket p.1) p.2‖)).mpr
  refine ⟨fun i=>(fock_coordinate_square_sum (A (ket i))).summable,?_⟩
  simpa only [(fock_coordinate_square_sum _).tsum_eq,IsFockHilbertSchmidt] using hA

lemma hs_entry_inner_summable {ι κ : Type*} (A B : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    Summable (fun p : ι × κ=>inner ℂ (A (ket p.1) p.2) (B (ket p.1) p.2)) := by
  apply Summable.of_norm
  have hs := (hs_entry_square_summable A hA).add (hs_entry_square_summable B hB)
  apply (hs.mul_right (1/2:ℝ)).of_nonneg_of_le (fun p=>norm_nonneg _)
  intro p
  have hi := norm_inner_le_norm (𝕜:=ℂ) (A (ket p.1) p.2) (B (ket p.1) p.2)
  nlinarith [sq_nonneg (‖A (ket p.1) p.2‖-‖B (ket p.1) p.2‖)]

lemma fock_rectangular_adjoint_entry {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ)
    (i : ι) (j : κ) : A.adjoint (ket j) i=star (A (ket i) j) := by
  rw [← ket_inner,ContinuousLinearMap.adjoint_inner_right,inner_ket]

/-- Swap the Hilbert--Schmidt row and column pairings only after proving
absolute summability of the actual matrix entries. -/
theorem fock_hs_inner_adjoint_flip {ι κ : Type*} (A B : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    fockHSInner A B=fockHSInner B.adjoint A.adjoint := by
  have hs : Summable (Function.uncurry (fun i j=>inner ℂ (A (ket i) j) (B (ket i) j))) :=
    hs_entry_inner_summable A B hA hB
  have he : ∀ i j,inner ℂ (B.adjoint (ket j) i) (A.adjoint (ket j) i)=
      inner ℂ (A (ket i) j) (B (ket i) j) := by
    intro i j
    rw [fock_rectangular_adjoint_entry,fock_rectangular_adjoint_entry]
    change star (A (ket i) j)*star (star (B (ket i) j))=B (ket i) j*star (A (ket i) j)
    rw [star_star,mul_comm]
  symm
  change (∑' j,∑' i,inner ℂ (B.adjoint (ket j) i) (A.adjoint (ket j) i))=
    ∑' i,∑' j,inner ℂ (A (ket i) j) (B (ket i) j)
  simp only [he]
  exact hs.tsum_comm

theorem fock_row_operator_inner {ι κ : Type*} (r s : ι → FockSpace κ)
    (hr : Summable (fun i=>‖r i‖^2)) (hs : Summable (fun i=>‖s i‖^2)) :
    fockHSInner (fockRowOperator r hr) (fockRowOperator s hs)=∑' i,inner ℂ (s i) (r i) := by
  rw [fock_hs_inner_adjoint_flip _ _ (fock_row_operator_hs r hr).1 (fock_row_operator_hs s hs).1]
  simp only [fockHSInner,fock_row_operator_adjoint_ket]

lemma density_sqrt_row_gram {ι : Type*} {rho : FockOperator ι} (hp : 0≤rho) (i j : ι) :
    inner ℂ (CFC.sqrt rho (ket i)) (CFC.sqrt rho (ket j))=inner ℂ (ket i) (rho (ket j)) := by
  have hq : (CFC.sqrt rho).adjoint=CFC.sqrt rho := (CFC.sqrt_nonneg rho).isSelfAdjoint
  rw [← ContinuousLinearMap.adjoint_inner_right,hq]
  change inner ℂ (ket i) ((CFC.sqrt rho*CFC.sqrt rho) (ket j))=_
  rw [CFC.sqrt_mul_sqrt_self rho hp]

end Inflation.Bosonic

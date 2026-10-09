import Inflation.Bosonic.TraceBanach

/-! The existing coefficient relation has an adjoint and trace connection
without extending partial transpose to a bounded map on all trace class. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma fock_adjoint_coefficient {ι : Type*} (T : FockOperator ι) (i j : ι) :
    inner ℂ (ket i) ((star T) (ket j))=star (inner ℂ (ket j) (T (ket i))) := by
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm (𝕜:=ℂ) (T (ket i)) (ket j)).symm

lemma reference_pt_adjoint {ι κ : Type*} {T S : FockOperator (ι × κ)}
    (h : HasReferencePartialTranspose T S) :
    HasReferencePartialTranspose (star T) (star S) := by
  intro i j k l
  rw [fock_adjoint_coefficient,fock_adjoint_coefficient,h j i l k]

theorem reference_pt_selfadjoint {ι κ : Type*} {T S : FockOperator (ι × κ)}
    (h : HasReferencePartialTranspose T S) (hT : IsSelfAdjoint T) : IsSelfAdjoint S := by
  have hs := reference_pt_adjoint h
  rw [hT.star_eq] at hs
  exact reference_partial_transpose_unique hs h

theorem reference_pt_trace {ι κ : Type*} {T S : FockOperator (ι × κ)}
    (h : HasReferencePartialTranspose T S) : fockTrace S=fockTrace T := by
  apply tsum_congr
  rintro ⟨i,k⟩
  exact h i i k k

end Inflation.Bosonic

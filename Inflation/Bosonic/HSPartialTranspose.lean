import Inflation.Bosonic.HSNormBounds
import Inflation.Bosonic.PartialTransposeDomain

/-! Actual partial transpose on the Hilbert--Schmidt domain. Four Fock
indices are permuted; square-summable conjugate rows construct the bounded
operator. No trace-class-to-trace-class continuity is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

/-- All matrix coefficients, counted once, have the column HS square sum. -/
lemma hs_matrix_extended_sum {ι κ : Type*}
    (A : FockSpace ι →L[ℂ] FockSpace κ) :
    (∑' p : κ × ι, ENNReal.ofReal (‖A (ket p.2) p.1‖^2)) =
      ∑' i, ENNReal.ofReal (‖A (ket i)‖^2) := by
  calc
    _ = ∑' j : κ, ∑' i : ι, ENNReal.ofReal (‖A (ket i) j‖^2) :=
      ENNReal.tsum_prod (f:=fun j i => ENNReal.ofReal (‖A (ket i) j‖^2))
    _ = ∑' i : ι, ∑' j : κ, ENNReal.ofReal (‖A (ket i) j‖^2) := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro i
      have hp := hilbert_basis_extended_parseval (fockBasis κ) (A (ket i))
      change (∑' j, ENNReal.ofReal (‖inner ℂ (ket j) (A (ket i))‖^2)) =
        ENNReal.ofReal (‖A (ket i)‖^2) at hp
      simpa only [ket_inner] using hp

lemma hs_matrix_summable {ι κ : Type*}
    (A : FockSpace ι →L[ℂ] FockSpace κ) (hA : IsFockHilbertSchmidt A) :
    Summable (fun p : κ × ι => ‖A (ket p.2) p.1‖^2) := by
  apply (nonnegative_tsum_finite_iff _ (fun _ => sq_nonneg _)).mp
  rw [hs_matrix_extended_sum]
  exact hA.tsum_ofReal_ne_top

lemma hs_matrix_sum {ι κ : Type*}
    (A : FockSpace ι →L[ℂ] FockSpace κ) (hA : IsFockHilbertSchmidt A) :
    (∑' p : κ × ι, ‖A (ket p.2) p.1‖^2) = fockHSSquare A := by
  have he := hs_matrix_extended_sum A
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hs_matrix_summable A hA),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hA] at he
  have h := congrArg ENNReal.toReal he
  simpa only [fockHSSquare,ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))] using h

/-- Swap only the reference row/column indices. -/
def referencePTIndex (ι κ : Type*) : ((ι × κ) × (ι × κ)) ≃ ((ι × κ) × (ι × κ)) where
  toFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  invFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  left_inv := by rintro ⟨⟨i,k⟩,⟨j,l⟩⟩; rfl
  right_inv := by rintro ⟨⟨i,k⟩,⟨j,l⟩⟩; rfl

lemma hs_pt_matrix_summable {ι κ : Type*} (A : FockOperator (ι × κ))
    (hA : IsFockHilbertSchmidt A) :
    Summable (fun p : (ι × κ) × (ι × κ) =>
      ‖A (ket (p.2.1,p.1.2)) (p.1.1,p.2.2)‖^2) :=
  (referencePTIndex ι κ).summable_iff.mpr (hs_matrix_summable A hA)

/-- Conjugation is required because the inner product is antilinear in its
first argument. These are actual l2 row vectors, not formal coefficients. -/
def hsPTRow {ι κ : Type*} (A : FockOperator (ι × κ))
    (hA : IsFockHilbertSchmidt A) (p : ι × κ) : FockSpace (ι × κ) :=
  ⟨fun q => star (A (ket (q.1,p.2)) (p.1,q.2)), memℓp_gen (by
    simpa only [norm_star,ENNReal.toReal_ofNat,Real.rpow_two] using
      (hs_pt_matrix_summable A hA).prod_factor p)⟩

lemma hs_pt_row_norm_sq {ι κ : Type*} (A : FockOperator (ι × κ))
    (hA : IsFockHilbertSchmidt A) (p : ι × κ) :
    ‖hsPTRow A hA p‖^2 = ∑' q : ι × κ,
      ‖A (ket (q.1,p.2)) (p.1,q.2)‖^2 := by
  simpa only [hsPTRow,norm_star] using (fock_coordinate_square_sum (hsPTRow A hA p)).tsum_eq.symm

lemma hs_pt_rows_summable {ι κ : Type*} (A : FockOperator (ι × κ))
    (hA : IsFockHilbertSchmidt A) : Summable (fun p => ‖hsPTRow A hA p‖^2) := by
  simpa only [hs_pt_row_norm_sq] using (hs_pt_matrix_summable A hA).prod

/-- Construct the bounded reference partial transpose of an HS operator. -/
def hsPartialTranspose {ι κ : Type*} (A : FockOperator (ι × κ))
    (hA : IsFockHilbertSchmidt A) : FockOperator (ι × κ) :=
  fockRowOperator (hsPTRow A hA) (hs_pt_rows_summable A hA)

/-- The constructed operator satisfies the original literal PT relation. -/
theorem hs_partial_transpose_correct {ι κ : Type*} (A : FockOperator (ι × κ))
    (hA : IsFockHilbertSchmidt A) : HasReferencePartialTranspose A (hsPartialTranspose A hA) := by
  intro i j k l
  simp only [ket_inner,hsPartialTranspose,fock_row_operator_apply,inner_ket,hsPTRow,star_star]

/-- Exact HS isometry; in particular the output remains in the HS domain. -/
theorem hs_partial_transpose_isometry {ι κ : Type*} (A : FockOperator (ι × κ))
    (hA : IsFockHilbertSchmidt A) :
    IsFockHilbertSchmidt (hsPartialTranspose A hA) ∧
    fockHSNorm (hsPartialTranspose A hA) = fockHSNorm A := by
  have hr := fock_row_operator_hs (hsPTRow A hA) (hs_pt_rows_summable A hA)
  refine ⟨hr.1,?_⟩
  have he : (∑' p, ‖hsPTRow A hA p‖^2) = fockHSSquare A := by
    simp_rw [hs_pt_row_norm_sq]
    rw [← (hs_pt_matrix_summable A hA).tsum_prod]
    exact ((referencePTIndex ι κ).tsum_eq
      (fun p : (ι × κ) × (ι × κ) => ‖A (ket p.2) p.1‖^2)).trans (hs_matrix_sum A hA)
  rw [he] at hr
  have hsq : fockHSNorm (hsPartialTranspose A hA)^2 = fockHSNorm A^2 := hr.2.trans (hs_norm_sq A).symm
  nlinarith [hs_norm_nonneg (hsPartialTranspose A hA),hs_norm_nonneg A]

/-- The HS transpose squares to the same bounded operator. -/
theorem hs_partial_transpose_involution {ι κ : Type*} (A : FockOperator (ι × κ))
    (hA : IsFockHilbertSchmidt A) :
    hsPartialTranspose (hsPartialTranspose A hA) (hs_partial_transpose_isometry A hA).1 = A := by
  apply reference_partial_transpose_unique
    (hs_partial_transpose_correct _ (hs_partial_transpose_isometry A hA).1)
  intro i j k l
  exact (hs_partial_transpose_correct A hA i j l k).symm

/-- The transpose commutes with adjoints on its proved HS domain. -/
theorem hs_partial_transpose_adjoint {ι κ : Type*} (A : FockOperator (ι × κ))
    (hA : IsFockHilbertSchmidt A) :
    hsPartialTranspose A.adjoint (hs_adjoint A hA).1 = (hsPartialTranspose A hA).adjoint := by
  exact reference_partial_transpose_unique (hs_partial_transpose_correct _ (hs_adjoint A hA).1)
    (reference_pt_adjoint (hs_partial_transpose_correct A hA))

end Inflation.Bosonic

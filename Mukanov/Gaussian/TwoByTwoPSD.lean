import Mukanov.Gaussian.Channel
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

namespace Mukanov

open scoped ComplexOrder

/-- A Hermitian 2×2 complex matrix is positive semidefinite once its trace
and determinant are nonnegative.  The proof uses the two real eigenvalues:
their sum is the trace and their product is the determinant. -/
theorem hermitian_fin2_posSemidef_of_trace_det_nonneg
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.IsHermitian)
    (htr : 0 ≤ M.trace.re)
    (hdet : 0 ≤ M.det) :
    M.PosSemidef := by
  rw [hM.posSemidef_iff_eigenvalues_nonneg]
  have hsumC := hM.trace_eq_sum_eigenvalues
  have hprodC := hM.det_eq_prod_eigenvalues
  have hsum :
      M.trace.re = hM.eigenvalues 0 + hM.eigenvalues 1 := by
    rw [hsumC]
    simp [Fin.sum_univ_two]
  have hprod :
      M.det.re = hM.eigenvalues 0 * hM.eigenvalues 1 := by
    rw [hprodC]
    simp [Fin.prod_univ_two]
  have hsum_nonneg :
      0 ≤ hM.eigenvalues 0 + hM.eigenvalues 1 := by
    rw [← hsum]
    exact htr
  have hprod_nonneg :
      0 ≤ hM.eigenvalues 0 * hM.eigenvalues 1 := by
    rw [← hprod]
    exact (Complex.nonneg_iff.mp hdet).1
  intro i
  fin_cases i
  · by_contra h0
    have h0neg : hM.eigenvalues 0 < 0 := lt_of_not_ge h0
    have h1nonpos : hM.eigenvalues 1 ≤ 0 := by
      by_contra h1
      have h1pos : 0 < hM.eigenvalues 1 := lt_of_not_ge h1
      have hprodneg : hM.eigenvalues 0 * hM.eigenvalues 1 < 0 :=
        mul_neg_of_neg_of_pos h0neg h1pos
      linarith
    linarith
  · by_contra h1
    have h1neg : hM.eigenvalues 1 < 0 := lt_of_not_ge h1
    have h0nonpos : hM.eigenvalues 0 ≤ 0 := by
      by_contra h0
      have h0pos : 0 < hM.eigenvalues 0 := lt_of_not_ge h0
      have hprodneg : hM.eigenvalues 0 * hM.eigenvalues 1 < 0 :=
        mul_neg_of_pos_of_neg h0pos h1neg
      linarith
    linarith

end Mukanov

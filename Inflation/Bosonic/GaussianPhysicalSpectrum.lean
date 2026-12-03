import Inflation.Bosonic.ActualWilliamson
import Inflation.Symplectic.SpectrumInvariants

/-! Physical symplectic lower bounds from positivity of the same conjugated
infinite-dimensional density and its identified signed spectrum. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass Inflation.Sp4
open scoped ComplexOrder

theorem signed_gaussian_pair_positive_iff (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu) :
    0 ≤ signedGaussianPair nu mu ↔ 1/2 ≤ nu ∧ 1/2 ≤ mu := by
  have hs := signed_gaussian_weight_summable hn
  have ht := signed_gaussian_weight_summable hm
  have hp := summable_mul_of_summable_norm hs.norm ht.norm
  rw [signedGaussianPair,signed_diagonal_nonneg_iff _ hp]
  have hn0 : 0 < signedGaussianWeight nu 0 := by
    simp only [signedGaussianWeight,pow_zero,mul_one]
    positivity
  have hm0 : 0 < signedGaussianWeight mu 0 := by
    simp only [signedGaussianWeight,pow_zero,mul_one]
    positivity
  constructor
  · intro h
    have hnseq : ∀ k, 0 ≤ signedGaussianWeight nu k := fun k =>
      nonneg_of_mul_nonneg_left (h (k,0)) hm0
    have hmseq : ∀ k, 0 ≤ signedGaussianWeight mu k := fun k =>
      nonneg_of_mul_nonneg_right (h (0,k)) hn0
    exact ⟨(signed_gaussian_operator_positive_iff hn).mp
      ((signed_diagonal_nonneg_iff _ hs).mpr hnseq),
      (signed_gaussian_operator_positive_iff hm).mp
      ((signed_diagonal_nonneg_iff _ ht).mpr hmseq)⟩
  · rintro ⟨hnn,hmm⟩ ⟨i,j⟩
    have hnseq := (signed_diagonal_nonneg_iff _ hs).mp
      ((signed_gaussian_operator_positive_iff hn).mpr hnn)
    have hmseq := (signed_diagonal_nonneg_iff _ ht).mp
      ((signed_gaussian_operator_positive_iff hm).mpr hmm)
    exact mul_nonneg (hnseq i) (hmseq j)

theorem actual_gaussian_density_symplectic_lower_bound
    (rho : FockDensity (ℕ × ℕ)) (V : JointPhaseMatrix) (hV : V.PosDef)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)) :
    1/2 ≤ smallestSymplecticFrequency V ∧ (1/16 : ℝ) ≤ Matrix.det V := by
  obtain ⟨nu,mu,S,U,hn,hm,hS,hD,hU,hdiag,_⟩ :=
    actual_trace_class_williamson (ofDensity rho) V hV hW
  have hpositive : 0 ≤ signedGaussianPair nu mu := by
    rw [← hdiag]
    exact (isometryPushDensity U.symm.toLinearIsometry rho).positive
  obtain ⟨hnn,hmm⟩ := (signed_gaussian_pair_positive_iff nu mu hn hm).mp hpositive
  rw [williamson_smallest_frequency V S nu mu hn hm hS hD,
    williamson_original_determinant V S nu mu hS hD]
  refine ⟨le_min hnn hmm,?_⟩
  have hp := mul_le_mul hnn hmm (by norm_num : (0:ℝ) ≤ 1/2) hn.le
  nlinarith [sq_nonneg (nu*mu-1/4)]

theorem physical_pair_log_sum (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu)
    (hp : 1/4 ≤ nu*mu) :
    max 0 (-Real.log (2*nu))+max 0 (-Real.log (2*mu))=
      max 0 (-Real.log (2*min nu mu)) := by
  by_cases hle : nu ≤ mu
  · have hmh : 1/2 ≤ mu := by
      by_contra! hh
      have hb := mul_le_mul_of_nonneg_right hle hm.le
      nlinarith
    have hlog : -Real.log (2*mu) ≤ 0 := neg_nonpos.mpr (Real.log_nonneg (by linarith))
    rw [min_eq_left hle,max_eq_left hlog,add_zero]
  · have hle' : mu ≤ nu := le_of_not_ge hle
    have hnh : 1/2 ≤ nu := by
      by_contra! hh
      have hb := mul_le_mul_of_nonneg_right hle' hn.le
      nlinarith
    have hlog : -Real.log (2*nu) ≤ 0 := neg_nonpos.mpr (Real.log_nonneg (by linarith))
    rw [min_eq_right hle',max_eq_left hlog,zero_add]

end Inflation.Bosonic

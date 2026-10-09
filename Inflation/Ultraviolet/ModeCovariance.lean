import Inflation.Ultraviolet.ComplexModes

namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

lemma positiveFrequency_sqrt_sq_complex :
    (Real.sqrt (2 : ℝ) : ℂ)^2 = 2 := by
  exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

lemma positiveFrequency_inv_sqrt_sq :
    (((Real.sqrt (2 : ℝ) : ℂ)⁻¹)^2) = (1/2 : ℂ) := by
  have hs : (Real.sqrt (2 : ℝ) : ℂ)^2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  rw [inv_pow, hs]
  norm_num

lemma positiveFrequency_scale_sq :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = 1/2 := by
  simpa only [one_div, Complex.ofReal_inv, pow_two] using positiveFrequency_inv_sqrt_sq

/-- Arbitrary complex modes, not just the canonical candidate. -/
theorem modeCovariance_realification (M : PositiveModes) :
    modeCovariance M = (1/2 : ℝ) •
      (modeRealification M * (modeRealification M).transpose) := by
  ext i j
  simp [modeCovariance, modeRealification, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

/-- The normalization is proved for the actual 4 by 2 positive-frequency frame. -/
theorem positiveFrequency_sesquilinear :
    positiveFrequencyFrame.conjTranspose*complexify4 omega4*positiveFrequencyFrame=
      (-Complex.I) • (1 : CMat2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [positiveFrequencyFrame,positiveFrequencyColumns,complexify4,omega4,Mat2.omega,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    ring_nf <;> simp only [inv_pow, positiveFrequency_sqrt_sq_complex, Complex.I_sq] <;> norm_num <;> ring

theorem positiveFrequency_bilinear :
    positiveFrequencyFrame.transpose*complexify4 omega4*positiveFrequencyFrame=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [positiveFrequencyFrame,positiveFrequencyColumns,complexify4,omega4,Mat2.omega,
      Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

theorem positiveFrequency_outer :
    positiveFrequencyFrame*positiveFrequencyFrame.conjTranspose=
      (1/2:ℂ) • (1:CMat4)+(Complex.I/2) • complexify4 omega4 := by
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    simp [positiveFrequencyFrame,positiveFrequencyColumns,complexify4,omega4,Mat2.omega,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two] <;>
    ring_nf <;> simp only [inv_pow, positiveFrequency_sqrt_sq_complex, Complex.I_sq] <;> norm_num <;> ring

/-- The physical covariance is derived from modes, not used to define them. -/
theorem positiveFrequency_covariance (W : Mat4) :
    modeCovariance (complexify4 W * positiveFrequencyFrame) = symplecticVacuumCovariance W := by
  rw [modeCovariance_realification, modeRealification_of_real]
  rfl

theorem positiveFrequency_transport_normalization {W : Mat4} (hW : IsPaperSymplectic W) :
    (complexify4 W*positiveFrequencyFrame).conjTranspose*complexify4 omega4*
      (complexify4 W*positiveFrequencyFrame)=(-Complex.I) • (1:CMat2) ∧
    (complexify4 W*positiveFrequencyFrame).transpose*complexify4 omega4*
      (complexify4 W*positiveFrequencyFrame)=0 := by
  have hform : complexify4 W.transpose*complexify4 omega4*complexify4 W=complexify4 omega4 := by
    rw [← complexify4_mul W.transpose omega4,
      ← complexify4_mul (W.transpose * omega4) W, paperSymplectic_transpose_form hW]
  constructor
  · rw [Matrix.conjTranspose_mul,complexify4_conjTranspose]
    calc
      _ = positiveFrequencyFrame.conjTranspose*
          (complexify4 W.transpose*complexify4 omega4*complexify4 W)*positiveFrequencyFrame := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hform,positiveFrequency_sesquilinear]
  · rw [Matrix.transpose_mul]
    change positiveFrequencyFrame.transpose*complexify4 W.transpose*complexify4 omega4*
      (complexify4 W*positiveFrequencyFrame)=0
    calc
      _ = positiveFrequencyFrame.transpose*
          (complexify4 W.transpose*complexify4 omega4*complexify4 W)*positiveFrequencyFrame := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hform,positiveFrequency_bilinear]

/-- Unique normalized modes, canonical normalization and the covariance formula
are all consequences of the same real fundamental solution. -/
theorem positiveFrequency_identification {F K : ℝ → Mat4} {a : ℝ}
    (hd : ∀ x>a,HasDerivAt F (K x*F x) x)
    (hK : ∀ x>a,(K x).transpose*omega4+omega4*K x=0)
    (ht : Tendsto F atTop (𝓝 (1:Mat4))) :
    PositiveFrequencyBoundary K a (fun x => complexify4 (F x)*positiveFrequencyFrame) ∧
    (∀ M,PositiveFrequencyBoundary K a M → ∀ x>a,
      M x=complexify4 (F x)*positiveFrequencyFrame ∧
      modeCovariance (M x)=symplecticVacuumCovariance (F x)) := by
  refine ⟨positiveFrequency_boundary_exists hd ht,?_⟩
  intro M hM x hx
  have he := positiveFrequency_boundary_unique hd hK ht hM x hx
  exact ⟨he,by rw [he,positiveFrequency_covariance]⟩

end Inflation

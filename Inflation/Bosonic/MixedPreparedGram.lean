import Inflation.Bosonic.MixedPreparedQuadratures

/-! Evaluate raw mixed-input Grams before centering. Cross terms retain the
products of the actual SR and E means and cancel only after centering. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass

lemma density_reverse_mean_as_complex (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (i : TwoModeQuadratureIndex) :
    fockHSInner (quadratureOnSqrt rho.operator rho.positive he i) (CFC.sqrt rho.operator) =
      (densityQuadratureMean rho he i : ℂ) := by
  change inner ℂ (hsColumns _ (quadrature_on_sqrt_hs rho.operator rho.positive he i))
    (hsColumns _ (density_sqrt_hs rho)) = _
  rw [← inner_conj_symm]
  change starRingEnd ℂ (fockHSInner (CFC.sqrt rho.operator)
    (quadratureOnSqrt rho.operator rho.positive he i)) = _
  rw [density_mean_as_complex,Complex.conj_ofReal]

lemma one_mode_reverse_mean_re (sigma : FockDensity ℕ)
    (he : HasFiniteOneModeEnergy sigma.operator) (j : Fin 2) :
    (fockHSInner (oneModeQuadratureOnSqrt sigma.operator sigma.positive he j)
      (CFC.sqrt sigma.operator)).re = oneModeMean sigma he j := by
  exact inner_re_symm (𝕜 := ℂ)
    (hsColumns _ (one_mode_quadrature_sqrt_hs sigma.operator sigma.positive he j))
    (hsColumns _ (density_sqrt_hs sigma))

def mixedBasisMean (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator) : PreparedMomentIndex → ℝ
  | Sum.inl i => densityQuadratureMean rho hrho i
  | Sum.inr j => oneModeMean sigma hsigma j

def mixedBasisRawGram (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator) :
    PreparedMomentIndex → PreparedMomentIndex → ℝ
  | Sum.inl i, Sum.inl j => (fockHSInner (quadratureOnSqrt rho.operator rho.positive hrho i)
      (quadratureOnSqrt rho.operator rho.positive hrho j)).re
  | Sum.inr i, Sum.inr j => oneModeRawGram sigma hsigma i j
  | Sum.inl i, Sum.inr j => densityQuadratureMean rho hrho i * oneModeMean sigma hsigma j
  | Sum.inr i, Sum.inl j => oneModeMean sigma hsigma i * densityQuadratureMean rho hrho j

lemma mixed_basis_mean_evaluated
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator) (i : PreparedMomentIndex) :
    (fockHSInner (mixedOutputFactor U rho sigma) (mixedMomentBasis U rho hrho sigma hsigma i)).re =
      mixedBasisMean rho hrho sigma hsigma i := by
  cases i <;> simp only [mixedOutputFactor,mixedMomentBasis,mixed_prepared_factor_gram,
    density_sqrt_hs_inner,mul_one,one_mul,mixedBasisMean,densityQuadratureMean,oneModeMean]

lemma mixed_basis_gram_evaluated
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
    (i j : PreparedMomentIndex) :
    (fockHSInner (mixedMomentBasis U rho hrho sigma hsigma i)
      (mixedMomentBasis U rho hrho sigma hsigma j)).re = mixedBasisRawGram rho hrho sigma hsigma i j := by
  cases i <;> cases j <;>
    simp only [mixedMomentBasis,mixed_prepared_factor_gram,density_sqrt_hs_inner,mul_one,one_mul,
      density_mean_as_complex,density_reverse_mean_as_complex,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,
      one_mode_reverse_mean_re,mixedBasisRawGram,oneModeMean,oneModeRawGram] <;> ring

def mixedBasisCovariance (V : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (VE : Fin 2 → Fin 2 → ℝ) : PreparedMomentIndex → PreparedMomentIndex → ℝ
  | Sum.inl i, Sum.inl j => V i j
  | Sum.inr i, Sum.inr j => VE i j
  | _,_ => 0

lemma mixed_basis_centering (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
    (i j : PreparedMomentIndex) :
    mixedBasisRawGram rho hrho sigma hsigma i j -
      mixedBasisMean rho hrho sigma hsigma i * mixedBasisMean rho hrho sigma hsigma j =
      mixedBasisCovariance (finiteEnergyCovariance rho hrho) (oneModeCovariance sigma hsigma) i j := by
  cases i <;> cases j <;>
    simp [mixedBasisRawGram,mixedBasisMean,mixedBasisCovariance,
      purification_intrinsic_covariance_raw,oneModeCovariance] <;> ring

/-- Finite bilinear centering, preserving the mean-product terms until subtraction. -/
lemma finite_covariance_centering {J : Type*} [Fintype J]
    (a b d : J → ℝ) (G : J → J → ℝ) :
    (∑ i,∑ j,a i*G i j*b j) - (∑ i,a i*d i)*(∑ j,b j*d j) =
      ∑ i,∑ j,a i*(G i j-d i*d j)*b j := by
  have hp : (∑ i,a i*d i)*(∑ j,b j*d j) = ∑ i,∑ j,(a i*d i)*(b j*d j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  rw [hp]
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma mixed_purification_mean
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) (i : TwoModeQuadratureIndex) :
    purificationMean (mixedOutputFactor U rho sigma) (mixedOutputQuadratures U rho hrho sigma hsigma S) i =
      ∑ j,preparedMomentCoefficients S i j * mixedBasisMean rho hrho sigma hsigma j := by
  rw [purificationMean,mixedOutputQuadratures,real_hs_combination_inner _ _ _
    (mixed_output_factor_hs U rho sigma) (mixed_moment_basis_hs U rho hrho sigma hsigma),Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    mixed_basis_mean_evaluated]

lemma mixed_purification_covariance
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) (i j : TwoModeQuadratureIndex) :
    purificationCovariance (mixedOutputFactor U rho sigma) (mixedOutputQuadratures U rho hrho sigma hsigma S) i j =
      ∑ a,∑ b,preparedMomentCoefficients S i a *
        mixedBasisCovariance (finiteEnergyCovariance rho hrho) (oneModeCovariance sigma hsigma) a b *
          preparedMomentCoefficients S j b := by
  rw [purificationCovariance,mixed_purification_mean,mixed_purification_mean]
  change (fockHSInner (realHSCombination _ _) (realHSCombination _ _)).re - _ = _
  rw [real_hs_combination_gram _ _ _ (mixed_moment_basis_hs U rho hrho sigma hsigma)]
  simp only [mixed_basis_gram_evaluated]
  rw [finite_covariance_centering]
  simp only [mixed_basis_centering]

end Inflation.Bosonic

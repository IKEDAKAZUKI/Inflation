import Inflation.Bosonic.MixedPreparedFactor
import Inflation.Bosonic.PreparedOutputCovariance

/-! Constructed first-quadrature images for the actual reduced output of an
arbitrary finite-energy mixed SR density and an independent finite-energy E.
No pure, Gaussian, fourth-moment or output-moment hypothesis is added. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass
open scoped ComplexOrder

abbrev MixedPreparedColumns := (ℕ × ℕ) × (ℕ × ℕ)
abbrev MixedPreparedOperator := FockSpace MixedPreparedColumns →L[ℂ] FockSpace (ℕ × ℕ)

def mixedPreparedDensity (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (sigma : FockDensity ℕ) : FockDensity (ℕ × ℕ) where
  operator := ((densityPreparedChannel U sigma).tensor ℕ (ofDensity rho)).val
  traceClass := ((densityPreparedChannel U sigma).tensor ℕ (ofDensity rho)).property
  positive := ((densityPreparedChannel U sigma).tensor_density (ofDensity rho) ⟨rho.positive,rho.trace_one⟩).1
  trace_one := ((densityPreparedChannel U sigma).tensor_density (ofDensity rho) ⟨rho.positive,rho.trace_one⟩).2

def mixedOutputFactor (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (sigma : FockDensity ℕ) : MixedPreparedOperator :=
  mixedPreparedFactor U (CFC.sqrt rho.operator) (density_sqrt_hs rho)
    (CFC.sqrt sigma.operator) (density_sqrt_hs sigma)

def mixedMomentBasis (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator) :
    PreparedMomentIndex → MixedPreparedOperator
  | Sum.inl i => mixedPreparedFactor U (quadratureOnSqrt rho.operator rho.positive hrho i)
      (quadrature_on_sqrt_hs rho.operator rho.positive hrho i)
      (CFC.sqrt sigma.operator) (density_sqrt_hs sigma)
  | Sum.inr j => mixedPreparedFactor U (CFC.sqrt rho.operator) (density_sqrt_hs rho)
      (oneModeQuadratureOnSqrt sigma.operator sigma.positive hsigma j)
      (one_mode_quadrature_sqrt_hs sigma.operator sigma.positive hsigma j)

def mixedOutputQuadratures (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (i : TwoModeQuadratureIndex) : MixedPreparedOperator :=
  realHSCombination (preparedMomentCoefficients S i) (mixedMomentBasis U rho hrho sigma hsigma)

lemma mixed_output_factor_hs (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (sigma : FockDensity ℕ) :
    IsFockHilbertSchmidt (mixedOutputFactor U rho sigma) := mixed_prepared_factor_hs _ _ _ _ _

lemma mixed_moment_basis_hs (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator) :
    ∀ i, IsFockHilbertSchmidt (mixedMomentBasis U rho hrho sigma hsigma i) := by
  intro i
  cases i with
  | inl i =>
    exact mixed_prepared_factor_hs U _ (quadrature_on_sqrt_hs rho.operator rho.positive hrho i)
      _ (density_sqrt_hs sigma)
  | inr j =>
    exact mixed_prepared_factor_hs U _ (density_sqrt_hs rho)
      _ (one_mode_quadrature_sqrt_hs sigma.operator sigma.positive hsigma j)

lemma mixed_output_quadratures_hs (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) (i : TwoModeQuadratureIndex) :
    IsFockHilbertSchmidt (mixedOutputQuadratures U rho hrho sigma hsigma S i) :=
  real_hs_combination_hs _ _ (mixed_moment_basis_hs U rho hrho sigma hsigma)

lemma mixed_quadrature_column_system
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) (j : Fin 2) (p : MixedPreparedColumns) :
    mixedOutputQuadratures U rho hrho sigma hsigma S (0,j) (ket p) =
      fockSlice p.2.2 (preparedSystemQuadrature U S (CFC.sqrt rho.operator (ket p.1))
        (fun i => quadratureOnSqrt rho.operator rho.positive hrho i (ket p.1))
        (CFC.sqrt sigma.operator (ket p.2.1))
        (fun k => oneModeQuadratureOnSqrt sigma.operator sigma.positive hsigma k (ket p.2.1)) j) := by
  simp only [mixedOutputQuadratures, realHSCombination, Fintype.sum_sum_type,
    preparedMomentCoefficients, mixedMomentBasis, Fintype.sum_prod_type, Fin.sum_univ_two,
    Prod.fst, Prod.snd, ite_true, show (1 : Fin 2) ≠ 0 by decide, if_false,
    Complex.ofReal_zero, zero_smul, add_zero, zero_add, add_apply, smul_apply,
    mixed_prepared_factor_column, preparedSystemQuadrature, map_add, map_smul]

lemma mixed_quadrature_column_reference
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) (j : Fin 2) (p : MixedPreparedColumns) :
    mixedOutputQuadratures U rho hrho sigma hsigma S (1,j) (ket p) =
      fockSlice p.2.2 (preparedJointVector U
        (quadratureOnSqrt rho.operator rho.positive hrho (1,j) (ket p.1))
        (CFC.sqrt sigma.operator (ket p.2.1))) := by
  simp [mixedOutputQuadratures,realHSCombination,Fintype.sum_sum_type,
    preparedMomentCoefficients,mixedMomentBasis,mixed_prepared_factor_column]

/-- Four first-quadrature graph images, on the actual mixed-input square-root columns. -/
theorem mixed_output_quadrature_domains
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (hU : ∀ (y : FockSpace (ℕ × ℕ)) (Y : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ)),
      (∀ i, HasQuadratureImage i y (Y i)) → ∀ i,
      HasQuadratureImage i (U y) (U (∑ k, (S i k : ℂ) • Y k)))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
    (i : TwoModeQuadratureIndex) (p : MixedPreparedColumns) :
    HasQuadratureImage i (mixedOutputFactor U rho sigma (ket p))
      (mixedOutputQuadratures U rho hrho sigma hsigma S i (ket p)) := by
  have hsys (j : Fin 2) : HasQuadratureImage (0,j) (mixedOutputFactor U rho sigma (ket p))
      (mixedOutputQuadratures U rho hrho sigma hsigma S (0,j) (ket p)) := by
    rw [mixed_quadrature_column_system U rho hrho sigma hsigma S j p,mixedOutputFactor,mixed_prepared_factor_column]
    exact prepared_system_graph U S hU _ _
      (fun k => quadrature_on_sqrt_domain rho.operator rho.positive hrho k (ket p.1)) _ _
      (fun k => one_mode_quadrature_sqrt_domain sigma.operator sigma.positive hsigma k (ket p.2.1)) j p.2.2
  have href (j : Fin 2) : HasQuadratureImage (1,j) (mixedOutputFactor U rho sigma (ket p))
      (mixedOutputQuadratures U rho hrho sigma hsigma S (1,j) (ket p)) := by
    rw [mixed_quadrature_column_reference U rho hrho sigma hsigma S j p,mixedOutputFactor,mixed_prepared_factor_column]
    exact prepared_reference_graph U (CFC.sqrt sigma.operator (ket p.2.1)) j
      (quadrature_on_sqrt_domain rho.operator rho.positive hrho (1,j) (ket p.1)) p.2.2
  rcases i with ⟨i,j⟩
  fin_cases i
  · exact hsys j
  · exact href j

/-- Same reduced mixed density, finite energy and intrinsic raw-Gram moments as conclusions. -/
theorem mixed_prepared_finite_energy_and_gram
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (hU : ∀ (y : FockSpace (ℕ × ℕ)) (Y : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ)),
      (∀ i, HasQuadratureImage i y (Y i)) → ∀ i,
      HasQuadratureImage i (U y) (U (∑ k, (S i k : ℂ) • Y k)))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator) :
    HasFiniteFockEnergy (mixedPreparedDensity U rho sigma).operator ∧
      HasFockCovariance (mixedPreparedDensity U rho sigma).operator
        (purificationMean (mixedOutputFactor U rho sigma) (mixedOutputQuadratures U rho hrho sigma hsigma S))
        (purificationCovariance (mixedOutputFactor U rho sigma) (mixedOutputQuadratures U rho hrho sigma hsigma S)) :=
  purification_finite_energy_covariance (mixedPreparedDensity U rho sigma)
    (mixedOutputFactor U rho sigma) (mixed_output_factor_hs U rho sigma)
    (mixed_prepared_sqrt_factorization U rho sigma)
    (mixedOutputQuadratures U rho hrho sigma hsigma S)
    (mixed_output_quadratures_hs U rho hrho sigma hsigma S)
    (mixed_output_quadrature_domains U S hU rho hrho sigma hsigma)

end Inflation.Bosonic

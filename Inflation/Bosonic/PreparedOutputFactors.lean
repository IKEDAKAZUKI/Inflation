import Inflation.Bosonic.PreparedFamilyGram
import Inflation.Bosonic.SpectatorQuadratures
import Inflation.Bosonic.SameSourceOutputMoments

/-! Constructed first-quadrature images of the original prepared channel's
TMSV output, with the environment traced and the reference retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

abbrev PreparedMomentIndex := Sum TwoModeQuadratureIndex (Fin 2)
abbrev PreparedMomentOperator := FockSpace (ℕ × ℕ) →L[ℂ] FockSpace (ℕ × ℕ)

def densityPreparedChannel
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) : FockChannel ℕ ℕ :=
  preparedDilation U (ofDensity sigma) ⟨sigma.positive, sigma.trace_one⟩

def preparedSourceFactor
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) (n : ℝ) : PreparedMomentOperator :=
  preparedFamilyFactor U (sourceTMSVVector n) (CFC.sqrt sigma.operator) (density_sqrt_hs sigma)

def preparedMomentBasis
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator) (n : ℝ) :
    PreparedMomentIndex → PreparedMomentOperator
  | Sum.inl i => preparedFamilyFactor U (tmsvQuadratureVector n i)
      (CFC.sqrt sigma.operator) (density_sqrt_hs sigma)
  | Sum.inr j => preparedFamilyFactor U (sourceTMSVVector n)
      (oneModeQuadratureOnSqrt sigma.operator sigma.positive he j)
      (one_mode_quadrature_sqrt_hs sigma.operator sigma.positive he j)

def preparedMomentCoefficients
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (i : TwoModeQuadratureIndex) : PreparedMomentIndex → ℝ
  | Sum.inl k => if i.1 = 0 then (if k.1 = 0 then S i k else 0)
      else if k = i then 1 else 0
  | Sum.inr j => if i.1 = 0 then S i (1,j) else 0

def preparedOutputQuadratures
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator) (n : ℝ)
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) (i : TwoModeQuadratureIndex) :
    PreparedMomentOperator :=
  realHSCombination (preparedMomentCoefficients S i) (preparedMomentBasis U sigma he n)

lemma prepared_source_factor_hs
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ)) (sigma : FockDensity ℕ) (n : ℝ) :
    IsFockHilbertSchmidt (preparedSourceFactor U sigma n) :=
  prepared_family_factor_hs U _ _ _

lemma prepared_moment_basis_hs
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator) (n : ℝ) :
    ∀ i, IsFockHilbertSchmidt (preparedMomentBasis U sigma he n i) := by
  intro i
  cases i with
  | inl i => exact prepared_family_factor_hs U _ _ (density_sqrt_hs sigma)
  | inr j =>
    exact prepared_family_factor_hs U _ _
      (one_mode_quadrature_sqrt_hs sigma.operator sigma.positive he j)

lemma prepared_output_quadratures_hs
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator) (n : ℝ)
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) (i : TwoModeQuadratureIndex) :
    IsFockHilbertSchmidt (preparedOutputQuadratures U sigma he n S i) :=
  real_hs_combination_hs _ _ (prepared_moment_basis_hs U sigma he n)

/-- Factorization of the trace-class output of the prepared channel. -/
theorem prepared_source_factorization
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) (n : ℝ) (hn : 0 < n) :
    ((densityPreparedChannel U sigma).sourceTMSVOutput n hn).val =
      (preparedSourceFactor U sigma n).comp (preparedSourceFactor U sigma n).adjoint :=
  prepared_family_sqrt_factorization U (ofDensity sigma) ⟨sigma.positive,sigma.trace_one⟩
    (sourceTMSVVector n) (density_sqrt_hs sigma)

lemma prepared_quadrature_column_system
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator) (n : ℝ)
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) (j : Fin 2) (p : ℕ × ℕ) :
    preparedOutputQuadratures U sigma he n S (0,j) (ket p) =
      fockSlice p.2 (preparedSystemQuadrature U S (sourceTMSVVector n) (tmsvQuadratureVector n)
        (CFC.sqrt sigma.operator (ket p.1))
        (fun k => oneModeQuadratureOnSqrt sigma.operator sigma.positive he k (ket p.1)) j) := by
  simp only [preparedOutputQuadratures, realHSCombination, Fintype.sum_sum_type,
    preparedMomentCoefficients, preparedMomentBasis, Fintype.sum_prod_type, Fin.sum_univ_two,
    Prod.fst, Prod.snd, ite_true, show (1 : Fin 2) ≠ 0 by decide, if_false,
    Complex.ofReal_zero, zero_smul, add_zero, zero_add, add_apply, smul_apply,
    prepared_family_factor_column, preparedSystemQuadrature, map_add, map_smul]

lemma prepared_quadrature_column_reference
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator) (n : ℝ)
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) (j : Fin 2) (p : ℕ × ℕ) :
    preparedOutputQuadratures U sigma he n S (1,j) (ket p) =
      fockSlice p.2 (preparedJointVector U (tmsvQuadratureVector n (1,j))
        (CFC.sqrt sigma.operator (ket p.1))) := by
  simp [preparedOutputQuadratures, realHSCombination, Fintype.sum_sum_type,
    preparedMomentCoefficients, preparedMomentBasis, prepared_family_factor_column]

/-- All four first-quadrature images are constructed and verified on columns. -/
theorem prepared_output_quadrature_domains
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (hU : ∀ (y : FockSpace (ℕ × ℕ)) (Y : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ)),
      (∀ i, HasQuadratureImage i y (Y i)) → ∀ i,
      HasQuadratureImage i (U y) (U (∑ k, (S i k : ℂ) • Y k)))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (n : ℝ) (hn : 0 < n) (i : TwoModeQuadratureIndex) (p : ℕ × ℕ) :
    HasQuadratureImage i (preparedSourceFactor U sigma n (ket p))
      (preparedOutputQuadratures U sigma he n S i (ket p)) := by
  have hsys (j : Fin 2) : HasQuadratureImage (0,j)
      (preparedSourceFactor U sigma n (ket p))
      (preparedOutputQuadratures U sigma he n S (0,j) (ket p)) := by
    rw [prepared_quadrature_column_system U sigma he n S j p,
      preparedSourceFactor, prepared_family_factor_column]
    exact prepared_system_graph U S hU _ _ (tmsv_quadrature_domains hn) _ _
      (fun k => one_mode_quadrature_sqrt_domain sigma.operator sigma.positive he k (ket p.1)) j p.2
  have href (j : Fin 2) : HasQuadratureImage (1,j)
      (preparedSourceFactor U sigma n (ket p))
      (preparedOutputQuadratures U sigma he n S (1,j) (ket p)) := by
    rw [prepared_quadrature_column_reference U sigma he n S j p,
      preparedSourceFactor, prepared_family_factor_column]
    exact prepared_reference_graph U (CFC.sqrt sigma.operator (ket p.1)) j
      (tmsv_quadrature_domains hn (1,j)) p.2
  rcases i with ⟨i,j⟩
  fin_cases i
  · exact hsys j
  · exact href j

/-- Reduced-output energy is a conclusion of the explicit factor construction. -/
theorem prepared_source_finite_energy_and_gram
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (hU : ∀ (y : FockSpace (ℕ × ℕ)) (Y : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ)),
      (∀ i, HasQuadratureImage i y (Y i)) → ∀ i,
      HasQuadratureImage i (U y) (U (∑ k, (S i k : ℂ) • Y k)))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy ((densityPreparedChannel U sigma).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((densityPreparedChannel U sigma).sourceTMSVOutput n hn).val
        (purificationMean (preparedSourceFactor U sigma n) (preparedOutputQuadratures U sigma he n S))
        (purificationCovariance (preparedSourceFactor U sigma n) (preparedOutputQuadratures U sigma he n S)) :=
  FockChannel.source_tmsv_purification_moments _ n hn _ (prepared_source_factor_hs U sigma n)
    (prepared_source_factorization U sigma n hn) _
    (prepared_output_quadratures_hs U sigma he n S)
    (prepared_output_quadrature_domains U S hU sigma he n hn)

end Inflation.Bosonic

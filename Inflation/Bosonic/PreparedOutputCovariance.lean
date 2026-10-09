import Inflation.Bosonic.PreparedOutputFactors

/-! Evaluated means and all covariance entries of the original reduced TMSV
output. Environmental moments use its actual square-root Hilbert--Schmidt Gram. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

def oneModeMean (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (j : Fin 2) : ℝ :=
  (fockHSInner (CFC.sqrt sigma.operator)
    (oneModeQuadratureOnSqrt sigma.operator sigma.positive he j)).re

def oneModeRawGram (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (j k : Fin 2) : ℝ :=
  (fockHSInner (oneModeQuadratureOnSqrt sigma.operator sigma.positive he j)
    (oneModeQuadratureOnSqrt sigma.operator sigma.positive he k)).re

def oneModeCovariance (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (j k : Fin 2) : ℝ := oneModeRawGram sigma he j k - oneModeMean sigma he j * oneModeMean sigma he k

lemma source_tmsv_vector_inner_self (n : ℝ) (hn : 0 < n) :
    inner ℂ (sourceTMSVVector n) (sourceTMSVVector n) = 1 := by
  rw [fock_inner_self, sourceTMSVVector, (tmsv_state_normalized (tmsv_parameter_range hn).1.le
    (tmsv_parameter_range hn).2).1]
  norm_num

lemma source_tmsv_reverse_mean_zero (n : ℝ) (hn : 0 < n) (i : TwoModeQuadratureIndex) :
    inner ℂ (tmsvQuadratureVector n i) (sourceTMSVVector n) = 0 := by
  rw [← inner_conj_symm, tmsv_quadrature_mean_zero hn]
  simp

def preparedBasisMean (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator) :
    PreparedMomentIndex → ℝ
  | Sum.inl _ => 0
  | Sum.inr j => oneModeMean sigma he j

def preparedBasisRawGram (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (n : ℝ) : PreparedMomentIndex → PreparedMomentIndex → ℝ
  | Sum.inl i, Sum.inl j => tmsvActualCovariance n i j
  | Sum.inr i, Sum.inr j => oneModeRawGram sigma he i j
  | _, _ => 0

lemma prepared_basis_mean_evaluated
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (n : ℝ) (hn : 0 < n) (i : PreparedMomentIndex) :
    (fockHSInner (preparedSourceFactor U sigma n) (preparedMomentBasis U sigma he n i)).re =
      preparedBasisMean sigma he i := by
  cases i <;> simp only [preparedSourceFactor, preparedMomentBasis,
    prepared_family_factor_gram, tmsv_quadrature_mean_zero hn,
    source_tmsv_vector_inner_self n hn, zero_mul, one_mul, Complex.zero_re,
    preparedBasisMean, oneModeMean]

lemma prepared_basis_gram_evaluated
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (n : ℝ) (hn : 0 < n) (i j : PreparedMomentIndex) :
    (fockHSInner (preparedMomentBasis U sigma he n i) (preparedMomentBasis U sigma he n j)).re =
      preparedBasisRawGram sigma he n i j := by
  cases i <;> cases j <;>
    simp only [preparedMomentBasis, prepared_family_factor_gram,
      tmsv_quadrature_mean_zero hn, source_tmsv_reverse_mean_zero n hn,
      source_tmsv_vector_inner_self n hn, density_sqrt_hs_inner sigma,
      zero_mul, one_mul, mul_one, Complex.zero_re,
      preparedBasisRawGram, tmsvActualCovariance, oneModeRawGram]

def preparedSourceMean
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) (d : Fin 2 → ℝ)
    (i : TwoModeQuadratureIndex) : ℝ := if i.1 = 0 then ∑ k, S i (1,k) * d k else 0

def preparedSourceCovariance
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) (V : Fin 2 → Fin 2 → ℝ)
    (n : ℝ) (i j : TwoModeQuadratureIndex) : ℝ :=
  if i.1 = 0 then
    if j.1 = 0 then
      (n+1/2) * (∑ k : Fin 2, S i (0,k) * S j (0,k)) +
        ∑ k, ∑ l, S i (1,k) * V k l * S j (1,l)
    else Real.sqrt (n*(n+1)) * S i (0,j.2) * (if j.2 = 0 then 1 else -1)
  else if j.1 = 0 then
    Real.sqrt (n*(n+1)) * S j (0,i.2) * (if i.2 = 0 then 1 else -1)
  else if i.2 = j.2 then n+1/2 else 0

lemma prepared_source_mean_evaluated
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (n : ℝ) (hn : 0 < n) (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) :
    purificationMean (preparedSourceFactor U sigma n) (preparedOutputQuadratures U sigma he n S) =
      preparedSourceMean S (oneModeMean sigma he) := by
  funext i
  rw [purificationMean, preparedOutputQuadratures, real_hs_combination_inner _ _ _
    (prepared_source_factor_hs U sigma n) (prepared_moment_basis_hs U sigma he n), Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    prepared_basis_mean_evaluated U sigma he n hn, Fintype.sum_sum_type,
    preparedMomentCoefficients, preparedBasisMean, mul_zero, Finset.sum_const_zero, zero_add]
  rcases i with ⟨i,j⟩
  fin_cases i <;> simp [preparedSourceMean]

/-- Every matrix entry is obtained from the convergent complex Gram identities. -/
lemma prepared_source_covariance_evaluated
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (n : ℝ) (hn : 0 < n) (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) :
    purificationCovariance (preparedSourceFactor U sigma n) (preparedOutputQuadratures U sigma he n S) =
      preparedSourceCovariance S (oneModeCovariance sigma he) n := by
  funext i j
  unfold purificationCovariance
  rw [prepared_source_mean_evaluated U sigma he n hn S]
  change (fockHSInner
    (realHSCombination (preparedMomentCoefficients S i) (preparedMomentBasis U sigma he n))
    (realHSCombination (preparedMomentCoefficients S j) (preparedMomentBasis U sigma he n))).re - _ = _
  rw [real_hs_combination_gram _ _ _ (prepared_moment_basis_hs U sigma he n)]
  simp only [prepared_basis_gram_evaluated U sigma he n hn]
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      preparedMomentCoefficients, preparedBasisRawGram, tmsv_actual_covariance_entries hn,
      preparedSourceMean, preparedSourceCovariance, oneModeCovariance] <;> ring

/-- The original reduced output receives finite energy and the full block covariance.
The only dynamical input is the actual U's graph action on its original common domain. -/
theorem prepared_source_covariance_from_graph
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (hU : ∀ (y : FockSpace (ℕ × ℕ)) (Y : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ)),
      (∀ i, HasQuadratureImage i y (Y i)) → ∀ i,
      HasQuadratureImage i (U y) (U (∑ k, (S i k : ℂ) • Y k)))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy ((densityPreparedChannel U sigma).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((densityPreparedChannel U sigma).sourceTMSVOutput n hn).val
        (preparedSourceMean S (oneModeMean sigma he))
        (preparedSourceCovariance S (oneModeCovariance sigma he) n) := by
  have h := prepared_source_finite_energy_and_gram U S hU sigma he n hn
  rw [prepared_source_mean_evaluated U sigma he n hn S,
    prepared_source_covariance_evaluated U sigma he n hn S] at h
  exact h

/-- A bounded Weyl law suffices. No output energy, covariance, or graph premise. -/
theorem prepared_source_covariance_from_weyl
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (hW : ∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
      jointWeyl a (U x) = U (jointWeyl (jointWeylPullback S a) x))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy ((densityPreparedChannel U sigma).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((densityPreparedChannel U sigma).sourceTMSVOutput n hn).val
        (preparedSourceMean S (oneModeMean sigma he))
        (preparedSourceCovariance S (oneModeCovariance sigma he) n) := by
  apply prepared_source_covariance_from_graph U S _ sigma he n hn
  intro y Y hY i
  have h := unitary_graph_action_of_weyl_intertwining U S (fun _ => 0)
    (by simpa only [mul_zero, Finset.sum_const_zero, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_smul] using hW) y Y hY i
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using h

end Inflation.Bosonic

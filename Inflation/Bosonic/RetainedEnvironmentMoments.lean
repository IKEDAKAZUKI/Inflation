import Inflation.Bosonic.PreparedOutputCovariance

/-! Finite energy of the same retained environmental marginal, followed by
moments of the same replacement channel. The reference preparation is preserved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

lemma partial_trace_finite_one_mode_energy (rho : FockTraceClass (ℕ × ℕ))
    (hp : 0 ≤ rho.val) (he : HasFiniteFockEnergy rho.val) :
    HasFiniteOneModeEnergy (partialTrace rho).val := by
  have hs : Summable (fun p : ℕ × ℕ => ((p.1 : ℝ)+1) * fockDiagonal rho.val p) := by
    apply he.of_nonneg_of_le (fun p => mul_nonneg (by positivity) (fock_diagonal_nonneg hp p))
    intro p
    apply mul_le_mul_of_nonneg_right _ (fock_diagonal_nonneg hp p)
    unfold fockEnergyWeight
    linarith [show (0 : ℝ) ≤ (p.2 : ℝ) by positivity]
  have hf (k : ℕ) : HasSum (fun e : ℕ => ((k : ℝ)+1) * fockDiagonal rho.val (k,e))
      (((k : ℝ)+1) * fockDiagonal (partialTrace rho).val k) := by
    exact (Complex.reCLM.hasSum (partial_trace_coefficient rho k k)).mul_left ((k : ℝ)+1)
  exact (hs.hasSum.prod_fiberwise hf).summable

lemma fock_swap_adjoint_ket (s e : ℕ) :
    (fockSwap.toLinearIsometry.toContinuousLinearMap : FockOperator (ℕ × ℕ)).adjoint
      (ket (s,e)) = ket (e,s) := by
  apply fock_vector_ext_inner_ket
  rintro ⟨a,b⟩
  rw [ContinuousLinearMap.adjoint_inner_left, ket_inner]
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    fock_swap_apply, ket_apply, inner_ket]
  simp [Prod.mk.injEq, eq_comm, and_comm]

lemma swap_factors_diagonal (rho : FockTraceClass (ℕ × ℕ)) (s e : ℕ) :
    fockDiagonal (swapFactors rho).val (s,e) = fockDiagonal rho.val (e,s) := by
  unfold fockDiagonal swapFactors isometryPush
  rw [sandwich_val]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, fock_swap_adjoint_ket]

lemma swap_factors_finite_energy (rho : FockTraceClass (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.val) : HasFiniteFockEnergy (swapFactors rho).val := by
  have hs := (Equiv.prodComm ℕ ℕ).summable_iff.mpr he
  change Summable (fun p : ℕ × ℕ => fockEnergyWeight p * fockDiagonal (swapFactors rho).val p)
  have hfun : (fun p : ℕ × ℕ => fockEnergyWeight p * fockDiagonal (swapFactors rho).val p) =
      fun p : ℕ × ℕ => fockEnergyWeight (p.2,p.1) * fockDiagonal rho.val (p.2,p.1) := by
    funext p
    rw [swap_factors_diagonal]
    congr 1
    unfold fockEnergyWeight
    ring
  rw [hfun]
  exact hs

/-- The retained state is the actual marginal of the given reference density. -/
def retainedEnvironmentDensity (reference : FockDensity (ℕ × ℕ)) : FockDensity ℕ :=
  ⟨(retainedEnvironment (ofDensity reference)).val,
    (retainedEnvironment (ofDensity reference)).property,
    (retained_environment_density (ofDensity reference) ⟨reference.positive,reference.trace_one⟩).1,
    (retained_environment_density (ofDensity reference) ⟨reference.positive,reference.trace_one⟩).2⟩

/-- Marginal finite energy follows from the unchanged reference preparation. -/
theorem retained_environment_finite_energy (reference : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy reference.operator) :
    HasFiniteOneModeEnergy (retainedEnvironmentDensity reference).operator :=
  partial_trace_finite_one_mode_energy (swapFactors (ofDensity reference))
    (sandwich_nonneg _ _ reference.positive) (swap_factors_finite_energy (ofDensity reference) he)

/-- Output energy and all sixteen moments for the same retained-environment channel. -/
theorem retained_source_covariance_from_weyl
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (hW : ∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
      jointWeyl a (U x) = U (jointWeyl (jointWeylPullback S a) x))
    (reference : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy reference.operator)
    (n : ℝ) (hn : 0 < n) :
    let sigma := retainedEnvironmentDensity reference
    let hsigma := retained_environment_finite_energy reference he
    let C := retainedDilation U (ofDensity reference) ⟨reference.positive,reference.trace_one⟩
    HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val
        (preparedSourceMean S (oneModeMean sigma hsigma))
        (preparedSourceCovariance S (oneModeCovariance sigma hsigma) n) :=
  prepared_source_covariance_from_weyl U S hW (retainedEnvironmentDensity reference)
    (retained_environment_finite_energy reference he) n hn

end Inflation.Bosonic

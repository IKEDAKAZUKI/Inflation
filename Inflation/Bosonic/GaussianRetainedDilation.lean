import Inflation.Bosonic.SymplecticDilation

/-! The actual retained entropy marginal has the Gaussian characteristic of
the original reference covariance block. This yields X=A and Y=B V_E B^T on
all complex trace-class inputs of the same MS replacement channel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

theorem retained_environment_tensor_pairing (A : FockOperator ℕ)
    (T : FockTraceClass (ℕ × ℕ)) :
    boundedPairing A (retainedEnvironment T)=boundedPairing (fockTensorOperator 1 A) T := by
  have he : (partialTrace.comp swapFactors : FockTraceClass (ℕ × ℕ) →L[ℂ] FockTraceClass ℕ)=
      weightedReference (1 : FockOperator ℕ) := by
    apply trace_map_ext_matrix_units
    rintro ⟨i,e⟩ ⟨j,f⟩
    rw [← fock_product_kets i e,← fock_product_kets j f]
    simp only [ContinuousLinearMap.comp_apply,swap_factors_rankOne,fock_swap_product,
      partial_trace_product_dyad,weighted_reference_product_dyad,ContinuousLinearMap.one_apply]
  change ((boundedPairing A).comp (partialTrace.comp swapFactors)) T=_
  rw [he,weighted_reference_pairing]

theorem original_retained_covariance_form (V : JointPhaseMatrix) (xi : WeylSpace) :
    jointQuadraticForm V (pairedWeylDirection 0 xi)=oneCovarianceForm (block22 V) xi := by
  simp [jointQuadraticForm,pairedWeylDirection,oneCovarianceForm,block22,
    Fintype.sum_prod_type,Fin.sum_univ_two]

theorem actual_retained_gaussian_characteristic (rho : FockDensity (ℕ × ℕ))
    (V : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)) (xi : WeylSpace) :
    actualWeylCharacteristic (retainedEnvironment (ofDensity rho)) xi=
      Complex.exp ((-oneCovarianceForm (block22 V) xi/2 : ℝ):ℂ) := by
  rw [actual_weyl_characteristic_pairing,retained_environment_tensor_pairing]
  have hz : weyl (0 : WeylSpace)=(1 : FockOperator ℕ) := by
    have ha : weylAmplitude (0 : WeylSpace)=0 := by simp [weylAmplitude]
    rw [weyl,ha,displacement_zero]
    rfl
  rw [← hz,← paired_weyl_operator]
  change densityWeylCharacteristic rho (pairedWeylDirection 0 xi)=_
  rw [hW,original_retained_covariance_form]

theorem original_weyl_pullback_bridge (A : Mat2) (xi : WeylSpace) :
    weylPullback A xi=oneWeylPullback A xi := by
  ext j
  fin_cases j <;> simp [weylPullback,oneWeylPullback,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm]

theorem actual_gaussian_retained_dilation (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) (rho : FockDensity (ℕ × ℕ)) (V : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)) :
    ActualGaussianWeylLaw (retainedDilation U (ofDensity rho) ⟨rho.positive,rho.trace_one⟩)
      (systemBlock S) (msChannelNoise (environmentBlock S) (block22 V)) := by
  intro T xi
  change actualWeylCharacteristic
    ((retainedDilation U (ofDensity rho) ⟨rho.positive,rho.trace_one⟩).map T) xi=
      Complex.exp ((-oneCovarianceForm (environmentBlock S*block22 V*(environmentBlock S).transpose) xi/2 : ℝ):ℂ)*
        actualWeylCharacteristic T (oneWeylPullback (systemBlock S) xi)
  rw [original_implemented_replacement_weyl U S hU rho,
    actual_retained_gaussian_characteristic rho V hW,original_weyl_pullback_bridge,
    original_weyl_pullback_bridge]
  simp only [Mat2.transpose]
  rw [one_covariance_form_congruence,mul_comm]

theorem actual_pure_environment_dilation (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) :
    ActualGaussianWeylLaw (preparedDilation U numberVacuum number_vacuum_density)
      (systemBlock S) (msChannelNoise (environmentBlock S) ((1/2 : ℝ) • (1 : Mat2))) := by
  intro T xi
  change actualWeylCharacteristic ((preparedDilation U numberVacuum number_vacuum_density).map T) xi=
    Complex.exp ((-oneCovarianceForm
      (environmentBlock S*((1/2 : ℝ) • (1 : Mat2))*(environmentBlock S).transpose) xi/2 : ℝ):ℂ)*
        actualWeylCharacteristic T (oneWeylPullback (systemBlock S) xi)
  rw [prepared_dilation_weyl_law U numberVacuum number_vacuum_density (systemBlock S)
    (environmentBlock S) (original_implemented_block_weyl U S hU),original_weyl_pullback_bridge,
    original_weyl_pullback_bridge]
  have hv (eta : WeylSpace) : actualWeylCharacteristic numberVacuum eta=Complex.exp ((-‖eta‖^2/4 : ℝ):ℂ) :=
    number_vacuum_weyl eta
  rw [hv]
  simp only [Mat2.transpose]
  rw [one_covariance_form_congruence,one_covariance_form_scalar,mul_comm]
  congr 1
  congr 1
  push_cast
  ring

/-- Original Eq. ms_channel_characteristic for the original MS replacement.
Its noise uses the same reference density's environment block at preparation. -/
theorem ms_original_gaussian_replacement_law {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x t : MSTailScale r ell) :
    let W := msCanonicalW (m2 := m2) hr he hs
    let S := fundamentalFlow W x.val t.val
    ActualGaussianWeylLaw (msReplacementChannel (m2 := m2) hr he hs x t)
      (systemBlock S) (msChannelNoise (environmentBlock S)
        (block22 (symplecticVacuumCovariance (W t.val)))) :=
  actual_gaussian_retained_dilation _ _ (ms_hilbert_propagator_implements hr he hs x t)
    (msBDReference hr he hs t) _ (ms_bd_reference_characteristic hr he hs t)

theorem ms_original_pure_environment_law {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x t : MSTailScale r ell) :
    let S := fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val t.val
    ActualGaussianWeylLaw (msPureEnvironmentChannel (m2 := m2) hr he hs x t)
      (systemBlock S) (msChannelNoise (environmentBlock S) ((1/2 : ℝ) • (1 : Mat2))) :=
  actual_pure_environment_dilation _ _ (ms_hilbert_propagator_implements hr he hs x t)

end Inflation.Bosonic

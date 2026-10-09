import Mukanov.Bosonic.OneModePurity
import Mukanov.Bosonic.GaussianRetainedDilation
import Mukanov.Bosonic.PhysicalCovariancePositive

/-! Original system and retained entropy marginal purity as actual traces. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass
open scoped ComplexOrder

theorem original_covariance_system_block_positive (V : JointPhaseMatrix) (hV : V.PosDef) :
    (block11 V).PosDef := by
  change (V.submatrix (fun i : Fin 2 => (0,i)) (fun i : Fin 2 => (0,i))).PosDef
  exact hV.submatrix (fun _ _ h => congrArg Prod.snd h)

theorem original_covariance_environment_block_positive (V : JointPhaseMatrix) (hV : V.PosDef) :
    (block22 V).PosDef := by
  change (V.submatrix (fun i : Fin 2 => (1,i)) (fun i : Fin 2 => (1,i))).PosDef
  exact hV.submatrix (fun _ _ h => congrArg Prod.snd h)

theorem original_system_covariance_form (V : JointPhaseMatrix) (xi : WeylSpace) :
    jointQuadraticForm V (systemWeylDirection xi)=oneCovarianceForm (block11 V) xi := by
  simp [jointQuadraticForm,systemWeylDirection,oneCovarianceForm,block11,
    Fintype.sum_prod_type,Fin.sum_univ_two]

theorem system_marginal_tensor_pairing (A : FockOperator ℕ) (T : FockTraceClass (ℕ × ℕ)) :
    boundedPairing A (partialTrace T)=boundedPairing (fockTensorOperator A 1) T := by
  have he : (boundedPairing A).comp partialTrace=boundedPairing (fockTensorOperator A (1 : FockOperator ℕ)) := by
    apply trace_map_ext_matrix_units
    rintro ⟨i,e⟩ ⟨j,f⟩
    rw [← fock_product_kets i e,← fock_product_kets j f]
    simp only [ContinuousLinearMap.comp_apply,partial_trace_product_dyad,map_smul,
      boundedPairing,sandwich_rankOne,ContinuousLinearMap.adjoint_one,ContinuousLinearMap.one_apply,
      rankOneOp_trace,fock_tensor_product,fock_product_inner,smul_eq_mul]
    ring
  exact congrArg (fun L : FockTraceClass (ℕ × ℕ) →L[ℂ] ℂ => L T) he

theorem actual_system_marginal_gaussian_characteristic (rho : FockDensity (ℕ × ℕ))
    (V : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)) (xi : WeylSpace) :
    fockTrace ((partialTraceDensity rho).operator*weyl xi)=
      Complex.exp ((-oneCovarianceForm (block11 V) xi/2 : ℝ):ℂ) := by
  change actualWeylCharacteristic (partialTrace (ofDensity rho)) xi=_
  rw [actual_weyl_characteristic_pairing]
  rw [system_marginal_tensor_pairing,← original_system_weyl_tensor]
  change densityWeylCharacteristic rho (systemWeylDirection xi)=_
  rw [hW,original_system_covariance_form]

/-- Same actual curvature marginal of the original reference density. -/
theorem actual_reference_curvature_purity (rho : FockDensity (ℕ × ℕ)) (V : JointPhaseMatrix)
    (hV : V.PosDef)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)) :
    IsFockTraceClass ((partialTraceDensity rho).operator*(partialTraceDensity rho).operator) ∧
      fockTrace ((partialTraceDensity rho).operator*(partialTraceDensity rho).operator)=
        ((1/(2*Real.sqrt (Matrix.det (block11 V))):ℝ):ℂ) :=
  actual_one_mode_gaussian_purity _ _ (original_covariance_system_block_positive V hV)
    (actual_system_marginal_gaussian_characteristic rho V hW)

/-- Same actual retained entropy marginal of the original reference density. -/
theorem actual_reference_entropy_purity (rho : FockDensity (ℕ × ℕ)) (V : JointPhaseMatrix)
    (hV : V.PosDef)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)) :
    IsFockTraceClass ((retainedEnvironmentDensity rho).operator*(retainedEnvironmentDensity rho).operator) ∧
      fockTrace ((retainedEnvironmentDensity rho).operator*(retainedEnvironmentDensity rho).operator)=
        ((1/(2*Real.sqrt (Matrix.det (block22 V))):ℝ):ℂ) :=
  actual_one_mode_gaussian_purity _ _ (original_covariance_environment_block_positive V hV)
    (actual_retained_gaussian_characteristic rho V hW)

/-- Original MS reference curvature purity, computed as its actual operator trace. -/
theorem ms_original_reference_curvature_purity {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x : MSTailScale r ell) :
    let rho := msBDReference (m2 := m2) hr he hs x
    let V := symplecticVacuumCovariance (msCanonicalW (m2 := m2) hr he hs x.val)
    IsFockTraceClass ((partialTraceDensity rho).operator*(partialTraceDensity rho).operator) ∧
      fockTrace ((partialTraceDensity rho).operator*(partialTraceDensity rho).operator)=
        ((1/(2*Real.sqrt (Matrix.det (block11 V))):ℝ):ℂ) :=
  actual_reference_curvature_purity _ _
    (mixed_fock_covariance_posDef _ (ms_bd_reference_moments hr he hs x).1
      (ms_bd_reference_moments hr he hs x).2) (ms_bd_reference_characteristic hr he hs x)

/-- The same retained MS entropy state has its original one-mode trace purity. -/
theorem ms_original_reference_entropy_purity {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x : MSTailScale r ell) :
    let sigma := msRetainedEntropyDensity (m2 := m2) hr he hs x
    let V := symplecticVacuumCovariance (msCanonicalW (m2 := m2) hr he hs x.val)
    IsFockTraceClass (sigma.operator*sigma.operator) ∧
      fockTrace (sigma.operator*sigma.operator)=
        ((1/(2*Real.sqrt (Matrix.det (block22 V))):ℝ):ℂ) :=
  actual_reference_entropy_purity _ _
    (mixed_fock_covariance_posDef _ (ms_bd_reference_moments hr he hs x).1
      (ms_bd_reference_moments hr he hs x).2) (ms_bd_reference_characteristic hr he hs x)

/-- Original finite-surface preparation is retained in the curvature purity trace. -/
theorem ms_finite_surface_reference_curvature_purity {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x initial : MSTailScale r ell) :
    let rho := msFiniteSurfaceReference (m2 := m2) hr he hs x initial
    let V := symplecticVacuumCovariance
      (fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val initial.val)
    IsFockTraceClass ((partialTraceDensity rho).operator*(partialTraceDensity rho).operator) ∧
      fockTrace ((partialTraceDensity rho).operator*(partialTraceDensity rho).operator)=
        ((1/(2*Real.sqrt (Matrix.det (block11 V))):ℝ):ℂ) :=
  actual_reference_curvature_purity _ _
    (mixed_fock_covariance_posDef _ (ms_finite_surface_reference_moments hr he hs x initial).1
      (ms_finite_surface_reference_moments hr he hs x initial).2)
    (implemented_reference_characteristic _ _ (ms_hilbert_propagator_implements hr he hs x initial))

end Mukanov.Bosonic

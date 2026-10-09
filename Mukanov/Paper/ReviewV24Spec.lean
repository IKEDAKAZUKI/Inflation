import Mukanov.Paper.OperatorSourceBridge
import Mukanov.Bosonic.SignedDiagonal
import Mukanov.MS.SharpMatrixTail
import Mukanov.MS.UniformParameterBounds

/-! Independent source-facing v24 contracts. Each target states a literal
actual-operator or original-kernel property. The normal-channel result includes
arbitrary unitary implementations and a concrete all-reference phase family;
it does not silently replace arbitrary noisy Gaussian channels by that family.
General trace-class triangle/ideal/completeness and full-paper EB remain separate. -/
namespace Mukanov.PaperSpecV24
open Filter Topology Set MeasureTheory InnerProductSpace Bosonic
open scoped Matrix.Norms.L2Operator ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

/-- The raw selector's domain is explicit, its extended value preserves
infinity, and the actual finite trace norm is faithful and basis independent. -/
def OriginalTraceDomain : Prop :=
  (¬IsFockTraceClass (1 : FockOperator ℕ)) ∧
  fockTraceNorm (1 : FockOperator ℕ)=0 ∧ extendedFockTraceNorm (1 : FockOperator ℕ)=∞ ∧
  (∀ (ι : Type) (T : FockOperator ι),
    (extendedFockTraceNorm T≠∞ ↔ IsFockTraceClass T) ∧
    (∀ ht : IsFockTraceClass T,
      FockTraceClass.traceNorm (⟨T,ht⟩ : FockTraceClass ι)=fockTraceNorm T ∧
      ‖T‖≤fockTraceNorm T ∧ (fockTraceNorm T=0 ↔ T=0) ∧
      ∀ (κ : Type) (b : HilbertBasis κ ℂ (FockSpace ι)),
        Summable (fun j=>(inner ℂ (b j) (CFC.abs T (b j))).re) ∧
        (∑' j,(inner ℂ (b j) (CFC.abs T (b j))).re)=fockTraceNorm T)) ∧
  (∀ (ι : Type) (T : FockOperator ι),IsSelfAdjoint T → IsFockTraceClass T → fockTrace T=1 →
    1≤fockTraceNorm T ∧ (fockTraceNorm T=1 ↔ 0≤T) ∧
    (Real.log (fockTraceNorm T)=0 ↔ 0≤T) ∧ (0<Real.log (fockTraceNorm T) ↔ ¬0≤T))

theorem originalTraceDomain_checked : OriginalTraceDomain := by
  refine ⟨infinite_identity_not_trace_class ℕ,infinite_identity_raw_trace_norm_zero ℕ,
    infinite_identity_extended_trace_norm_top ℕ,?_,?_⟩
  · intro ι T
    refine ⟨extended_trace_norm_finite_iff T,?_⟩
    intro ht
    refine ⟨rfl,fock_operator_norm_le_trace_norm T ht,fock_trace_norm_eq_zero_iff T ht,?_⟩
    intro κ b
    have h := fock_trace_class_basis_independent b T
    exact ⟨h.1.mpr ht,h.2 ht⟩
  · intro ι T hsa ht htr
    have h := selfadjoint_trace_one_norm T hsa ht htr
    have hl := selfadjoint_trace_one_log_norm T hsa ht htr
    exact ⟨h.1,h.2,hl.2.1,hl.2.2⟩

/-- Literal infinite Schmidt input, actual ladder-graph domains and the
existing source covariance, plus the stated ISOTROPIC reference energy.
A general h_S-to-oscillator implementing unitary is not assumed or asserted. -/
def OriginalTMSVCovariance : Prop := ∀ n : ℝ,∀ hn : 0<n,
  let lam := Real.sqrt (n/(n+1))
  let c := fun k : ℕ=>Real.sqrt (1-lam^2)*lam^k
  let psi : FockSpace (ℕ × ℕ) := ∑' k,(c k : ℂ) • ket (k,k)
  (sourceTMSV n hn).operator=rankOne ℂ psi psi ∧ ‖psi‖=1 ∧
  (∃ R : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ),
    (∀ i,HasQuadratureImage i psi (R i)) ∧ (∀ i,inner ℂ psi (R i)=0) ∧
    (∀ i j,tmsvCovariance n i j=(inner ℂ (R i) (R j)).re)) ∧
  HasSum (fun k : ℕ=>(k+1:ℝ)*c k*c (k+1)) (Real.sqrt (n*(n+1))) ∧
  (∀ omega : ℝ,0<omega →
    (omega/2)*((inner ℂ (tmsvQuadratureVector n (0,0)) (tmsvQuadratureVector n (0,0))).re+
      (inner ℂ (tmsvQuadratureVector n (0,1)) (tmsvQuadratureVector n (0,1))).re)-omega/2=n*omega)

theorem originalTMSVCovariance_checked : OriginalTMSVCovariance := by
  intro n hn
  refine ⟨rfl,(tmsv_state_normalized (tmsv_parameter_range hn).1.le (tmsv_parameter_range hn).2).1,
    ⟨tmsvQuadratureVector n,tmsv_quadrature_domains hn,tmsv_quadrature_mean_zero hn,?_⟩,
    source_tmsv_cross_moment_series hn,?_⟩
  · intro i j
    rw [← actual_tmsv_covariance_eq_source hn]
    rfl
  · intro omega ho
    exact source_tmsv_isotropic_excitation_energy hn ho

/-- The CFC absolute value and signed geometric spectrum are not defined
by the desired trace-norm formula. Positivity below half is explicitly excluded. -/
def OriginalSignedSpectralOperator : Prop := ∀ nu : ℝ,0<nu →
  let G : FockOperator ℕ := ∑' k,
    (((2/(2*nu+1))*((2*nu-1)/(2*nu+1))^k : ℝ):ℂ) • matrixUnit k k
  IsSelfAdjoint G ∧ IsFockTraceClass G ∧ fockTrace G=1 ∧
  fockTraceNorm G=max 1 (1/(2*nu)) ∧ (0≤G ↔ 1/2≤nu) ∧
  Real.log (fockTraceNorm G)=max 0 (-Real.log (2*nu))

theorem originalSignedSpectralOperator_checked : OriginalSignedSpectralOperator := by
  intro nu hn
  have h := signed_gaussian_operator_trace_norm hn
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,signed_gaussian_operator_positive_iff hn,
    signed_gaussian_operator_log_norm hn⟩

/-- Actual unitaries produce CP maps at every finite matrix amplification,
normality through supremum preservation, and density maps for arbitrary inputs.
The supplied Hilbert unitary is NOT an unproved physical symplectic lift. -/
def OriginalNormalUnitaryChannel : Prop := ∀ (ι κ : Type)
  (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ),
  ∃ Phi : FockOperator ι →CP FockOperator κ,
    (∀ T x,Phi T x=U (T (U.symm x))) ∧
    (∀ T,IsFockTraceClass T → IsFockTraceClass (Phi T) ∧ fockTraceNorm (Phi T)=fockTraceNorm T) ∧
    (∀ rho : FockDensity ι,0≤Phi rho.operator ∧ IsFockTraceClass (Phi rho.operator) ∧ fockTrace (Phi rho.operator)=1) ∧
    (∀ s A,IsLUB s A → IsLUB (Phi '' s) (Phi A))

theorem originalNormalUnitaryChannel_checked : OriginalNormalUnitaryChannel := by
  intro ι κ U
  refine ⟨fockUnitaryCP U,fun _ _=>rfl,?_,?_,?_⟩
  · intro T ht
    exact ⟨(fock_unitary_trace_class U T).1.mpr ht,(fock_unitary_trace_class U T).2 ht⟩
  · intro rho
    exact ⟨(fockUnitaryDensity U rho).positive,(fockUnitaryDensity U rho).traceClass,
      (fockUnitaryDensity U rho).trace_one⟩
  · exact fock_unitary_preserves_suprema U

/-- The local reference extension is a concrete construction for every
reference index type, preserving reference matrix coefficients exactly. -/
def OriginalAllReferencePhase : Prop := ∀ (ι κ : Type) (u : ι → ℂ) (hu : ∀ i,‖u i‖=1),
  (∀ rho : FockDensity (ι × κ),0≤(fockUnitaryDensity (localPhaseUnitary u hu) rho).operator ∧
    IsFockTraceClass (fockUnitaryDensity (localPhaseUnitary u hu) rho).operator ∧
    fockTrace (fockUnitaryDensity (localPhaseUnitary u hu) rho).operator=1) ∧
  (∀ T : FockOperator (ι × κ),∀ i j k l,
    inner ℂ (ket (i,k)) (fockUnitaryChannel (localPhaseUnitary u hu) T (ket (j,l)))=
      (u i*star (u j))*inner ℂ (ket (i,k)) (T (ket (j,l))))

theorem originalAllReferencePhase_checked : OriginalAllReferencePhase := by
  classical
  intro ι κ u hu
  exact ⟨local_phase_all_reference_density u hu,local_phase_tensor_coefficients u hu⟩

/-- BOTH cutoff limits and actual finite-cutoff relations are present in the
same unitary output theorem. No globally continuous PT is an input. -/
def OriginalActualPhaseOutput : Prop := ∀ n : ℝ,∀ hn : 0<n,∀ z : ℂ,∀ hz : ‖z‖=1,
  let rho := (tmsvPhaseOutput n hn z hz).operator
  let pt := tmsvPhaseOutputPT n z hz
  let lam := Real.sqrt (n/(n+1))
  HasPureFockCovariance rho (fockPhaseSourceOutputCovariance n z) ∧
  HasReferencePartialTranspose rho pt ∧ IsSelfAdjoint pt ∧ IsFockTraceClass pt ∧
  fockTrace pt=1 ∧ ¬0≤pt ∧ fockTraceNorm pt=(1+lam)/(1-lam) ∧ 0<Real.log (fockTraceNorm pt) ∧
  (∀ K,
    fockTrace (tmsvPhaseCutoff n z hz K)=((1-lam^(2*K):ℝ):ℂ) ∧
    HasReferencePartialTranspose (tmsvPhaseCutoff n z hz K) (tmsvPhasePTCutoff n z hz K) ∧
    IsFockTraceClass (rho-tmsvPhaseCutoff n z hz K) ∧ fockTraceNorm (rho-tmsvPhaseCutoff n z hz K)≤2*lam^K ∧
    IsFockTraceClass (pt-tmsvPhasePTCutoff n z hz K) ∧
    fockTraceNorm (pt-tmsvPhasePTCutoff n z hz K)=((1+lam)/(1-lam))*(2*lam^K-lam^(2*K))) ∧
  Tendsto (fun K=>fockTraceNorm (rho-tmsvPhaseCutoff n z hz K)) atTop (𝓝 0) ∧
  Tendsto (fun K=>fockTraceNorm (pt-tmsvPhasePTCutoff n z hz K)) atTop (𝓝 0)

theorem originalActualPhaseOutput_checked : OriginalActualPhaseOutput := by
  intro n hn z hz
  have h := tmsv_phase_output_PT n hn z hz
  have hm := source_tmsv_actual_phase_output n hn z hz
  have hl := tmsv_phase_two_cutoff_limits n hn z hz
  exact ⟨hm.1,hm.2.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,
    tmsv_phase_two_cutoff_bounds n hn z hz,hl.1,hl.2⟩

/-- The actual conditional matrix integral and the unchanged old boundary
have a common inverse-square remainder derived only from physical parameters.
The direct second matrix IBP yields a factor 1/4, stronger than review's safe 1/2. -/
def OriginalActualMSSharp : Prop := ∀ r R xStar X : ℝ,0≤R → |r|≤R → 0<xStar → 0<X →
  ImproperIntegrableAtTop (msDressedOscillation r xStar) X ∧
  ‖improperIntegralAtTop (msDressedOscillation r xStar) X+msBoundaryTerm r xStar X‖≤
    (1+R/2)*(R+1)*(R+4)/(4*X^2)

theorem originalActualMSSharp_checked : OriginalActualMSSharp := by
  intro r R xStar X hR hr hs hX
  have h := ms_actual_matrix_sharp_tail r hs hX
  have hF : msFastConstant r≤1+R/2 := (ms_fast_uniform_bound r).trans (by linarith)
  have h1 : 1+|r|≤R+1 := by linarith
  have h4 : 4+|r|≤R+4 := by linarith
  have hC : msFastConstant r*(1+|r|)*(4+|r|)≤(1+R/2)*(R+1)*(R+4) :=
    mul_le_mul (mul_le_mul hF h1 (by positivity) (by positivity)) h4 (by positivity) (by positivity)
  exact ⟨h.1,h.2.trans (div_le_div_of_nonneg_right hC (by positivity))⟩

end Mukanov.PaperSpecV24

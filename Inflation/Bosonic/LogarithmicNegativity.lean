import Inflation.Bosonic.GaussianPhysicalSpectrum
import Inflation.Bosonic.SourceGaussianCharacteristic
import Inflation.Bosonic.PhysicalCovariance

/-! Exact logarithmic negativity of the same physical source-output partial
transpose, including singular response/noise and coincident symplectic roots. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass Inflation.Sp4

/-- The original PT covariance and original channel construct the diagonalizer.
The source-output PT is the existing number-basis partial transpose. -/
theorem original_source_pt_williamson (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n) :
    ∃ (nu mu : ℝ) (S : JointPhaseMatrix) (U : JointFockUnitary),
      0 < nu ∧ 0 < mu ∧ S*omega4*S.transpose=omega4 ∧
      S*pairedDiagonal nu mu*S.transpose=
        referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n) ∧
      ImplementsJoint U S ∧
      (twoModePush U.symm (C.sourceTMSVOutputPT n hn)).val=signedGaussianPair nu mu ∧
      Real.log ‖C.sourceTMSVOutputPT n hn‖=
        max 0 (-Real.log (2*nu))+max 0 (-Real.log (2*mu)) :=
  actual_trace_class_williamson _ _
    (actual_gaussian_source_covariance_positive C Phi hC hCP n hn).2
    (actual_gaussian_pt_original_covariance_characteristic C Phi.toOneModeGaussianData hC n hn)

/-- Positive density and separately trace-class original partial transpose.
The norm belongs to T itself throughout the proof. -/
theorem actual_partial_transpose_log_norm
    (rho : FockDensity (ℕ × ℕ)) (V : JointPhaseMatrix) (hV : V.PosDef)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ))
    (T : FockTraceClass (ℕ × ℕ)) (hPT : HasReferencePartialTranspose rho.operator T.val) :
    Real.log ‖T‖=max 0 (-Real.log (2*smallestSymplecticFrequency (referencePTCovariance V))) := by
  have hchar (a : JointQuadratureDirection) : boundedPairing (jointWeyl a) T=
      Complex.exp ((-jointQuadraticForm (referencePTCovariance V) a/2 : ℝ):ℂ) := by
    rw [actual_reference_pt_directional_characteristic (ofDensity rho) T hPT a]
    change densityWeylCharacteristic rho (jointWeylPullback referenceMomentumFlip a)=_
    rw [hW,reference_pt_covariance_matrix,joint_quadratic_form_congruence]
  obtain ⟨nu,mu,S,U,hn,hm,hS,hD,hU,hidentified,hlog⟩ :=
    actual_trace_class_williamson T _ (reference_pt_real_covariance_posDef hV) hchar
  have hdet : (1/16 : ℝ) ≤ (nu*mu)^2 := by
    rw [← williamson_original_determinant _ S nu mu hS hD,reference_pt_covariance_det]
    exact (actual_gaussian_density_symplectic_lower_bound rho V hV hW).2
  have hproduct : 1/4 ≤ nu*mu := by nlinarith [mul_pos hn hm]
  rw [hlog,williamson_smallest_frequency _ S nu mu hn hm hS hD,
    physical_pair_log_sum nu mu hn hm hproduct]

/-- Eq. logarithmic_negativity on the original physical source and original X,Y.
No implementing unitary, output moments, PT spectrum, or rank assumptions are inputs. -/
theorem actual_gaussian_source_log_negativity (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n) :
    Real.log ‖C.sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)))) :=
  actual_partial_transpose_log_norm (channelOutputDensity C (sourceTMSV n hn)) _
    (actual_gaussian_source_covariance_positive C Phi hC hCP n hn).1
    (actual_gaussian_output_directional_characteristic C Phi.toOneModeGaussianData hC n hn)
    (C.sourceTMSVOutputPT n hn) (C.source_tmsv_output_pt_domain n hn).2.1

/-- Literal invariant square-root formula with its actual operator norm. -/
theorem actual_gaussian_source_log_negativity_formula
    (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n) :
    let V := referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)
    Real.log ‖C.sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*Real.sqrt ((symplecticDelta V-
        Real.sqrt ((symplecticDelta V)^2-4*Matrix.det V))/2))) :=
  actual_gaussian_source_log_negativity C Phi hC hCP n hn

/-- The same quantitative formula after the original positive-h_S preparation. -/
theorem actual_hamiltonian_source_log_negativity
    (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance
          (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n)))) :=
  actual_gaussian_source_log_negativity _ _ (hamiltonian_input_gaussian_weyl C Phi hC h hh)
    (hamiltonian_input_gaussian_physical Phi hCP h hh) n hn

end Inflation.Bosonic

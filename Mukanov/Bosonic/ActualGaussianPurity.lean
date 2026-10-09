import Mukanov.Bosonic.ActualLogNegativity

/-! Purity as the actual trace of the square of the original Gaussian density.
The summable squared spectrum is proved before trace-class and trace transfer. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass Mukanov.Sp4
open scoped ComplexOrder

theorem signed_gaussian_squared_weight_sum (nu : ℝ) (hn : 0 < nu) :
    HasSum (fun k => (signedGaussianWeight nu k)^2) (1/(2*nu)) := by
  have hr := signed_gaussian_ratio_range hn
  have hrr : (signedGaussianRatio nu)^2 < 1 := by nlinarith
  have hs := (hasSum_geometric_of_lt_one (sq_nonneg (signedGaussianRatio nu)) hrr).mul_left
    ((2/(2*nu+1))^2)
  have hv : ((2/(2*nu+1))^2)/(1-(signedGaussianRatio nu)^2)=1/(2*nu) := by
    apply (div_eq_div_iff (by linarith : 1-(signedGaussianRatio nu)^2 ≠ 0)
      (by positivity : 2*nu ≠ 0)).mpr
    unfold signedGaussianRatio
    field_simp
    ring
  convert! hs using 1
  · funext k
    simp only [signedGaussianWeight,mul_pow]
    rw [← pow_mul,← pow_mul]
    congr 1
    exact congrArg (fun m : ℕ => (signedGaussianRatio nu)^m) (Nat.mul_comm k 2)
  · exact hv.symm

theorem signed_gaussian_pair_square_trace (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu) :
    0 ≤ signedGaussianPair nu mu*signedGaussianPair nu mu ∧
      IsFockTraceClass (signedGaussianPair nu mu*signedGaussianPair nu mu) ∧
      fockTrace (signedGaussianPair nu mu*signedGaussianPair nu mu)=((1/(4*nu*mu):ℝ):ℂ) := by
  let a : ℕ × ℕ → ℝ := fun p => signedGaussianWeight nu p.1*signedGaussianWeight mu p.2
  have ha := summable_mul_of_summable_norm (signed_gaussian_weight_summable hn).norm
    (signed_gaussian_weight_summable hm).norm
  have hs := signed_gaussian_squared_weight_sum nu hn
  have ht := signed_gaussian_squared_weight_sum mu hm
  have hp := summable_mul_of_summable_norm hs.summable.norm ht.summable.norm
  have ha2 : Summable (fun p => (a p)^2) := by simpa only [a,mul_pow] using hp
  have he : signedGaussianPair nu mu*signedGaussianPair nu mu=diagonalOperator (fun p => (a p)^2) := by
    change diagonalOperator a*diagonalOperator a=diagonalOperator (fun p => (a p)^2)
    apply operator_ext_ket
    intro j
    rw [signed_diagonal_ket (fun p => (a p)^2) ha2 j]
    simp only [ContinuousLinearMap.mul_apply,signed_diagonal_ket a ha,map_smul,
      smul_smul,Complex.ofReal_pow,pow_two,Complex.ofReal_mul]
  have hsum : (∑' p, (a p)^2)=1/(4*nu*mu) := by
    simp only [a,mul_pow]
    rw [← hs.summable.tsum_mul_tsum ht.summable hp,hs.tsum_eq,ht.tsum_eq]
    field_simp
    ring
  rw [he]
  refine ⟨diagonal_operator_nonneg _ ha2 (fun p => sq_nonneg (a p)),
    (signed_diagonal_trace_class_norm _ ha2).1,?_⟩
  rw [(signed_diagonal_trace _ ha2).2,hsum]

/-- Two-mode purity is derived from the same density, with no spectral premise. -/
theorem actual_gaussian_density_purity (rho : FockDensity (ℕ × ℕ))
    (V : JointPhaseMatrix) (hV : V.PosDef)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)) :
    IsFockTraceClass (rho.operator*rho.operator) ∧
      fockTrace (rho.operator*rho.operator)=((1/(4*Real.sqrt (Matrix.det V)):ℝ):ℂ) := by
  obtain ⟨nu,mu,S,U,hn,hm,hS,hD,hU,hdiag,_⟩ :=
    actual_trace_class_williamson (ofDensity rho) V hV hW
  rw [two_mode_push_val] at hdiag
  change fockUnitaryChannel U.symm rho.operator=signedGaussianPair nu mu at hdiag
  have he : fockUnitaryChannel U.symm (rho.operator*rho.operator)=
      signedGaussianPair nu mu*signedGaussianPair nu mu := by rw [map_mul,hdiag]
  have hp := signed_gaussian_pair_square_trace nu mu hn hm
  have htc : IsFockTraceClass (rho.operator*rho.operator) := by
    apply (fock_unitary_trace_class U.symm _).1.mp
    rw [he]
    exact hp.2.1
  have hpositive : 0 ≤ rho.operator*rho.operator := by
    have hh := map_nonneg (fockUnitaryChannel U.symm).symm hp.1
    rw [← he,(fockUnitaryChannel U.symm).symm_apply_apply] at hh
    exact hh
  refine ⟨htc,?_⟩
  rw [← fock_unitary_positive_trace U.symm _ hpositive htc,he,hp.2.2,
    williamson_original_determinant V S nu mu hS hD,Real.sqrt_sq_eq_abs,
    abs_of_pos (mul_pos hn hm)]
  simp only [mul_assoc]

/-- Original all-rank channel-output purity, evaluated as an operator trace. -/
theorem actual_gaussian_source_purity (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n) :
    IsFockTraceClass ((C.sourceTMSVOutput n hn).val*(C.sourceTMSVOutput n hn).val) ∧
      fockTrace ((C.sourceTMSVOutput n hn).val*(C.sourceTMSVOutput n hn).val)=
        ((1/(4*Real.sqrt (Matrix.det (tmsvOutputCovariance Phi.toOneModeGaussianData n))):ℝ):ℂ) :=
  actual_gaussian_density_purity (channelOutputDensity C (sourceTMSV n hn)) _
    (actual_gaussian_source_covariance_positive C Phi hC hCP n hn).1
    (actual_gaussian_output_directional_characteristic C Phi.toOneModeGaussianData hC n hn)

end Mukanov.Bosonic

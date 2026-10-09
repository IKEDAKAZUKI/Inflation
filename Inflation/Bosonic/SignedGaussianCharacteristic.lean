import Inflation.Bosonic.SignedDiagonal
import Inflation.Bosonic.CoherentWeights
import Inflation.Bosonic.JointCharacteristic

section


/-! The original signed spectral operator acts on the original infinite
exponential vectors. Its coherent diagonal is derived for arbitrary positive
nu, including the alternating-sign branch below one half. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass MeasureTheory

lemma signed_diagonal_coordinate {ι : Type*} [DecidableEq ι] (a : ι → ℝ)
    (ha : Summable a) (x : FockSpace ι) (j : ι) :
    diagonalOperator a x j = (a j : ℂ) * x j := by
  rw [← ket_inner j, ← ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ (star (diagonalOperator a) (ket j)) x = _
  rw [signed_diagonal_adjoint_ket a ha j,inner_smul_left,ket_inner]
  simp

lemma signed_gaussian_prefactor (nu : ℝ) (hn : 0 < nu) :
    2/(2*nu+1) = 1-signedGaussianRatio nu := by
  have hd : 2*nu+1 ≠ 0 := ne_of_gt (by linarith)
  unfold signedGaussianRatio
  field_simp
  ring

lemma signed_gaussian_decay_positive (nu : ℝ) (hn : 0 < nu) :
    0 < 1-signedGaussianRatio nu := sub_pos.mpr (signed_gaussian_ratio_range hn).2

/-- All coefficients of the actual operator action are fixed by the signed spectrum. -/
theorem signed_gaussian_exponential_action (nu : ℝ) (hn : 0 < nu) (z : ℂ) :
    signedGaussianOperator nu (exponentialVector z) =
      ((1-signedGaussianRatio nu : ℝ):ℂ) • exponentialVector ((signedGaussianRatio nu : ℂ)*z) := by
  apply lp.ext
  funext k
  rw [signedGaussianOperator,signed_diagonal_coordinate _ (signed_gaussian_weight_summable hn)]
  simp only [signedGaussianWeight,signed_gaussian_prefactor nu hn,exponential_vector_apply,
    exponentialCoefficient,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_pow]
  push_cast
  ring

lemma complex_star_mul_norm_square (z : ℂ) : star z*z = ((‖z‖^2 : ℝ):ℂ) := by
  apply Complex.ext <;> simp [Complex.sq_norm,Complex.normSq_apply,Complex.star_def] <;> ring

lemma normalized_coherent_exponential (z : ℂ) :
    normalizedCoherent z = Complex.exp ((-‖z‖^2/2 : ℝ):ℂ) • exponentialVector z := by
  rw [normalizedCoherent,displacement_vacuum]
  simp only [displacementMultiplier,mul_zero,sub_zero,neg_mul,complex_star_mul_norm_square]
  congr 2
  push_cast
  ring

/-- Normalized coherent resolution applies to every complex trace-class input. -/
theorem coherent_weight_operator_pairing (p : ℝ × ℝ) (T : FockTraceClass ℕ) :
    coherentOutcomeWeight p T = (Real.pi : ℂ)⁻¹ *
      inner ℂ (normalizedCoherent (planeAmplitude p))
        (T.val (normalizedCoherent (planeAmplitude p))) := by
  let c := normalizedCoherent (planeAmplitude p)
  let R : FockTraceClass ℕ →L[ℂ] ℂ := (Real.pi : ℂ)⁻¹ •
    ((innerSL ℂ c).comp ((ContinuousLinearMap.apply ℂ (FockSpace ℕ) c).comp toOperator))
  have he : coherentOutcomeWeight p = R := by
    apply trace_map_ext_matrix_units
    intro i j
    rw [coherent_weight_rank_one]
    change coherentCoefficient p (ket i) * star (coherentCoefficient p (ket j)) =
      (Real.pi : ℂ)⁻¹ * inner ℂ c (rankOne ℂ (ket i) (ket j) c)
    simp only [rankOne_apply,inner_smul_right]
    change ((Real.sqrt Real.pi : ℂ)⁻¹ * inner ℂ c (ket i)) *
      star ((Real.sqrt Real.pi : ℂ)⁻¹ * inner ℂ c (ket j)) =
        (Real.pi : ℂ)⁻¹ * (inner ℂ (ket j) c * inner ℂ c (ket i))
    have hc : star (inner ℂ c (ket j)) = inner ℂ (ket j) c := inner_conj_symm _ _
    simp only [star_mul,star_inv,Complex.star_def,map_inv₀,Complex.conj_ofReal] at hc ⊢
    rw [hc]
    have hs : (Real.sqrt Real.pi : ℂ)^2 = (Real.pi : ℂ) := by
      exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    calc
      _ = ((Real.sqrt Real.pi : ℂ)^2)⁻¹ *
        (inner ℂ (ket j) c * inner ℂ c (ket i)) := by
          ring
      _ = _ := by rw [hs]

  exact congrArg (fun L : FockTraceClass ℕ →L[ℂ] ℂ => L T) he

/-- The same trace-class signed operator times the bounded displacement. -/
def signedGaussianDisplaced (nu : ℝ) (hn : 0 < nu) (a : ℂ) : FockTraceClass ℕ :=
  ⟨signedGaussianOperator nu * displacement a,
    (fock_trace_class_right_ideal _ _ (signed_gaussian_operator_trace_norm hn).2.1).1⟩

/-- Exact coherent diagonal, retaining the signed ratio r. -/
theorem signed_gaussian_displaced_coherent_diagonal (nu : ℝ) (hn : 0 < nu) (a z : ℂ) :
    inner ℂ (normalizedCoherent z)
      ((signedGaussianDisplaced nu hn a).val (normalizedCoherent z)) =
      ((1-signedGaussianRatio nu : ℝ):ℂ) *
        Complex.exp (-((1-signedGaussianRatio nu : ℝ):ℂ)*star z*z - star a*a/2 +
          (signedGaussianRatio nu : ℂ)*a*star z-star a*z) := by
  simp only [signedGaussianDisplaced,ContinuousLinearMap.mul_apply,normalized_coherent_exponential,
    map_smul,displacement_exponential,displacedExponential,signed_gaussian_exponential_action nu hn,
    inner_smul_left,inner_smul_right,exponential_vector_inner,displacementMultiplier,
    ← Complex.exp_conj,Complex.conj_ofReal]
  push_cast
  have hz : (‖z‖ : ℂ)^2 = star z*z := by
    simpa only [Complex.ofReal_pow] using (complex_star_mul_norm_square z).symm
  rw [hz]
  calc
    _ = (1-(signedGaussianRatio nu : ℂ)) *
        Complex.exp (-star z*z/2 + (-star z*z/2 + (-star a*a/2-star a*z) +
          star z*((signedGaussianRatio nu : ℂ)*(z+a)))) := by
      simp only [Complex.exp_add]
      ring
    _ = _ := by congr 2 <;> ring

end Inflation.Bosonic

end

end

section


/-! Characteristic function of the SAME signed infinite spectral operator.
The trace-class coherent resolution and a convergent plane integral retain
all nu > 0, including negative odd-number eigenvalues. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass MeasureTheory

lemma signed_gaussian_variance_ratio (nu : ℝ) (hn : 0 < nu) :
    1/2+signedGaussianRatio nu/(1-signedGaussianRatio nu)=nu := by
  rw [← signed_gaussian_prefactor nu hn]
  unfold signedGaussianRatio
  have hd : 2*nu+1 ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

lemma signed_gaussian_outcome_kernel (nu : ℝ) (hn : 0 < nu) (a : ℂ) (p : ℝ × ℝ) :
    coherentOutcomeWeight p (signedGaussianDisplaced nu hn a) =
      (((1-signedGaussianRatio nu : ℝ):ℂ)/(Real.pi : ℂ)) *
        planeGaussian (1-signedGaussianRatio nu) (-star a) ((signedGaussianRatio nu : ℂ)*a)
          (-star a*a/2) p := by
  rw [coherent_weight_operator_pairing,signed_gaussian_displaced_coherent_diagonal nu hn a]
  unfold planeGaussian
  rw [← mul_assoc]
  congr 1
  · ring
  · congr 1
    ring

/-- Full signed-operator trace pairing, computed using an absolutely integrable
coherent kernel. Neither positivity nor a cut-off spectrum is substituted. -/
theorem signed_gaussian_displacement_characteristic (nu : ℝ) (hn : 0 < nu) (a : ℂ) :
    fockTrace (signedGaussianOperator nu * displacement a) =
      Complex.exp ((-nu*‖a‖^2 : ℝ):ℂ) := by
  have hb := signed_gaussian_decay_positive nu hn
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hbc : ((1-signedGaussianRatio nu : ℝ):ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  change trace (signedGaussianDisplaced nu hn a) = _
  rw [← coherent_weight_integral]
  simp_rw [signed_gaussian_outcome_kernel nu hn a]
  rw [integral_const_mul,plane_gaussian_integral _ hb]
  have hf : (((1-signedGaussianRatio nu : ℝ):ℂ)/(Real.pi : ℂ))*
      ((Real.pi : ℂ)/((1-signedGaussianRatio nu : ℝ):ℂ))=1 := by field_simp
  rw [← mul_assoc,hf,one_mul]
  have hv : (1/2 : ℂ)+(signedGaussianRatio nu : ℂ)/((1-signedGaussianRatio nu : ℝ):ℂ)=(nu : ℂ) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (signed_gaussian_variance_ratio nu hn)
    push_cast at h
    simpa only [Complex.ofReal_sub,Complex.ofReal_one] using h
  congr 1
  calc
    _ = -((1/2 : ℂ)+(signedGaussianRatio nu : ℂ)/((1-signedGaussianRatio nu : ℝ):ℂ))*(star a*a) := by ring
    _ = -(nu : ℂ)*(star a*a) := by rw [hv]
    _ = _ := by rw [complex_star_mul_norm_square]; push_cast; ring

/-- Original Weyl coordinates and original vacuum convention, every nu > 0. -/
theorem signed_gaussian_weyl_characteristic (nu : ℝ) (hn : 0 < nu) (xi : WeylSpace) :
    fockTrace (signedGaussianOperator nu * weyl xi) =
      Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ) := by
  rw [weyl,signed_gaussian_displacement_characteristic nu hn]
  have hs : ‖weylAmplitude xi‖^2=‖xi‖^2/2 := by
    have h := (complex_star_mul_norm_square (weylAmplitude xi)).symm.trans (weyl_amplitude_square xi)
    exact_mod_cast h
  rw [hs]
  congr 1
  push_cast
  ring

/-- The reference spectrum and the Weyl characterization name one trace-class operator. -/
def signedGaussianTraceClass (nu : ℝ) (hn : 0 < nu) : FockTraceClass ℕ :=
  ⟨signedGaussianOperator nu,(signed_gaussian_operator_trace_norm hn).2.1⟩

theorem signed_gaussian_bounded_pairing (nu : ℝ) (hn : 0 < nu) (xi : WeylSpace) :
    boundedPairing (weyl xi) (signedGaussianTraceClass nu hn) =
      Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ) := by
  rw [bounded_pairing_apply,trace_cyclic]
  exact signed_gaussian_weyl_characteristic nu hn xi

/-- Every trace-class operator with this signed Gaussian characteristic is
identified with the pre-existing number-basis spectral operator. -/
theorem signed_gaussian_characteristic_unique (nu : ℝ) (hn : 0 < nu) (T : FockTraceClass ℕ)
    (hT : ∀ xi : WeylSpace, fockTrace (T.val*weyl xi)=Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ)) :
    T.val=signedGaussianOperator nu := by
  have he : T=signedGaussianTraceClass nu hn := by
    apply actual_weyl_characteristic_injective
    funext xi
    exact (hT xi).trans (signed_gaussian_weyl_characteristic nu hn xi).symm
  exact congrArg Subtype.val he

/-- The genuine alternating-sign branch is trace one with this characteristic
and strictly larger than unit trace norm. -/
theorem signed_gaussian_subvacuum_indefinite (nu : ℝ) (hn : 0 < nu) (hv : nu < 1/2) :
    fockTrace (signedGaussianOperator nu)=1 ∧
    ¬ 0 ≤ signedGaussianOperator nu ∧
    fockTraceNorm (signedGaussianOperator nu)=1/(2*nu) ∧
    ∀ xi : WeylSpace, fockTrace (signedGaussianOperator nu*weyl xi)=
      Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ) := by
  have ht := signed_gaussian_operator_trace_norm hn
  refine ⟨ht.2.2.1,fun hp => (not_le.mpr hv) ((signed_gaussian_operator_positive_iff hn).mp hp),?_,
    signed_gaussian_weyl_characteristic nu hn⟩
  rw [ht.2.2.2,max_eq_right]
  exact (one_le_div (by positivity)).mpr (by linarith)

end Inflation.Bosonic

end

end

section


/-! The two signed spectral factors have their actual product characteristic.
Characteristic uniqueness identifies this original operator before its already
proved trace norm is applied. No physical-output Williamson identification is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass

lemma fock_tensor_operator_mul {ι κ : Type*} (A C : FockOperator ι) (B D : FockOperator κ) :
    fockTensorOperator A B * fockTensorOperator C D = fockTensorOperator (A*C) (B*D) := by
  classical
  apply operator_ext_ket
  rintro ⟨i,j⟩
  rw [← fock_product_kets i j]
  simp only [ContinuousLinearMap.mul_apply,fock_tensor_product]

lemma fock_tensor_trace_product {ι κ : Type*} (A : FockOperator ι) (B : FockOperator κ)
    (hA : IsFockTraceClass A) (hB : IsFockTraceClass B) :
    fockTrace (fockTensorOperator A B) = fockTrace A * fockTrace B := by
  classical
  have hs := fock_trace_diagonal_summable A hA
  have ht := fock_trace_diagonal_summable B hB
  have hp := summable_mul_of_summable_norm hs.norm ht.norm
  have he (p : ι × κ) : inner ℂ (ket p) (fockTensorOperator A B (ket p)) =
      inner ℂ (ket p.1) (A (ket p.1)) * inner ℂ (ket p.2) (B (ket p.2)) := by
    rw [← fock_product_kets p.1 p.2,fock_tensor_product,fock_product_inner]
  simp only [fockTrace,he]
  exact (hs.tsum_mul_tsum ht hp).symm

/-- Equality in the original number-basis operator space. -/
theorem signed_gaussian_pair_tensor (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu) :
    signedGaussianPair nu mu = fockTensorOperator (signedGaussianOperator nu) (signedGaussianOperator mu) := by
  have hs := signed_gaussian_weight_summable hn
  have ht := signed_gaussian_weight_summable hm
  have hp := summable_mul_of_summable_norm hs.norm ht.norm
  apply operator_ext_ket
  rintro ⟨i,j⟩
  rw [signedGaussianPair,signed_diagonal_ket _ hp,← fock_product_kets i j,fock_tensor_product]
  simp only [signedGaussianOperator,signed_diagonal_ket _ hs,signed_diagonal_ket _ ht,
    fock_product_smul_left,fock_product_smul_right,smul_smul,Complex.ofReal_mul,mul_comm]

/-- Both spectral parameters range over all strictly positive real values. -/
theorem signed_gaussian_pair_weyl_characteristic (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu)
    (xi zeta : WeylSpace) :
    fockTrace (signedGaussianPair nu mu * fockTensorOperator (weyl xi) (weyl zeta)) =
      Complex.exp ((-nu*‖xi‖^2/2-mu*‖zeta‖^2/2 : ℝ):ℂ) := by
  rw [signed_gaussian_pair_tensor nu mu hn hm,fock_tensor_operator_mul,
    fock_tensor_trace_product _ _
      (fock_trace_class_right_ideal _ _ (signed_gaussian_operator_trace_norm hn).2.1).1
      (fock_trace_class_right_ideal _ _ (signed_gaussian_operator_trace_norm hm).2.1).1,
    signed_gaussian_weyl_characteristic nu hn,signed_gaussian_weyl_characteristic mu hm,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

def signedGaussianPairTraceClass (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu) : FockTraceClass (ℕ × ℕ) :=
  ⟨signedGaussianPair nu mu,(signed_gaussian_pair_trace_norm hn hm).2.1⟩

/-- The same Gaussian characteristic determines the same signed spectral pair. -/
theorem signed_gaussian_pair_characteristic_unique (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu)
    (T : FockTraceClass (ℕ × ℕ))
    (hT : ∀ xi zeta : WeylSpace, jointWeylCharacteristic T xi zeta =
      Complex.exp ((-nu*‖xi‖^2/2-mu*‖zeta‖^2/2 : ℝ):ℂ)) : T.val=signedGaussianPair nu mu := by
  have he : T=signedGaussianPairTraceClass nu mu hn hm := by
    apply joint_weyl_characteristic_injective
    funext xi zeta
    rw [hT,joint_weyl_characteristic_trace]
    exact (signed_gaussian_pair_weyl_characteristic nu mu hn hm xi zeta).symm
  exact congrArg Subtype.val he

/-- Identification by the proved characteristic legitimately transfers the
pre-existing exact signed trace norm to this very trace-class operator. -/
theorem signed_gaussian_pair_identified_log_norm (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu)
    (T : FockTraceClass (ℕ × ℕ))
    (hT : ∀ xi zeta : WeylSpace, jointWeylCharacteristic T xi zeta =
      Complex.exp ((-nu*‖xi‖^2/2-mu*‖zeta‖^2/2 : ℝ):ℂ)) :
    Real.log ‖T‖=max 0 (-Real.log (2*nu))+max 0 (-Real.log (2*mu)) := by
  change Real.log (fockTraceNorm T.val)=_
  rw [signed_gaussian_pair_characteristic_unique nu mu hn hm T hT]
  exact signed_gaussian_pair_log_norm hn hm

end Inflation.Bosonic

end

end

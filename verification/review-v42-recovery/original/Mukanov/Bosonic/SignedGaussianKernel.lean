import Mukanov.Bosonic.SignedDiagonal
import Mukanov.Bosonic.CoherentWeights

/-! The original signed spectral operator acts on the original infinite
exponential vectors. Its coherent diagonal is derived for arbitrary positive
nu, including the alternating-sign branch below one half. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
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

end Mukanov.Bosonic

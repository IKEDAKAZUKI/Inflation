import Inflation.Bosonic.CoherentGaussianOutput
import Inflation.Bosonic.ThermalGaussianPrimitives

/-! Characteristic functions of the actual outcome-prepared densities. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

lemma linear_coherent_density_weyl (F : OnePhaseMatrix) (p : ℝ × ℝ) (xi : WeylSpace) :
    fockTrace ((rankOneOp (linearCoherentOutput F p) (linearCoherentOutput F p)).val * weyl xi) =
      Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ) *
        coherentPhase (weylAmplitude (oneWeylPullback F xi)) p := by
  rw [← trace_cyclic]
  change boundedPairing (weyl xi) (rankOneOp (linearCoherentOutput F p) (linearCoherentOutput F p)) = _
  rw [trace_pairing_rank_one_image]
  change inner ℂ (normalizedCoherent (planeAmplitude (linearOutcome F p)))
    (weyl xi (normalizedCoherent (planeAmplitude (linearOutcome F p)))) = _
  rw [normalized_coherent_weyl_expectation,linear_outcome_weyl_phase]

/-- This law belongs to the constructed output density, including its nonzero mean. -/
theorem actual_gaussian_coherent_preparation_weyl (C : FockChannel ℕ ℕ)
    (P Q F : OnePhaseMatrix) (hC : ActualGaussianWeylLaw C P Q) (p : ℝ × ℝ) (xi : WeylSpace) :
    fockTrace ((C.map (rankOneOp (linearCoherentOutput F p) (linearCoherentOutput F p))).val * weyl xi) =
      Complex.exp ((-oneCovarianceForm (Q+P*((1/2:ℝ) • (1 : OnePhaseMatrix))*P.transpose) xi/2 : ℝ):ℂ) *
        coherentPhase (weylAmplitude (oneWeylPullback (P*F) xi)) p := by
  have he : Complex.exp ((-oneCovarianceForm Q xi/2 : ℝ):ℂ) *
      Complex.exp ((-‖oneWeylPullback P xi‖^2/4 : ℝ):ℂ) =
      Complex.exp ((-oneCovarianceForm (Q+P*((1/2:ℝ) • (1 : OnePhaseMatrix))*P.transpose) xi/2 : ℝ):ℂ) := by
    rw [← Complex.exp_add,← Complex.ofReal_add,one_covariance_form_add,
      one_covariance_form_congruence,one_covariance_form_scalar]
    congr 1
    push_cast
    ring
  rw [hC,linear_coherent_density_weyl,← mul_assoc,he,← one_pullback_mul]

lemma prepared_noise_congruence (L P Q : OnePhaseMatrix) :
    L*Q*L.transpose+(L*P)*((1/2:ℝ) • (1 : OnePhaseMatrix))*(L*P).transpose =
      L*(Q+P*((1/2:ℝ) • (1 : OnePhaseMatrix))*P.transpose)*L.transpose := by
  simp only [Matrix.transpose_mul,Matrix.mul_add,Matrix.add_mul,mul_assoc]

lemma amplifier_prepared_noise (G : ℝ) (hG : 1 ≤ G) :
    (((G-1)/2) • (1 : OnePhaseMatrix))+
      (Real.sqrt G • (1 : OnePhaseMatrix))*((1/2:ℝ) • (1 : OnePhaseMatrix))*
        (Real.sqrt G • (1 : OnePhaseMatrix)).transpose =
      (G-1/2) • (1 : OnePhaseMatrix) := by
  have hs : (Real.sqrt G)^2=G := Real.sq_sqrt (by linarith)
  simp only [Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,smul_smul,← add_smul]
  congr 1
  nlinarith [hs]

end Inflation.Bosonic

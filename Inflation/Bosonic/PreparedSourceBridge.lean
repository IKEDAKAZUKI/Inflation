import Inflation.Bosonic.RetainedEnvironmentMoments
import Inflation.Bosonic.CanonicalPPTWitness

/-! The reduced-output formula is identified with the manuscript's existing
X,Y TMSV covariance. No Gaussian assumption is needed for these moments. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

lemma one_mode_covariance_symmetric (sigma : FockDensity ℕ)
    (he : HasFiniteOneModeEnergy sigma.operator) (i j : Fin 2) :
    oneModeCovariance sigma he i j = oneModeCovariance sigma he j i := by
  have h : oneModeRawGram sigma he i j = oneModeRawGram sigma he j i := by
    change (inner ℂ
      (hsColumns _ (one_mode_quadrature_sqrt_hs sigma.operator sigma.positive he i))
      (hsColumns _ (one_mode_quadrature_sqrt_hs sigma.operator sigma.positive he j))).re =
      (inner ℂ
      (hsColumns _ (one_mode_quadrature_sqrt_hs sigma.operator sigma.positive he j))
      (hsColumns _ (one_mode_quadrature_sqrt_hs sigma.operator sigma.positive he i))).re
    exact inner_re_symm (𝕜 := ℂ)
      (hsColumns _ (one_mode_quadrature_sqrt_hs sigma.operator sigma.positive he i))
      (hsColumns _ (one_mode_quadrature_sqrt_hs sigma.operator sigma.positive he j))
  unfold oneModeCovariance
  rw [h]
  ring

/-- X=A and Y=B V_E B^T from the actual environmental moments.
The matrix carrier makes no claim that a non-Gaussian environment is Gaussian. -/
def preparedMomentData
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator) : OneModeGaussianData where
  X := fun i j => S (0,i) (0,j)
  Y := fun i j => ∑ k, ∑ l, S (0,i) (1,k) * oneModeCovariance sigma he k l * S (0,j) (1,l)
  y_symm := by
    ext i j
    change (∑ k, ∑ l, S (0,j) (1,k) * oneModeCovariance sigma he k l * S (0,i) (1,l)) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [one_mode_covariance_symmetric sigma he l k]
    ring

theorem prepared_covariance_original_data
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator) (n : ℝ) :
    preparedSourceCovariance S (oneModeCovariance sigma he) n =
      tmsvOutputCovariance (preparedMomentData S sigma he) n := by
  funext i j
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [preparedSourceCovariance, preparedMomentData, tmsvOutputCovariance, tmsvCovariance,
      tmsvV, tmsvC, fromBlocks, tmsvZ, Mat2.ofEntries, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- Both premises needed by the original actual-output witness are conclusions. -/
theorem prepared_source_original_moments
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (hW : ∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
      jointWeyl a (U x) = U (jointWeyl (jointWeylPullback S a) x))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy ((densityPreparedChannel U sigma).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((densityPreparedChannel U sigma).sourceTMSVOutput n hn).val
        (preparedSourceMean S (oneModeMean sigma he))
        (tmsvOutputCovariance (preparedMomentData S sigma he) n) := by
  have h := prepared_source_covariance_from_weyl U S hW sigma he n hn
  rw [prepared_covariance_original_data] at h
  exact h

/-- The retained marginal and source output are the original trace-class objects. -/
theorem retained_source_original_moments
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
        (tmsvOutputCovariance (preparedMomentData S sigma hsigma) n) :=
  prepared_source_original_moments U S hW (retainedEnvironmentDensity reference)
    (retained_environment_finite_energy reference he) n hn

/-- A positive root-free witness detects the same actual reduced output. -/
theorem prepared_source_npt_of_witness
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (hW : ∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
      jointWeyl a (U x) = U (jointWeyl (jointWeylPullback S a) x))
    (sigma : FockDensity ℕ) (he : HasFiniteOneModeEnergy sigma.operator)
    (n : ℝ) (hn : 0 < n) (hw : 0 < gaussianWitness (preparedMomentData S sigma he)) :
    ¬ 0 ≤ ((densityPreparedChannel U sigma).sourceTMSVOutputPT n hn).val := by
  let C := densityPreparedChannel U sigma
  let out := C.sourceTMSVOutput n hn
  have hd := C.source_tmsv_output_pt_domain n hn
  let rho : FockDensity (ℕ × ℕ) := ⟨out.val,out.property,hd.1.1,hd.1.2⟩
  obtain ⟨heout,hV⟩ := prepared_source_original_moments U S hW sigma he n hn
  exact actual_existing_pt_npt_of_witness rho heout (preparedMomentData S sigma he) hn hV
    (C.sourceTMSVOutputPT n hn).val hd.2.1 hw

end Inflation.Bosonic

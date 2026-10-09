import Mukanov.Bosonic.FiniteTurnCertificates
import Mukanov.FiniteTurn.SignAlgebra
import Mukanov.FiniteTurn.ProfilePositive

/-! Factorizations of derivatives of the SAME original operator observables.
Sign enclosures over specified intervals are separate numerical obligations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass Set
open scoped Matrix.Norms.L2Operator

def finiteTurnXi (p : FiniteTurnParameters) (N : ℝ) : ℝ :=
  curvatureCorrelationFactor (symplecticVacuumCovariance (finiteTurnNFundamental p N))

theorem finite_turn_curvature_slope_factored (p : FiniteTurnParameters) (N : ℝ) :
    finiteTurnCurvatureDetSlope p N=
      2*finiteTurnProfile p.r0 p.Non p.Noff p.width N*finiteTurnXi p N := by
  let V := symplecticVacuumCovariance (finiteTurnNFundamental p N)
  have hs (i j : Phase) : V j i=V i j := by
    dsimp [V,symplecticVacuumCovariance]
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  exact finite_turn_covariance_slope_factored ((1-p.epsilon)*finiteX p.epsilon N)
    (finiteTurnProfile p.r0 p.Non p.Noff p.width N)
    (p.massRatio^2+(finiteTurnProfile p.r0 p.Non p.Noff p.width N)^2) V
    (hs (0,0) (0,1)) (hs (0,0) (1,0)) (hs (0,1) (1,0))

theorem finite_turn_determinant_factored_derivative (p : FiniteTurnParameters) (N : ℝ) :
    HasDerivAt (finiteTurnCurvatureDeterminant p)
      (2*finiteTurnProfile p.r0 p.Non p.Noff p.width N*finiteTurnXi p N) N := by
  rw [← finite_turn_curvature_slope_factored]
  exact finite_turn_curvature_determinant_derivative p N

/-- The trace of the square of the actual curvature density, in the original reference. -/
def finiteTurnOperatorPurity (p : FiniteTurnParameters) (N : ℝ) : ℝ :=
  (fockTrace ((partialTraceDensity (finiteTurnReference p (finiteTurnAtEfold p N))).operator*
    (partialTraceDensity (finiteTurnReference p (finiteTurnAtEfold p N))).operator)).re

theorem finite_turn_operator_purity_factored_derivative (p : FiniteTurnParameters) (N : ℝ) :
    HasDerivAt (finiteTurnOperatorPurity p)
      (-(finiteTurnProfile p.r0 p.Non p.Noff p.width N*finiteTurnXi p N)/
        (2*(Real.sqrt (finiteTurnCurvatureDeterminant p N))^3)) N := by
  have h := finite_turn_original_purity_derivative p N
  rw [finite_turn_curvature_slope_factored] at h
  change HasDerivAt (finiteTurnOperatorPurity p) _ N at h
  convert h using 1 <;> ring

theorem original_purity_derivative_nonpositive_iff (N : ℝ) :
    deriv (finiteTurnOperatorPurity originalFiniteTurn) N ≤ 0 ↔
      0 ≤ finiteTurnXi originalFiniteTurn N := by
  rw [(finite_turn_operator_purity_factored_derivative originalFiniteTurn N).deriv]
  have hr := original_finite_turn_profile_pos N
  have hd := Real.sqrt_pos.mpr (finite_turn_curvature_determinant_positive originalFiniteTurn N)
  have hden : 0<2*(Real.sqrt (finiteTurnCurvatureDeterminant originalFiniteTurn N))^3 := by positivity
  rw [div_le_iff₀ hden]
  simp only [zero_mul,neg_nonpos]
  exact mul_nonneg_iff_of_pos_left hr

theorem finite_turn_reference_determinant_wedge (p : FiniteTurnParameters) (N : ℝ) :
    finiteTurnCurvatureDeterminant p N=
      (1/4:ℝ)*wedgePairing (finiteTurnNFundamental p N) (0,0) (0,1) (0,0) (0,1) :=
  curvature_determinant_wedge _

theorem finite_turn_reference_Xi_wedge (p : FiniteTurnParameters) (N : ℝ) :
    finiteTurnXi p N=
      (1/4:ℝ)*wedgePairing (finiteTurnNFundamental p N) (0,0) (0,1) (0,1) (1,0) :=
  curvature_correlation_wedge _

/-- The response uses the replacement flow F(N) F(N_Lambda)^(-1). -/
def finiteTurnResponseDet (p : FiniteTurnParameters) (N : ℝ) : ℝ :=
  Matrix.det (systemBlock (finiteTurnFlow p (finiteTurnAtEfold p N)))

theorem finite_turn_N_flow_derivative (p : FiniteTurnParameters) (N : ℝ) :
    HasDerivAt (fun t => finiteTurnFlow p (finiteTurnAtEfold p t))
      (finiteTurnNGenerator p N*finiteTurnFlow p (finiteTurnAtEfold p N)) N := by
  have h := (finite_turn_original_N_ode p N).mul_const ((finiteTurnFundamental p 20)⁻¹)
  change HasDerivAt (fun t => finiteTurnFlow p (finiteTurnAtEfold p t))
    ((finiteTurnNGenerator p N*finiteTurnNFundamental p N)*(finiteTurnFundamental p 20)⁻¹) N at h
  simpa only [finiteTurnFlow,fundamentalFlow,finiteTurnAtEfold,
    finiteTurnReplacement,finiteTurnNFundamental,mul_assoc] using h

theorem finite_turn_original_response_derivative (p : FiniteTurnParameters) (N : ℝ) :
    HasDerivAt (finiteTurnResponseDet p)
      (finiteTurnProfile p.r0 p.Non p.Noff p.width N*
        responseSlopeFactor (finiteTurnFlow p (finiteTurnAtEfold p N))) N := by
  let S := fun t => finiteTurnFlow p (finiteTurnAtEfold p t)
  let dS := finiteTurnNGenerator p N*S N
  have he (i j : Fin 2) : HasDerivAt (fun t => S t (0,i) (0,j)) (dS (0,i) (0,j)) N :=
    (matrix4EntryCLM (0,i) (0,j)).hasFDerivAt.comp_hasDerivAt N (finite_turn_N_flow_derivative p N)
  have h := ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have hid := finite_turn_response_slope_factored ((1-p.epsilon)*finiteX p.epsilon N)
    (finiteTurnProfile p.r0 p.Non p.Noff p.width N)
    (p.massRatio^2+(finiteTurnProfile p.r0 p.Non p.Noff p.width N)^2) (S N)
  change dS (0,0) (0,0)*S N (0,1) (0,1)+S N (0,0) (0,0)*dS (0,1) (0,1)-
    (dS (0,0) (0,1)*S N (0,1) (0,0)+S N (0,0) (0,1)*dS (0,1) (0,0))=_ at hid
  rw [hid] at h
  unfold finiteTurnResponseDet
  simp only [Matrix.det_fin_two,systemBlock]
  convert! h using 1

theorem finite_turn_response_continuous (p : FiniteTurnParameters) :
    Continuous (finiteTurnResponseDet p) :=
  continuous_iff_continuousAt.mpr (fun N => (finite_turn_original_response_derivative p N).continuousAt)

/-- Existence from opposite endpoint signs, retaining the original response. -/
theorem finite_turn_response_root_of_signs (p : FiniteTurnParameters) {a b : ℝ}
    (hab : a ≤ b) (ha : finiteTurnResponseDet p a ≤ 0) (hb : 0 ≤ finiteTurnResponseDet p b) :
    ∃ N ∈ Icc a b,finiteTurnResponseDet p N=0 := by
  exact intermediate_value_Icc hab (finite_turn_response_continuous p).continuousOn ⟨ha,hb⟩

end Mukanov.Bosonic

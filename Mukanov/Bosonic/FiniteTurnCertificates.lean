import Mukanov.Bosonic.FiniteTurnClassical
import Mukanov.Bosonic.FiniteTurnChannels
import Mukanov.Symplectic.StableFrequency
import Mukanov.Analysis.RelativeResidual

/-! Original finite-turn observables and sufficient analytic certificate rules.
These rules retain the exact original reference and channel. Rounded values,
root counts and whole-interval signs require separate numerical certificates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass Set
open scoped Matrix.Norms.L2Operator

/-- The cancellation-free frequency is the frequency of the same output PT. -/
theorem finite_turn_stable_log_negativity (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (n : ℝ) (hn : 0<n) :
    let V := referencePTCovariance (tmsvOutputCovariance (finiteTurnGaussianData p x).toOneModeGaussianData n)
    Real.log ‖(finiteTurnReplacementChannel p x).sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*Real.sqrt (2*Matrix.det V/(Mukanov.Sp4.symplecticDelta V+
        Real.sqrt ((Mukanov.Sp4.symplecticDelta V)^2-4*Matrix.det V))))) := by
  dsimp only
  rw [finite_turn_original_log_negativity,Mukanov.Sp4.smallest_frequency_stable _
    (actual_gaussian_source_covariance_positive _ _ (finite_turn_original_channel_weyl p x)
      (finite_turn_gaussian_physical p x) n hn).2]

def finiteTurnCovarianceSlope (p : FiniteTurnParameters) (N : ℝ) : Mat4 :=
  finiteTurnNGenerator p N*symplecticVacuumCovariance (finiteTurnNFundamental p N)+
    symplecticVacuumCovariance (finiteTurnNFundamental p N)*(finiteTurnNGenerator p N).transpose

def finiteTurnCurvatureDeterminant (p : FiniteTurnParameters) (N : ℝ) : ℝ :=
  Matrix.det (block11 (symplecticVacuumCovariance (finiteTurnNFundamental p N)))

def finiteTurnCurvatureDetSlope (p : FiniteTurnParameters) (N : ℝ) : ℝ :=
  let V := symplecticVacuumCovariance (finiteTurnNFundamental p N)
  let dV := finiteTurnCovarianceSlope p N
  dV (0,0) (0,0)*V (0,1) (0,1)+V (0,0) (0,0)*dV (0,1) (0,1)-
    (dV (0,0) (0,1)*V (0,1) (0,0)+V (0,0) (0,1)*dV (0,1) (0,0))

theorem finite_turn_curvature_determinant_derivative (p : FiniteTurnParameters) (N : ℝ) :
    HasDerivAt (finiteTurnCurvatureDeterminant p) (finiteTurnCurvatureDetSlope p N) N := by
  have hentry (i j : Fin 2) : HasDerivAt
      (fun t => symplecticVacuumCovariance (finiteTurnNFundamental p t) (0,i) (0,j))
      (finiteTurnCovarianceSlope p N (0,i) (0,j)) N :=
    (matrix4EntryCLM (0,i) (0,j)).hasFDerivAt.comp_hasDerivAt N
      (finite_turn_reference_covariance_derivative p N)
  have h := ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  unfold finiteTurnCurvatureDeterminant finiteTurnCurvatureDetSlope
  simp only [Matrix.det_fin_two,block11]
  convert! h using 1

theorem finite_turn_curvature_determinant_positive (p : FiniteTurnParameters) (N : ℝ) :
    0<finiteTurnCurvatureDeterminant p N :=
  (original_covariance_system_block_positive _
    (finite_turn_reference_covariance_positive p (finiteTurnAtEfold p N))).det_pos

theorem one_mode_purity_derivative {d : ℝ → ℝ} {v x : ℝ}
    (hd : HasDerivAt d v x) (hp : 0<d x) :
    HasDerivAt (fun t => 1/(2*Real.sqrt (d t)))
      (-v/(4*(Real.sqrt (d x))^3)) x := by
  have hs := hd.sqrt hp.ne'
  have hz := (Real.sqrt_pos.mpr hp).ne'
  have h := (hs.inv hz).const_mul (1/2 : ℝ)
  convert! h using 1
  · funext t
    simp only [one_div,mul_inv_rev,Pi.inv_apply]
    ring
  · field_simp
    <;> ring

/-- The determinant derivative determines the actual reference purity derivative. -/
theorem finite_turn_original_purity_derivative (p : FiniteTurnParameters) (N : ℝ) :
    HasDerivAt (fun t =>
      (fockTrace ((partialTraceDensity (finiteTurnReference p (finiteTurnAtEfold p t))).operator*
        (partialTraceDensity (finiteTurnReference p (finiteTurnAtEfold p t))).operator)).re)
      (-finiteTurnCurvatureDetSlope p N/(4*(Real.sqrt (finiteTurnCurvatureDeterminant p N))^3)) N := by
  have h := one_mode_purity_derivative (finite_turn_curvature_determinant_derivative p N)
    (finite_turn_curvature_determinant_positive p N)
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun t => by
    change (fockTrace ((partialTraceDensity (finiteTurnReference p (finiteTurnAtEfold p t))).operator*
      (partialTraceDensity (finiteTurnReference p (finiteTurnAtEfold p t))).operator)).re=
        1/(2*Real.sqrt (finiteTurnCurvatureDeterminant p t))
    rw [(finite_turn_curvature_purity p (finiteTurnAtEfold p t)).2]
    rfl)

/-- A residual bound against the ORIGINAL e-fold generator certifies the
same reference initialized by the vacuum at x_i=250. -/
theorem finite_turn_reference_residual_enclosure (p : FiniteTurnParameters)
    (A R : ℝ → Mat4) (b q delta : ℝ)
    (hA : ∀ t ∈ Icc (finiteN p.epsilon 250) b,
      HasDerivAt A (finiteTurnNGenerator p t*A t+R t) t)
    (hinv : ∀ t ∈ Icc (finiteN p.epsilon 250) b, Matrix.det (A t) ≠ 0)
    (hres : ∀ t ∈ Icc (finiteN p.epsilon 250) b, ‖(A t)⁻¹*R t‖ ≤ q)
    (hinit : ‖(A (finiteN p.epsilon 250))⁻¹-1‖ ≤ delta) :
    ∀ t ∈ Icc (finiteN p.epsilon 250) b,
      ‖finiteTurnNFundamental p t-A t‖ ≤
        ‖A t‖*((1+delta)*Real.exp (q*(t-finiteN p.epsilon 250))-1) := by
  have hi : ‖(A (finiteN p.epsilon 250))⁻¹*finiteTurnNFundamental p (finiteN p.epsilon 250)-1‖ ≤ delta := by
    rw [finite_turn_original_N_initial,mul_one]
    exact hinit
  intro t ht
  exact (original_relative_residual_bound (finiteTurnNFundamental p) A (finiteTurnNGenerator p) R
    (finiteN p.epsilon 250) b q delta (fun t _ => finite_turn_original_N_ode p t)
    hA hinv hres hi t ht).2

end Mukanov.Bosonic

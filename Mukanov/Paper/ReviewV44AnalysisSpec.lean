import Mukanov.Analysis.ContinuousInitialValue
import Mukanov.Analysis.CovarianceResidualBound
import Mukanov.Analysis.L1InitialValue
import Mukanov.Analysis.RelativeResidual
import Mukanov.FiniteTurn.InitialData
import Mukanov.FiniteTurn.ZeroResonantTail
import Mukanov.Symplectic.StableFrequency

/-! Literal original-source statements with their physical inputs and domains. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.PaperAnalysisSpecV44
open Mukanov.Sp4
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ComplexOrder Matrix.Norms.L2Operator

def OriginalAcMatrixFundamentalIntegral : Prop :=
  ∀ {F g : ℝ → Mat4}
    (hF : LocallyACMatrixOnIoi F 0)
    (hd : ∀ᵐ x,0<x → HasDerivAt F (g x) x)
    (hg : ContinuousOn g (Ioi (0:ℝ))) {a b : ℝ} (ha : 0<a) (hb : 0<b),
    F b=F a+∫ x in a..b,g x

theorem originalAcMatrixFundamentalIntegral_checked : OriginalAcMatrixFundamentalIntegral := @Mukanov.ac_matrix_fundamental_integral

def OriginalAcMatrixClassicalOfContinuousRhs : Prop :=
  ∀ {F g : ℝ → Mat4}
    (hF : LocallyACMatrixOnIoi F 0)
    (hd : ∀ᵐ x,0<x → HasDerivAt F (g x) x)
    (hg : ContinuousOn g (Ioi (0:ℝ))) {x : ℝ} (hx : 0<x),
    HasDerivAt F (g x) x

theorem originalAcMatrixClassicalOfContinuousRhs_checked : OriginalAcMatrixClassicalOfContinuousRhs := @Mukanov.ac_matrix_classical_of_continuous_rhs

def OriginalHamiltonianIVPClassical : Prop :=
  ∀ (K : ℝ → Mat4) (a : ℝ) (ha : 0<a)
    (hKloc : ∀ b>0,∀ c>0,IntervalIntegrable K volume b c)
    (hK : ∀ᵐ t,0<t → (K t).transpose*omega4+omega4*K t=0)
    (hc : ContinuousOn K (Ioi (0:ℝ))) {x : ℝ} (hx : 0<x),
    HasDerivAt (hamiltonianIVP K a ha hKloc hK)
      (K x*hamiltonianIVP K a ha hKloc hK x) x

theorem originalHamiltonianIVPClassical_checked : OriginalHamiltonianIVPClassical := @Mukanov.hamiltonianIVP_classical

def OriginalCovarianceErrorBound : Prop :=
  ∀ (F A Sigma : Mat4) (epsilon : ℝ)
    (herror : ‖F-A‖ ≤ epsilon),
    ‖F*Sigma*F.transpose-A*Sigma*A.transpose‖ ≤
      ‖Sigma‖*epsilon*(2*‖A‖+epsilon)

theorem originalCovarianceErrorBound_checked : OriginalCovarianceErrorBound := @Mukanov.original_covariance_error_bound

def OriginalCovarianceAndInputError : Prop :=
  ∀ (F A Sigma SigmaHat : Mat4) (epsilon eta : ℝ)
    (hF : ‖F-A‖ ≤ epsilon) (hSigma : ‖Sigma-SigmaHat‖ ≤ eta),
    ‖F*Sigma*F.transpose-A*SigmaHat*A.transpose‖ ≤
      ‖Sigma‖*epsilon*(2*‖A‖+epsilon)+‖A‖^2*eta

theorem originalCovarianceAndInputError_checked : OriginalCovarianceAndInputError := @Mukanov.original_covariance_and_input_error

def OriginalHamiltonianL1InitialValue : Prop :=
  ∀ {K : ℝ → Mat4} {a : ℝ}
    (ha : 0<a) (hKloc : ∀ b>0,∀ c>0,IntervalIntegrable K volume b c)
    (hK : ∀ᵐ t,0<t → (K t).transpose*omega4+omega4*K t=0),
    ∃ F : ℝ → Mat4, F a=1 ∧ LocallyACMatrixOnIoi F 0 ∧
      (∀ᵐ t,0<t → HasDerivAt F (K t*F t) t) ∧
      (∀ t>0,IsPaperSymplectic (F t)) ∧
      (∀ G : ℝ → Mat4, G a=1 → LocallyACMatrixOnIoi G 0 →
        (∀ᵐ t,0<t → HasDerivAt G (K t*G t) t) → ∀ t>0,G t=F t)

theorem originalHamiltonianL1InitialValue_checked : OriginalHamiltonianL1InitialValue := @Mukanov.hamiltonian_L1_initial_value

def OriginalHamiltonianIVPSpec : Prop :=
  ∀ (K : ℝ → Mat4) (a : ℝ) (ha : 0<a)
    (hKloc : ∀ b>0,∀ c>0,IntervalIntegrable K volume b c)
    (hK : ∀ᵐ t,0<t → (K t).transpose*omega4+omega4*K t=0),
    let F := hamiltonianIVP K a ha hKloc hK
    F a=1 ∧ LocallyACMatrixOnIoi F 0 ∧
      (∀ᵐ t,0<t → HasDerivAt F (K t*F t) t) ∧
      (∀ t>0,IsPaperSymplectic (F t)) ∧
      (∀ G : ℝ → Mat4, G a=1 → LocallyACMatrixOnIoi G 0 →
        (∀ᵐ t,0<t → HasDerivAt G (K t*G t) t) → ∀ t>0,G t=F t)

theorem originalHamiltonianIVPSpec_checked : OriginalHamiltonianIVPSpec := @Mukanov.hamiltonianIVP_spec

def OriginalMatrixInverseHasDerivAt : Prop :=
  ∀ {A : ℝ → Mat4} {A' : Mat4} {x : ℝ}
    (hA : HasDerivAt A A' x) (hinv : Matrix.det (A x) ≠ 0),
    HasDerivAt (fun t => (A t)⁻¹) (-((A x)⁻¹*A'*(A x)⁻¹)) x

theorem originalMatrixInverseHasDerivAt_checked : OriginalMatrixInverseHasDerivAt := @Mukanov.matrix_inverse_hasDerivAt

def OriginalRelativeResidualOde : Prop :=
  ∀ {F A : ℝ → Mat4} {K R : Mat4} {x : ℝ}
    (hF : HasDerivAt F (K*F x) x) (hA : HasDerivAt A (K*A x+R) x)
    (hinv : Matrix.det (A x) ≠ 0),
    HasDerivAt (fun t => (A t)⁻¹*F t) (-((A x)⁻¹*R)*((A x)⁻¹*F x)) x

theorem originalRelativeResidualOde_checked : OriginalRelativeResidualOde := @Mukanov.original_relative_residual_ode

def OriginalGronwallRelativeExpression : Prop :=
  ∀ (delta q t : ℝ),
    gronwallBound delta q q t=(1+delta)*Real.exp (q*t)-1

theorem originalGronwallRelativeExpression_checked : OriginalGronwallRelativeExpression := @Mukanov.gronwall_relative_expression

def OriginalRelativeResidualBound : Prop :=
  ∀ (F A K R : ℝ → Mat4)
    (a b q delta : ℝ)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (K x*F x) x)
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (K x*A x+R x) x)
    (hinv : ∀ x ∈ Icc a b, Matrix.det (A x) ≠ 0)
    (hres : ∀ x ∈ Icc a b, ‖(A x)⁻¹*R x‖ ≤ q)
    (hinit : ‖(A a)⁻¹*F a-1‖ ≤ delta),
    ∀ x ∈ Icc a b,
      ‖(A x)⁻¹*F x-1‖ ≤ (1+delta)*Real.exp (q*(x-a))-1 ∧
      ‖F x-A x‖ ≤ ‖A x‖*((1+delta)*Real.exp (q*(x-a))-1)

theorem originalRelativeResidualBound_checked : OriginalRelativeResidualBound := @Mukanov.original_relative_residual_bound

def OriginalResidualCovarianceBound : Prop :=
  ∀ (F A K R : ℝ → Mat4)
    (Sigma : Mat4) (a b q delta : ℝ)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (K x*F x) x)
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (K x*A x+R x) x)
    (hinv : ∀ x ∈ Icc a b, Matrix.det (A x) ≠ 0)
    (hres : ∀ x ∈ Icc a b, ‖(A x)⁻¹*R x‖ ≤ q)
    (hinit : ‖(A a)⁻¹*F a-1‖ ≤ delta),
    ∀ x ∈ Icc a b,
      let epsilon := ‖A x‖*((1+delta)*Real.exp (q*(x-a))-1)
      ‖F x*Sigma*(F x).transpose-A x*Sigma*(A x).transpose‖ ≤
        ‖Sigma‖*epsilon*(2*‖A x‖+epsilon)

theorem originalResidualCovarianceBound_checked : OriginalResidualCovarianceBound := @Mukanov.original_residual_covariance_bound

def OriginalFiniteNFiniteX : Prop :=
  ∀ {epsilon : ℝ} (he : epsilon<1) (N : ℝ),
    finiteN epsilon (finiteX epsilon N)=N

theorem originalFiniteNFiniteX_checked : OriginalFiniteNFiniteX := @Mukanov.finiteN_finiteX

def OriginalFiniteXFiniteN : Prop :=
  ∀ {epsilon x : ℝ} (he : epsilon<1) (hx : 0<x),
    finiteX epsilon (finiteN epsilon x)=x

theorem originalFiniteXFiniteN_checked : OriginalFiniteXFiniteN := @Mukanov.finiteX_finiteN

def OriginalFiniteXHasDerivAt : Prop :=
  ∀ {epsilon : ℝ} (he : epsilon<1) (N : ℝ),
    HasDerivAt (finiteX epsilon) (-(1-epsilon)*finiteX epsilon N) N

theorem originalFiniteXHasDerivAt_checked : OriginalFiniteXHasDerivAt := @Mukanov.finiteX_hasDerivAt

def OriginalFiniteNContinuousOn : Prop :=
  ∀ {epsilon : ℝ} (he : epsilon<1),
    ContinuousOn (finiteN epsilon) (Ioi (0:ℝ))

theorem originalFiniteNContinuousOn_checked : OriginalFiniteNContinuousOn := @Mukanov.finiteN_continuousOn

def OriginalFiniteTurnProfileContinuous : Prop :=
  ∀ (r0 Non Noff w : ℝ),
    Continuous (finiteTurnProfile r0 Non Noff w)

theorem originalFiniteTurnProfileContinuous_checked : OriginalFiniteTurnProfileContinuous := @Mukanov.finiteTurnProfile_continuous

def OriginalFiniteTurnHamiltonianTranspose : Prop :=
  ∀ (c r m2 : ℝ),
    (finiteTurnHamiltonian c r m2).transpose=finiteTurnHamiltonian c r m2

theorem originalFiniteTurnHamiltonianTranspose_checked : OriginalFiniteTurnHamiltonianTranspose := @Mukanov.finiteTurnHamiltonian_transpose

def OriginalFiniteTurnRawGeneratorHamiltonian : Prop :=
  ∀ (p : FiniteTurnParameters) (x : ℝ),
    (finiteTurnRawGenerator p x).transpose*omega4+omega4*finiteTurnRawGenerator p x=0

theorem originalFiniteTurnRawGeneratorHamiltonian_checked : OriginalFiniteTurnRawGeneratorHamiltonian := @Mukanov.finiteTurnRawGenerator_hamiltonian

def OriginalFiniteTurnRawGeneratorContinuousOn : Prop :=
  ∀ (p : FiniteTurnParameters),
    ContinuousOn (finiteTurnRawGenerator p) (Ioi (0:ℝ))

theorem originalFiniteTurnRawGeneratorContinuousOn_checked : OriginalFiniteTurnRawGeneratorContinuousOn := @Mukanov.finiteTurnRawGenerator_continuousOn

def OriginalFiniteTurnRawGeneratorLocallyIntegrable : Prop :=
  ∀ (p : FiniteTurnParameters),
    ∀ b>0,∀ c>0,IntervalIntegrable (finiteTurnRawGenerator p) volume b c

theorem originalFiniteTurnRawGeneratorLocallyIntegrable_checked : OriginalFiniteTurnRawGeneratorLocallyIntegrable := @Mukanov.finiteTurnRawGenerator_locally_integrable

def OriginalFiniteTurnTimeHamiltonian : Prop :=
  ∀ (alpha r m2 : ℝ) (ha : alpha ≠ 0),
    (-alpha) • finiteTurnHamiltonian (1/alpha) r m2=finiteTurnNHamiltonian alpha r m2

theorem originalFiniteTurnTimeHamiltonian_checked : OriginalFiniteTurnTimeHamiltonian := @Mukanov.finite_turn_time_hamiltonian

def OriginalFiniteTurnTimeGenerator : Prop :=
  ∀ (alpha r m2 : ℝ) (ha : alpha ≠ 0),
    (-alpha) • finiteTurnGenerator (1/alpha) r m2=omega4*finiteTurnNHamiltonian alpha r m2

theorem originalFiniteTurnTimeGenerator_checked : OriginalFiniteTurnTimeGenerator := @Mukanov.finite_turn_time_generator

def OriginalFiniteTurnSurfaces : Prop :=
  ∀ (p : FiniteTurnParameters),
    finiteX p.epsilon (finiteN p.epsilon 250)=250 ∧
      finiteX p.epsilon (finiteN p.epsilon 20)=20

theorem originalFiniteTurnSurfaces_checked : OriginalFiniteTurnSurfaces := @Mukanov.original_finite_turn_surfaces

def OriginalTanhExponentialRatio : Prop :=
  ∀ (t : ℝ),
    Real.tanh t=(Real.exp (2*t)-1)/(Real.exp (2*t)+1)

theorem originalTanhExponentialRatio_checked : OriginalTanhExponentialRatio := @Mukanov.tanh_exponential_ratio

def OriginalPositiveWidthTanhPastLimit : Prop :=
  ∀ (c w : ℝ) (hw : 0<w),
    Tendsto (fun N : ℝ => Real.tanh ((N-c)/w)) atBot (𝓝 (-1:ℝ))

theorem originalPositiveWidthTanhPastLimit_checked : OriginalPositiveWidthTanhPastLimit := @Mukanov.positive_width_tanh_past_limit

def OriginalFiniteTurnProfilePastZero : Prop :=
  ∀ (r0 Non Noff w : ℝ) (hw : 0<w),
    Tendsto (finiteTurnProfile r0 Non Noff w) atBot (𝓝 (0:ℝ))

theorem originalFiniteTurnProfilePastZero_checked : OriginalFiniteTurnProfilePastZero := @Mukanov.finite_turn_profile_past_zero

def OriginalFiniteNUvToPast : Prop :=
  ∀ {epsilon : ℝ} (he : epsilon<1),
    Tendsto (finiteN epsilon) atTop atBot

theorem originalFiniteNUvToPast_checked : OriginalFiniteNUvToPast := @Mukanov.finiteN_uv_to_past

def OriginalFiniteTurnOriginalUvZero : Prop :=
  ∀ (p : FiniteTurnParameters),
    Tendsto (finiteTurnAtScale p) atTop (𝓝 (0:ℝ))

theorem originalFiniteTurnOriginalUvZero_checked : OriginalFiniteTurnOriginalUvZero := @Mukanov.finite_turn_original_uv_zero

def OriginalFiniteTurnNoNonzeroUvLimit : Prop :=
  ∀ (p : FiniteTurnParameters) (rInf : ℝ) (hr : rInf ≠ 0),
    ¬ Tendsto (finiteTurnAtScale p) atTop (𝓝 rInf)

theorem originalFiniteTurnNoNonzeroUvLimit_checked : OriginalFiniteTurnNoNonzeroUvLimit := @Mukanov.finite_turn_no_nonzero_uv_limit

def OriginalStableQuadraticSmallerRoot : Prop :=
  ∀ (delta d : ℝ)
    (hd : 0<delta) (hdisc : 0 ≤ delta^2-4*d),
    (delta-Real.sqrt (delta^2-4*d))/2=
      2*d/(delta+Real.sqrt (delta^2-4*d))

theorem originalStableQuadraticSmallerRoot_checked : OriginalStableQuadraticSmallerRoot := @Mukanov.Sp4.stable_quadratic_smaller_root

def OriginalPositiveCovarianceDelta : Prop :=
  ∀ (V : Mukanov.Sp4.Phase) (hV : V.PosDef),
    0<symplecticDelta V

theorem originalPositiveCovarianceDelta_checked : OriginalPositiveCovarianceDelta := @Mukanov.Sp4.positive_covariance_delta

def OriginalSmallestFrequencyStable : Prop :=
  ∀ (V : Mukanov.Sp4.Phase) (hV : V.PosDef),
    smallestSymplecticFrequency V=
      Real.sqrt (2*Matrix.det V/(symplecticDelta V+
        Real.sqrt ((symplecticDelta V)^2-4*Matrix.det V)))

theorem originalSmallestFrequencyStable_checked : OriginalSmallestFrequencyStable := @Mukanov.Sp4.smallest_frequency_stable

def OriginalStableFrequencyDenominatorPositive : Prop :=
  ∀ (V : Mukanov.Sp4.Phase) (hV : V.PosDef),
    0<symplecticDelta V+Real.sqrt ((symplecticDelta V)^2-4*Matrix.det V)

theorem originalStableFrequencyDenominatorPositive_checked : OriginalStableFrequencyDenominatorPositive := @Mukanov.Sp4.stable_frequency_denominator_positive

def OriginalStableRepeatedFrequency : Prop :=
  ∀ (nu : ℝ) (hn : 0<nu),
    Real.sqrt (2*(nu^2)^2/(2*nu^2+Real.sqrt ((2*nu^2)^2-4*(nu^2)^2)))=nu

theorem originalStableRepeatedFrequency_checked : OriginalStableRepeatedFrequency := @Mukanov.Sp4.stable_repeated_frequency

end Mukanov.PaperAnalysisSpecV44

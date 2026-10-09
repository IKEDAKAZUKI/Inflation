import Mukanov.Analysis.ResidualBudget
import Mukanov.Bosonic.FiniteTurnIntegralCertificate

/-! Complete quantified original-source specifications for integral residual
certification. Numerical enclosures remain explicit proof obligations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.PaperSpecV45
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass Set MeasureTheory
open scoped Matrix.Norms.L2Operator

def OriginalNormAccumulatedEnvelope : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ → E) (theta q : ℝ → ℝ) (a b delta : ℝ)
    (hf : ContinuousOn f (Icc a b))
    (hdf : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (htheta : ∀ x, HasDerivAt theta (q x) x) (htheta0 : theta a=0)
    (hinit : ‖f a‖ ≤ delta)
    (hbound : ∀ x ∈ Ico a b, ‖f' x‖ ≤ q x*(‖f x‖+1)),
    ∀ x ∈ Icc a b, ‖f x‖ ≤ (1+delta)*Real.exp (theta x)-1

theorem originalNormAccumulatedEnvelope_checked : OriginalNormAccumulatedEnvelope :=
  @Mukanov.norm_le_integrated_envelope

def OriginalNormIntegralEnvelope : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ → E) (q : ℝ → ℝ) (a b delta : ℝ)
    (hf : ContinuousOn f (Icc a b))
    (hdf : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hq : Continuous q) (hinit : ‖f a‖ ≤ delta)
    (hbound : ∀ x ∈ Ico a b, ‖f' x‖ ≤ q x*(‖f x‖+1)),
    ∀ x ∈ Icc a b, ‖f x‖ ≤ (1+delta)*Real.exp (∫ t in a..x,q t)-1

theorem originalNormIntegralEnvelope_checked : OriginalNormIntegralEnvelope :=
  @Mukanov.norm_le_integral_envelope

def OriginalRelativeIntegralResidual : Prop :=
  ∀ (F A K R : ℝ → Mat4)
    (q : ℝ → ℝ) (a b delta : ℝ) (hq : Continuous q)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (K x*F x) x)
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (K x*A x+R x) x)
    (hinv : ∀ x ∈ Icc a b, Matrix.det (A x) ≠ 0)
    (hres : ∀ x ∈ Icc a b, ‖(A x)⁻¹*R x‖ ≤ q x)
    (hinit : ‖(A a)⁻¹*F a-1‖ ≤ delta),
    ∀ x ∈ Icc a b,
      ‖(A x)⁻¹*F x-1‖ ≤ (1+delta)*Real.exp (∫ t in a..x,q t)-1 ∧
      ‖F x-A x‖ ≤ ‖A x‖*((1+delta)*Real.exp (∫ t in a..x,q t)-1)

theorem originalRelativeIntegralResidual_checked : OriginalRelativeIntegralResidual :=
  @Mukanov.original_relative_residual_integral_bound

def OriginalIntegralCovarianceError : Prop :=
  ∀ (F A K R : ℝ → Mat4)
    (Sigma SigmaHat : Mat4) (q : ℝ → ℝ) (a b delta eta : ℝ) (hq : Continuous q)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (K x*F x) x)
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (K x*A x+R x) x)
    (hinv : ∀ x ∈ Icc a b, Matrix.det (A x) ≠ 0)
    (hres : ∀ x ∈ Icc a b, ‖(A x)⁻¹*R x‖ ≤ q x)
    (hinit : ‖(A a)⁻¹*F a-1‖ ≤ delta) (hSigma : ‖Sigma-SigmaHat‖ ≤ eta),
    ∀ x ∈ Icc a b,
      let epsilon := ‖A x‖*((1+delta)*Real.exp (∫ t in a..x,q t)-1)
      ‖F x*Sigma*(F x).transpose-A x*SigmaHat*(A x).transpose‖ ≤
        ‖Sigma‖*epsilon*(2*‖A x‖+epsilon)+‖A x‖^2*eta

theorem originalIntegralCovarianceError_checked : OriginalIntegralCovarianceError :=
  @Mukanov.original_integral_residual_covariance_bound

def OriginalTwoCellBudget : Prop :=
  ∀ (delta theta1 theta2 : ℝ),
    residualBudget (residualBudget delta theta1) theta2=residualBudget delta (theta1+theta2)

theorem originalTwoCellBudget_checked : OriginalTwoCellBudget :=
  @Mukanov.residual_budget_compose

def OriginalFiniteCellBudget : Prop :=
  ∀ (delta : ℝ) (cells : List ℝ),
    cells.foldl residualBudget delta=residualBudget delta cells.sum

theorem originalFiniteCellBudget_checked : OriginalFiniteCellBudget :=
  @Mukanov.residual_budget_list_compose

def OriginalIntegralConstantComparison : Prop :=
  ∀ (q : ℝ → ℝ) (a b delta Q : ℝ)
    (hq : Continuous q) (hab : a ≤ b) (hd : 0 ≤ delta)
    (hQ : ∀ t ∈ Icc a b, q t ≤ Q),
    residualBudget delta (∫ t in a..b,q t) ≤ residualBudget delta (Q*(b-a))

theorem originalIntegralConstantComparison_checked : OriginalIntegralConstantComparison :=
  @Mukanov.integrated_budget_le_constant

def OriginalFiniteTurnIntegralResidual : Prop :=
  ∀ (p : FiniteTurnParameters)
    (A R : ℝ → Mat4) (q : ℝ → ℝ) (b delta : ℝ) (hq : Continuous q)
    (hA : ∀ t ∈ Icc (finiteN p.epsilon 250) b,
      HasDerivAt A (finiteTurnNGenerator p t*A t+R t) t)
    (hinv : ∀ t ∈ Icc (finiteN p.epsilon 250) b, Matrix.det (A t) ≠ 0)
    (hres : ∀ t ∈ Icc (finiteN p.epsilon 250) b, ‖(A t)⁻¹*R t‖ ≤ q t)
    (hinit : ‖(A (finiteN p.epsilon 250))⁻¹-1‖ ≤ delta),
    ∀ t ∈ Icc (finiteN p.epsilon 250) b,
      ‖(A t)⁻¹*finiteTurnNFundamental p t-1‖ ≤
        (1+delta)*Real.exp (∫ s in (finiteN p.epsilon 250)..t,q s)-1 ∧
      ‖finiteTurnNFundamental p t-A t‖ ≤
        ‖A t‖*((1+delta)*Real.exp (∫ s in (finiteN p.epsilon 250)..t,q s)-1)

theorem originalFiniteTurnIntegralResidual_checked : OriginalFiniteTurnIntegralResidual :=
  @Mukanov.Bosonic.finite_turn_integral_residual_enclosure

def OriginalFiniteTurnIntegralCovariance : Prop :=
  ∀ (p : FiniteTurnParameters)
    (A R : ℝ → Mat4) (q : ℝ → ℝ) (b delta : ℝ) (hq : Continuous q)
    (hA : ∀ t ∈ Icc (finiteN p.epsilon 250) b,
      HasDerivAt A (finiteTurnNGenerator p t*A t+R t) t)
    (hinv : ∀ t ∈ Icc (finiteN p.epsilon 250) b, Matrix.det (A t) ≠ 0)
    (hres : ∀ t ∈ Icc (finiteN p.epsilon 250) b, ‖(A t)⁻¹*R t‖ ≤ q t)
    (hinit : ‖(A (finiteN p.epsilon 250))⁻¹-1‖ ≤ delta),
    ∀ t ∈ Icc (finiteN p.epsilon 250) b,
      let epsilon := ‖A t‖*((1+delta)*Real.exp (∫ s in (finiteN p.epsilon 250)..t,q s)-1)
      ‖finiteTurnReferenceCovariance p (finiteTurnAtEfold p t)-
        (1/2:ℝ) • (A t*(A t).transpose)‖ ≤ epsilon*(‖A t‖+epsilon/2)

theorem originalFiniteTurnIntegralCovariance_checked : OriginalFiniteTurnIntegralCovariance :=
  @Mukanov.Bosonic.finite_turn_integral_covariance_enclosure

def OriginalFiniteTurnFinalSixEnclosure : Prop :=
  ∀ (A R : ℝ → Mat4) (q : ℝ → ℝ) (delta : ℝ) (hq : Continuous q)
    (hA : ∀ t ∈ Icc (finiteN originalFiniteTurn.epsilon 250) 6,
      HasDerivAt A (finiteTurnNGenerator originalFiniteTurn t*A t+R t) t)
    (hinv : ∀ t ∈ Icc (finiteN originalFiniteTurn.epsilon 250) 6, Matrix.det (A t) ≠ 0)
    (hres : ∀ t ∈ Icc (finiteN originalFiniteTurn.epsilon 250) 6, ‖(A t)⁻¹*R t‖ ≤ q t)
    (hinit : ‖(A (finiteN originalFiniteTurn.epsilon 250))⁻¹-1‖ ≤ delta),
    let epsilon := ‖A 6‖*((1+delta)*Real.exp (∫ s in (finiteN originalFiniteTurn.epsilon 250)..6,q s)-1)
    ‖finiteTurnReferenceCovariance originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6)-
      (1/2:ℝ) • (A 6*(A 6).transpose)‖ ≤ epsilon*(‖A 6‖+epsilon/2)

theorem originalFiniteTurnFinalSixEnclosure_checked : OriginalFiniteTurnFinalSixEnclosure :=
  @Mukanov.Bosonic.original_finite_turn_endpoint_integral_enclosure

end Mukanov.PaperSpecV45

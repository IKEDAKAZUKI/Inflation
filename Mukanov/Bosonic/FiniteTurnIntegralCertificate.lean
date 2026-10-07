import Mukanov.Analysis.IntegralResidual
import Mukanov.Bosonic.FiniteTurnCertificates

/-! Integral residual certificates for the original finite-turn state.
The physical initial surface and exact constructed flow remain conclusions
of the existing IVP construction. Enclosures of a chosen numerical residual
must be proved separately. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass Set MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- The exact reference initialized at x_i=250 admits a time-dependent
integrated residual estimate in the original e-fold coordinate. -/
theorem finite_turn_integral_residual_enclosure (p : FiniteTurnParameters)
    (A R : ℝ → Mat4) (q : ℝ → ℝ) (b delta : ℝ) (hq : Continuous q)
    (hA : ∀ t ∈ Icc (finiteN p.epsilon 250) b,
      HasDerivAt A (finiteTurnNGenerator p t*A t+R t) t)
    (hinv : ∀ t ∈ Icc (finiteN p.epsilon 250) b, Matrix.det (A t) ≠ 0)
    (hres : ∀ t ∈ Icc (finiteN p.epsilon 250) b, ‖(A t)⁻¹*R t‖ ≤ q t)
    (hinit : ‖(A (finiteN p.epsilon 250))⁻¹-1‖ ≤ delta) :
    ∀ t ∈ Icc (finiteN p.epsilon 250) b,
      ‖(A t)⁻¹*finiteTurnNFundamental p t-1‖ ≤
        (1+delta)*Real.exp (∫ s in (finiteN p.epsilon 250)..t,q s)-1 ∧
      ‖finiteTurnNFundamental p t-A t‖ ≤
        ‖A t‖*((1+delta)*Real.exp (∫ s in (finiteN p.epsilon 250)..t,q s)-1) := by
  have hi : ‖(A (finiteN p.epsilon 250))⁻¹*finiteTurnNFundamental p (finiteN p.epsilon 250)-1‖ ≤ delta := by
    rw [finite_turn_original_N_initial,mul_one]
    exact hinit
  exact original_relative_residual_integral_bound (finiteTurnNFundamental p) A
    (finiteTurnNGenerator p) R q (finiteN p.epsilon 250) b delta hq
    (fun t _ => finite_turn_original_N_ode p t) hA hinv hres hi

/-- Same uninterrupted reference covariance and actual vacuum preparation. -/
theorem finite_turn_integral_covariance_enclosure (p : FiniteTurnParameters)
    (A R : ℝ → Mat4) (q : ℝ → ℝ) (b delta : ℝ) (hq : Continuous q)
    (hA : ∀ t ∈ Icc (finiteN p.epsilon 250) b,
      HasDerivAt A (finiteTurnNGenerator p t*A t+R t) t)
    (hinv : ∀ t ∈ Icc (finiteN p.epsilon 250) b, Matrix.det (A t) ≠ 0)
    (hres : ∀ t ∈ Icc (finiteN p.epsilon 250) b, ‖(A t)⁻¹*R t‖ ≤ q t)
    (hinit : ‖(A (finiteN p.epsilon 250))⁻¹-1‖ ≤ delta) :
    ∀ t ∈ Icc (finiteN p.epsilon 250) b,
      let epsilon := ‖A t‖*((1+delta)*Real.exp (∫ s in (finiteN p.epsilon 250)..t,q s)-1)
      ‖finiteTurnReferenceCovariance p (finiteTurnAtEfold p t)-
        (1/2:ℝ) • (A t*(A t).transpose)‖ ≤ epsilon*(‖A t‖+epsilon/2) := by
  intro t ht
  let epsilon := ‖A t‖*((1+delta)*Real.exp (∫ s in (finiteN p.epsilon 250)..t,q s)-1)
  have hF : ‖finiteTurnNFundamental p t-A t‖ ≤ epsilon :=
    (finite_turn_integral_residual_enclosure p A R q b delta hq hA hinv hres hinit t ht).2
  have h := original_covariance_error_bound (finiteTurnNFundamental p t) (A t)
    ((1/2:ℝ) • (1:Mat4)) epsilon hF
  have hn : ‖((1/2:ℝ) • (1:Mat4))‖=(1/2:ℝ) := by rw [norm_smul,norm_one]; norm_num
  rw [hn] at h
  simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at h
  change ‖(1/2:ℝ) • (finiteTurnNFundamental p t*(finiteTurnNFundamental p t).transpose)-
    (1/2:ℝ) • (A t*(A t).transpose)‖ ≤ epsilon*(‖A t‖+epsilon/2)
  convert h using 1 <;> ring

/-- The original preparation e-fold precedes zero and the final e-fold 6. -/
theorem original_finite_turn_initial_before_final : finiteN originalFiniteTurn.epsilon 250 ≤ 6 := by
  have hx : 1 ≤ (1-originalFiniteTurn.epsilon)*250 := by norm_num [originalFiniteTurn]
  have hl := Real.log_nonneg hx
  have hd : 0 ≤ 1-originalFiniteTurn.epsilon := by norm_num [originalFiniteTurn]
  unfold finiteN
  exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) hd).trans (by norm_num)

/-- The original N_f=6 endpoint stays in the certificate's observation window.
This is an enclosure implication, without a claimed numerical error value. -/
theorem original_finite_turn_endpoint_integral_enclosure
    (A R : ℝ → Mat4) (q : ℝ → ℝ) (delta : ℝ) (hq : Continuous q)
    (hA : ∀ t ∈ Icc (finiteN originalFiniteTurn.epsilon 250) 6,
      HasDerivAt A (finiteTurnNGenerator originalFiniteTurn t*A t+R t) t)
    (hinv : ∀ t ∈ Icc (finiteN originalFiniteTurn.epsilon 250) 6, Matrix.det (A t) ≠ 0)
    (hres : ∀ t ∈ Icc (finiteN originalFiniteTurn.epsilon 250) 6, ‖(A t)⁻¹*R t‖ ≤ q t)
    (hinit : ‖(A (finiteN originalFiniteTurn.epsilon 250))⁻¹-1‖ ≤ delta) :
    let epsilon := ‖A 6‖*((1+delta)*Real.exp (∫ s in (finiteN originalFiniteTurn.epsilon 250)..6,q s)-1)
    ‖finiteTurnReferenceCovariance originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6)-
      (1/2:ℝ) • (A 6*(A 6).transpose)‖ ≤ epsilon*(‖A 6‖+epsilon/2) :=
  finite_turn_integral_covariance_enclosure originalFiniteTurn A R q 6 delta hq hA hinv hres hinit 6 ⟨original_finite_turn_initial_before_final,le_rfl⟩

end Mukanov.Bosonic

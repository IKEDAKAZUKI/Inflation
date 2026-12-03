import Inflation.Modulation.FeatureNormalizedError
import Inflation.Modulation.BDCovarianceRate

/-! The feature response with the full correlated Bunch-Davies covariance.
The normalization denominator is positive. The error retains both kick orders
and is uniform on every bounded interval of kick strengths. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features Filter Topology
open scoped Matrix.Norms.L2Operator

def physicalFeatureSignal (W : ℝ → Mat4) (ell t g : ℝ) : ℝ :=
  covarianceChange (fundamentalFlow W ell t) (symplecticVacuumCovariance (W t)) g q q /
    ((fundamentalFlow W ell t)*symplecticVacuumCovariance (W t)*
      (fundamentalFlow W ell t).transpose) q q

def physicalFeatureLeading (W : ℝ → Mat4) (ell t g : ℝ) : ℝ :=
  featureEnvelopeFraction (observeRow (fundamentalFlow W ell t))*
    (-g*Real.sin (2*featureFastPhase (observeRow (fundamentalFlow W ell t)))+
      g^2*(Real.sin (featureFastPhase (observeRow (fundamentalFlow W ell t))))^2)

theorem physical_feature_polynomial_remainder (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) :
    ∃ C t0 : ℝ,0≤C ∧ 0<t0 ∧ ∀ ell t g : ℝ,0<ell → t0≤t →
      0<((fundamentalFlow W ell t)*symplecticVacuumCovariance (W t)*
        (fundamentalFlow W ell t).transpose) q q ∧
      |physicalFeatureSignal W ell t g-physicalFeatureLeading W ell t g|≤C*(|g|+g^2)/t := by
  obtain ⟨CB,b,hCB,hb,hBD⟩ := physical_bd_covariance_rate r m hr W hW
  let K := matrixEntryConstant*CB
  have hK : 0≤K := mul_nonneg matrixEntryConstant_pos.le hCB
  let t0 := max b (max 1 (64*K))
  have ht0 : 0<t0 := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨228*K,t0,by positivity,ht0,?_⟩
  intro ell t g hell ht
  have htb : b≤t := (le_max_left _ _).trans ht
  have htt : 0<t := ht0.trans_le ht
  have htK : 64*K≤t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  let S := fundamentalFlow W ell t
  let V := symplecticVacuumCovariance (W t)
  let E := V-(1/2 : ℝ) • (1 : Mat4)
  let w := observeRow S
  let e := K/t
  have he : 0≤e := div_nonneg hK htt.le
  have hsmall : e≤1/64 := by
    apply (div_le_iff₀ htt).mpr
    linarith
  have hE : ∀ i j,|E i j|≤e := by
    intro i j
    have h := (matrix_entry_bound E i j).trans
      (mul_le_mul_of_nonneg_left (hBD t htb) matrixEntryConstant_pos.le)
    convert! h using 1
    dsimp [e,K]
    ring
  have hS : IsPaperSymplectic S := paperSymplectic_mul (hW.2.2.1 ell hell)
    (paperSymplectic_inverse (hW.2.2.1 t htt))
  have hw : w ≠ 0 := observed_row_ne_zero S hS
  have hV : V.transpose=V := by simp [V,symplecticVacuumCovariance,Matrix.transpose_mul]
  have hsum : (1/2 : ℝ) • (1 : Mat4)+E=V := by dsimp [E];abel
  obtain ⟨hden,herr⟩ := normalized_feature_row_error w hw E g e he hsmall hE
  rw [hsum] at hden herr
  have hD := rowMass_pos w hw
  constructor
  · rw [← covarianceRowForm_physical S V]
    exact lt_of_lt_of_le (by positivity : 0<rowMass w/4) hden
  · rw [featureRowNumerator_physical S V g hV,covarianceRowForm_physical S V,
      feature_polar_identity w g] at herr
    change |physicalFeatureSignal W ell t g-physicalFeatureLeading W ell t g|≤_ at herr
    convert! herr using 1
    dsimp [e]
    ring

/-- The feature-response error in its bounded-strength O(|g|/t) form. The strength bound is
chosen before both physical scales, and g=0 is included. -/
theorem physical_feature_bounded_strength_remainder (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) (G : ℝ) (hG : 0≤G) :
    ∃ C t0 : ℝ,0≤C ∧ 0<t0 ∧ ∀ ell t g : ℝ,0<ell → t0≤t → |g|≤G →
      0<((fundamentalFlow W ell t)*symplecticVacuumCovariance (W t)*
        (fundamentalFlow W ell t).transpose) q q ∧
      |physicalFeatureSignal W ell t g-physicalFeatureLeading W ell t g|≤C*|g|/t := by
  obtain ⟨C,t0,hC,ht0,hb⟩ := physical_feature_polynomial_remainder r m hr W hW
  refine ⟨C*(1+G),t0,by positivity,ht0,?_⟩
  intro ell t g hell ht hg
  obtain ⟨hpos,herr⟩ := hb ell t g hell ht
  refine ⟨hpos,herr.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (ht0.trans_le ht).le
  have hg2 : g^2≤G*|g| := by
    have hmul := mul_le_mul_of_nonneg_right hg (abs_nonneg g)
    nlinarith [sq_abs g]
  have hpoly : |g|+g^2≤(1+G)*|g| := by nlinarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpoly hC

end Inflation.Modulation

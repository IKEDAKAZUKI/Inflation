import Mukanov.Analysis.ImproperIntegralHalfLine
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! The source complex oscillatory tail, with its signed boundary term and a
uniform inverse-square remainder. The integral is a conditional improper limit,
not an unproved absolutely integrable Bochner integral of the 1/x kernel. -/
namespace Mukanov
open Filter Topology Set MeasureTheory

/-- Banach-valued conditional integration by parts on the positive half-line. -/
theorem conditional_tail_from_primitive_complete
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {K Q E : ℝ → V} {X : ℝ}
    (hX : 0 < X) (hcK : ContinuousOn K (Ioi 0)) (hcE : ContinuousOn E (Ioi 0))
    (hd : ∀ u > 0, HasDerivAt Q (K u + E u) u)
    (htQ : Tendsto Q atTop (𝓝 (0 : V))) (hiE : IntegrableOn E (Ioi X)) :
    HasImproperIntegralAtTop K X (-Q X - ∫ u in Ioi X, E u) := by
  have hi := intervalIntegral_tendsto_integral_Ioi X hiE tendsto_id
  have ht : Tendsto (fun R => Q R - Q X - ∫ u in X..R, E u) atTop
      (𝓝 (-Q X - ∫ u in Ioi X, E u)) := by
    simpa only [zero_sub, id_eq] using (htQ.sub_const (Q X)).sub hi
  apply ht.congr'
  filter_upwards [eventually_ge_atTop X] with R hR
  have hpos : uIcc X R ⊆ Ioi 0 := by
    rw [uIcc_of_le hR]
    intro u hu
    exact hX.trans_le hu.1
  have hKi := (hcK.mono hpos).intervalIntegrable (μ := volume)
  have hEi := (hcE.mono hpos).intervalIntegrable (μ := volume)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hd u (hpos hu)) (hKi.add hEi)
  rw [intervalIntegral.integral_add hKi hEi] at hf
  rw [← hf]
  abel

noncomputable def uvOscPhase (ω β x : ℝ) : ℂ :=
  Complex.exp (((ω * x + β * Real.log x : ℝ) : ℂ) * Complex.I)

/-- The n=1 member is exp(iωx) x^(iβ-1), for x>0. -/
noncomputable def uvOscTerm (ω β : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  uvOscPhase ω β x / (x : ℂ)^n

@[simp] theorem uvOscPhase_norm (ω β x : ℝ) : ‖uvOscPhase ω β x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma uvOscPhase_derivative (ω β : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (uvOscPhase ω β)
      (uvOscPhase ω β x * (((ω + β / x : ℝ) : ℂ) * Complex.I)) x := by
  have h := ((((hasDerivAt_id x).const_mul ω).add
    ((Real.hasDerivAt_log hx.ne').const_mul β)).ofReal_comp.mul_const Complex.I).cexp
  change HasDerivAt (fun y : ℝ => uvOscPhase ω β y) _ x
  simpa [uvOscPhase, div_eq_mul_inv] using h

lemma uvOscTerm_continuous (ω β : ℝ) (n : ℕ) :
    ContinuousOn (uvOscTerm ω β n) (Ioi 0) := by
  intro x hx
  exact ((uvOscPhase_derivative ω β hx).continuousAt.div (by fun_prop)
    (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hx.ne'))).continuousWithinAt

lemma uvOscTerm_norm (ω β : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖uvOscTerm ω β n x‖ = 1 / x^n := by
  simp [uvOscTerm, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx]

lemma uvOscTerm_one_derivative (ω β : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (uvOscTerm ω β 1)
      (((ω : ℂ) * Complex.I) * uvOscTerm ω β 1 x +
        ((β : ℂ) * Complex.I - 1) * uvOscTerm ω β 2 x) x := by
  have h := (uvOscPhase_derivative ω β hx).div
    (hasDerivAt_id x).ofReal_comp (Complex.ofReal_ne_zero.mpr hx.ne')
  convert! h using 1 <;> simp [uvOscTerm, id_eq, Pi.pow_apply, Pi.div_apply]
  <;> push_cast <;> try field_simp [Complex.ofReal_ne_zero.mpr hx.ne']
  all_goals try (funext u; simp [uvOscTerm])
  all_goals ring

lemma uvOscTerm_two_derivative (ω β : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (uvOscTerm ω β 2)
      (((ω : ℂ) * Complex.I) * uvOscTerm ω β 2 x +
        ((β : ℂ) * Complex.I - 2) * uvOscTerm ω β 3 x) x := by
  have h := (uvOscPhase_derivative ω β hx).div
    ((hasDerivAt_id x).ofReal_comp.pow 2)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx.ne'))
  convert! h using 1 <;> simp [uvOscTerm, id_eq, Pi.pow_apply, Pi.div_apply]
  <;> push_cast <;> try field_simp [Complex.ofReal_ne_zero.mpr hx.ne']
  all_goals try (funext u; simp [uvOscTerm])
  all_goals ring

lemma uvOscTerm_tendsto (ω β : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (uvOscTerm ω β n) atTop (𝓝 (0 : ℂ)) := by
  have ht : Tendsto (fun x : ℝ => 1 / x^n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow, zero_pow hn] using
      (tendsto_inv_atTop_zero.pow n : Tendsto (fun x : ℝ => (x⁻¹)^n) atTop (𝓝 ((0:ℝ)^n)))
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (uvOscTerm_norm ω β n hx).le


lemma uv_inverse_cube_integrable {X : ℝ} (hX : 0 < X) :
    IntegrableOn (fun u : ℝ => 1 / u^3) (Ioi X) := by
  simpa [Real.rpow_neg_ofNat] using
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hX

lemma uv_inverse_cube_integral {X : ℝ} (hX : 0 < X) :
    (∫ u in Ioi X, (1 / u^3 : ℝ)) = 1 / (2 * X^2) := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hX
  norm_num [Real.rpow_neg_ofNat] at h
  convert h using 1 <;> ring

lemma uvOscTerm_three_integrable (ω β : ℝ) {X : ℝ} (hX : 0 < X) :
    IntegrableOn (uvOscTerm ω β 3) (Ioi X) := by
  apply (uv_inverse_cube_integrable hX).mono'
    (((uvOscTerm_continuous ω β 3).mono (Ioi_subset_Ioi hX.le)).aestronglyMeasurable
      measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (uvOscTerm_norm ω β 3 (hX.trans hx)).le

lemma uvOscTerm_three_integral_norm (ω β : ℝ) {X : ℝ} (hX : 0 < X) :
    (∫ u in Ioi X, ‖uvOscTerm ω β 3 u‖) = 1 / (2 * X^2) := by
  rw [← uv_inverse_cube_integral hX]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact uvOscTerm_norm ω β 3 (hX.trans hu)

noncomputable def uvOscBoundary (ω β x : ℝ) : ℂ :=
  uvOscTerm ω β 1 x / ((ω : ℂ) * Complex.I)

noncomputable def uvOscSecondBoundary (ω β x : ℝ) : ℂ :=
  (((β : ℂ) * Complex.I - 1) / ((ω : ℂ) * Complex.I)^2) * uvOscTerm ω β 2 x

noncomputable def uvOscThirdRemainder (ω β x : ℝ) : ℂ :=
  -((((β : ℂ) * Complex.I - 1) * ((β : ℂ) * Complex.I - 2)) /
    ((ω : ℂ) * Complex.I)^2) * uvOscTerm ω β 3 x

lemma uvOsc_corrected_primitive_derivative (ω β : ℝ) (hω : ω ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u => uvOscBoundary ω β u - uvOscSecondBoundary ω β u)
      (uvOscTerm ω β 1 x + uvOscThirdRemainder ω β x) x := by
  have hh := ((uvOscTerm_one_derivative ω β hx).div_const ((ω : ℂ) * Complex.I)).sub
    ((uvOscTerm_two_derivative ω β hx).const_mul
      (((β : ℂ) * Complex.I - 1) / ((ω : ℂ) * Complex.I)^2))
  convert! hh using 1 <;> dsimp [uvOscBoundary, uvOscSecondBoundary, uvOscThirdRemainder]
  <;> field_simp [Complex.ofReal_ne_zero.mpr hω, Complex.I_ne_zero] <;> ring

lemma uvOsc_corrected_primitive_tendsto (ω β : ℝ) :
    Tendsto (fun u => uvOscBoundary ω β u - uvOscSecondBoundary ω β u)
      atTop (𝓝 (0 : ℂ)) := by
  have h1 := (uvOscTerm_tendsto ω β (by decide : (1 : ℕ) ≠ 0)).div_const
    ((ω : ℂ) * Complex.I)
  have h2 := (uvOscTerm_tendsto ω β (by decide : (2 : ℕ) ≠ 0)).const_mul
    (((β : ℂ) * Complex.I - 1) / ((ω : ℂ) * Complex.I)^2)
  simpa only [uvOscBoundary, uvOscSecondBoundary, zero_div, mul_zero, sub_zero] using h1.sub h2

lemma uvOscThirdRemainder_continuous (ω β : ℝ) :
    ContinuousOn (uvOscThirdRemainder ω β) (Ioi 0) :=
  continuousOn_const.mul (uvOscTerm_continuous ω β 3)

lemma uvOscThirdRemainder_integrable (ω β : ℝ) {X : ℝ} (hX : 0 < X) :
    IntegrableOn (uvOscThirdRemainder ω β) (Ioi X) :=
  (uvOscTerm_three_integrable ω β hX).const_mul _

/-- Two integrations by parts, with the actual conditional integral selector. -/
theorem uvOsc_tail_expansion (ω β : ℝ) (hω : ω ≠ 0) {X : ℝ} (hX : 0 < X) :
    ImproperIntegrableAtTop (uvOscTerm ω β 1) X ∧
    improperIntegralAtTop (uvOscTerm ω β 1) X =
      -uvOscBoundary ω β X + uvOscSecondBoundary ω β X -
        ∫ u in Ioi X, uvOscThirdRemainder ω β u := by
  have hi := conditional_tail_from_primitive_complete hX
    (uvOscTerm_continuous ω β 1) (uvOscThirdRemainder_continuous ω β)
    (fun u hu => uvOsc_corrected_primitive_derivative ω β hω hu)
    (uvOsc_corrected_primitive_tendsto ω β) (uvOscThirdRemainder_integrable ω β hX)
  refine ⟨⟨_, hi⟩, ?_⟩
  rw [improperIntegralAtTop_eq hi]
  abel

lemma uvOscThirdRemainder_integral_bound (ω β : ℝ) {X : ℝ} (hX : 0 < X) :
    ‖∫ u in Ioi X, uvOscThirdRemainder ω β u‖ ≤
      ‖((β : ℂ) * Complex.I - 1) * ((β : ℂ) * Complex.I - 2) /
        ((ω : ℂ) * Complex.I)^2‖ / (2 * X^2) := by
  calc
    _ ≤ ∫ u in Ioi X, ‖uvOscThirdRemainder ω β u‖ := norm_integral_le_integral_norm _
    _ = _ := by
      simp only [uvOscThirdRemainder, norm_mul, norm_neg]
      rw [integral_const_mul, uvOscTerm_three_integral_norm ω β hX]
      ring

lemma uvOsc_order_factor_bound (β : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    ‖(β : ℂ) * Complex.I - n‖ ≤ |β| + n := by
  calc
    _ ≤ ‖(β : ℂ) * Complex.I‖ + ‖(n : ℂ)‖ := norm_sub_le _ _
    _ = _ := by simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]

/-- An explicit common remainder constant for BOTH signs ω=±2, all bounded
orders, and every positive lower endpoint. No parameterwise cutoff is chosen. -/
theorem uvOsc_tail_uniform_bound (ω β B : ℝ) (hω : |ω| = 2)
    (hβ : |β| ≤ B) {X : ℝ} (hX : 0 < X) :
    ImproperIntegrableAtTop (uvOscTerm ω β 1) X ∧
    ‖improperIntegralAtTop (uvOscTerm ω β 1) X + uvOscBoundary ω β X‖ ≤
      (B + 1) * (B + 4) / (8 * X^2) := by
  have hw0 : ω ≠ 0 := by intro he; simp [he] at hω
  obtain ⟨hi, he⟩ := uvOsc_tail_expansion ω β hw0 hX
  refine ⟨hi, ?_⟩
  have hid : improperIntegralAtTop (uvOscTerm ω β 1) X + uvOscBoundary ω β X =
      uvOscSecondBoundary ω β X - ∫ u in Ioi X, uvOscThirdRemainder ω β u := by
    rw [he]; abel
  rw [hid]
  have h1 : ‖(β : ℂ) * Complex.I - 1‖ ≤ B + 1 :=
    (uvOsc_order_factor_bound β (by norm_num : (0 : ℝ) ≤ 1)).trans (by linarith)
  have h2 : ‖(β : ℂ) * Complex.I - 2‖ ≤ B + 2 :=
    (uvOsc_order_factor_bound β (by norm_num : (0 : ℝ) ≤ 2)).trans (by linarith)
  have hB : 0 ≤ B := (abs_nonneg β).trans hβ
  have hn1 : 0 ≤ ‖(β : ℂ) * Complex.I - 1‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖(β : ℂ) * Complex.I - 2‖ := norm_nonneg _
  have hp := mul_le_mul h1 h2 hn2 (by linarith : 0 ≤ B + 1)
  have hb := norm_sub_le (uvOscSecondBoundary ω β X)
    (∫ u in Ioi X, uvOscThirdRemainder ω β u)
  have ht := uvOscThirdRemainder_integral_bound ω β hX
  have hs : ‖uvOscSecondBoundary ω β X‖ =
      ‖(β : ℂ) * Complex.I - 1‖ / (4 * X^2) := by
    simp [uvOscSecondBoundary, norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, hω, uvOscTerm_norm ω β 2 hX]
    <;> ring
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, hω, mul_one] at ht
  rw [hs] at hb
  have hX2 : 0 < X^2 := sq_pos_of_pos hX
  have hb1 := (div_le_div_iff_of_pos_right (by positivity : 0 < 4*X^2)).mpr h1
  have hb2 := (div_le_div_iff_of_pos_right (by positivity : 0 < 8*X^2)).mpr hp
  calc
    _ ≤ ‖(β : ℂ) * Complex.I - 1‖ / (4 * X^2) +
        (‖(β : ℂ) * Complex.I - 1‖ * ‖(β : ℂ) * Complex.I - 2‖) / (8 * X^2) := by
      apply hb.trans
      apply add_le_add_right
      calc
        _ ≤ (‖(β : ℂ) * Complex.I - 1‖ * ‖(β : ℂ) * Complex.I - 2‖) / 2^2 / (2 * X^2) := ht
        _ = _ := by ring
    _ ≤ (B+1)/(4*X^2) + ((B+1)*(B+2))/(8*X^2) := add_le_add hb1 hb2
    _ = _ := by ring


/-- The complex-power kernel printed in the manuscript, with the principal
complex logarithm. All source theorems below keep the domain x>0 explicit. -/
noncomputable def uvSourceOscKernel (ω β x : ℝ) : ℂ :=
  Complex.exp (((ω * x : ℝ) : ℂ) * Complex.I) *
    (x : ℂ) ^ ((β : ℂ) * Complex.I - 1)

lemma uvSourceOscKernel_eq_term (ω β : ℝ) {x : ℝ} (hx : 0 < x) :
    uvSourceOscKernel ω β x = uvOscTerm ω β 1 x := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  unfold uvSourceOscKernel uvOscTerm uvOscPhase
  rw [Complex.cpow_def_of_ne_zero hxC, mul_sub, mul_one, Complex.exp_sub,
    Complex.exp_log hxC, ← mul_div_assoc, ← Complex.exp_add]
  simp only [pow_one]
  congr 2
  rw [← Complex.ofReal_log hx.le]
  push_cast
  ring

/-- The positive-domain congruence needed for the actual conditional integral;
it does not replace the source kernel on negative arguments. -/
theorem conditional_tail_congr_positive
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → V} {X : ℝ} {v : V} (hX : 0 < X)
    (heq : ∀ u > 0, f u = g u) (hf : HasImproperIntegralAtTop f X v) :
    HasImproperIntegralAtTop g X v := by
  apply hf.congr'
  filter_upwards [eventually_ge_atTop X] with R hR
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hR] at hu
  exact heq u (hX.trans_le hu.1)

/-- Exact source kernel, signed leading term, and one explicit remainder
constant valid for all |β|≤B, both oscillation signs, and every X>0. -/
theorem uvSourceOsc_tail_uniform_bound (ω β B : ℝ) (hω : |ω| = 2)
    (hβ : |β| ≤ B) {X : ℝ} (hX : 0 < X) :
    ImproperIntegrableAtTop (uvSourceOscKernel ω β) X ∧
    ‖improperIntegralAtTop (uvSourceOscKernel ω β) X +
      uvSourceOscKernel ω β X / ((ω : ℂ) * Complex.I)‖ ≤
        (B + 1) * (B + 4) / (8 * X^2) := by
  obtain ⟨hi, hb⟩ := uvOsc_tail_uniform_bound ω β B hω hβ hX
  have hsource := conditional_tail_congr_positive hX
    (fun u hu => (uvSourceOscKernel_eq_term ω β hu).symm)
    (hasImproperIntegralAtTop_improperIntegralAtTop hi)
  refine ⟨⟨_, hsource⟩, ?_⟩
  rw [improperIntegralAtTop_eq hsource, uvSourceOscKernel_eq_term ω β hX]
  exact hb

end Mukanov

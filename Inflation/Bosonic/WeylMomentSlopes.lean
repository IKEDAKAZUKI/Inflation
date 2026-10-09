import Inflation.Bosonic.WeylHilbertSchmidt
import Inflation.Bosonic.PurificationCovariance

/-! First and second characteristic limits are derived from the original
finite-energy quadrature graphs. Dominating sequences are actual square-root
column moments, so no unbounded expectation is interchanged without control. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass Filter Topology MeasureTheory
open scoped ENNReal ComplexOrder

def densityRawDirection (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (a : JointQuadratureDirection) : FockOperator (ℕ × ℕ) :=
  realHSCombination a (quadratureOnSqrt rho.operator rho.positive he)

lemma density_raw_direction_hs (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (a : JointQuadratureDirection) : IsFockHilbertSchmidt (densityRawDirection rho he a) :=
  real_hs_combination_hs a _ (quadrature_on_sqrt_hs rho.operator rho.positive he)

lemma common_weyl_difference_bound (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ))
    (R : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ)) (hR : ∀ i, HasQuadratureImage i x (R i)) (t : ℝ) :
    ‖jointWeyl (t • a) x-x‖ ≤ ‖∑ i, (a i : ℂ) • R i‖*|t| := by
  rw [joint_weyl_common_duhamel a x R hR t]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=t) (C:=‖∑ i, (a i : ℂ) • R i‖)
    (f:=fun s => Complex.I • jointWeyl (s • a) (∑ i, (a i : ℂ) • R i))
    (fun s _ => by rw [norm_smul,Complex.norm_I,one_mul,joint_weyl_flow_norm])
  simpa only [sub_zero] using h

lemma common_weyl_slope_bound (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ))
    (R : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ)) (hR : ∀ i, HasQuadratureImage i x (R i))
    (t : ℝ) (ht : t ≠ 0) :
    ‖(t : ℂ)⁻¹ • (jointWeyl (t • a) x-x)‖ ≤ ‖∑ i, (a i : ℂ) • R i‖ := by
  have hb := common_weyl_difference_bound a x R hR t
  have ha : |t| ≠ 0 := abs_ne_zero.mpr ht
  calc
    _ = |t|⁻¹ * ‖jointWeyl (t • a) x-x‖ := by simp [norm_smul]
    _ ≤ |t|⁻¹ * (‖∑ i, (a i : ℂ) • R i‖*|t|) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (abs_nonneg t))
    _ = _ := by field_simp

lemma density_weyl_slope_column_bound (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (a : JointQuadratureDirection) (t : ℝ) (k : ℕ × ℕ) :
    ‖densityWeylSlope rho a t (ket k)‖ ≤ ‖densityRawDirection rho he a (ket k)‖ := by
  by_cases ht : t=0
  · subst t
    simp [densityWeylSlope]
  · simpa only [densityWeylSlope,densityRawDirection,realHSCombination,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sum_apply] using
      common_weyl_slope_bound a (CFC.sqrt rho.operator (ket k))
        (fun i => quadratureOnSqrt rho.operator rho.positive he i (ket k))
        (fun i => quadrature_on_sqrt_domain rho.operator rho.positive he i (ket k)) t ht

lemma density_weyl_slope_column_limit (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (a : JointQuadratureDirection) (k : ℕ × ℕ) :
    Tendsto (fun t : ℝ => densityWeylSlope rho a t (ket k)) (𝓝[≠] 0)
      (𝓝 (Complex.I • densityRawDirection rho he a (ket k))) := by
  have h := (joint_weyl_common_generator a (CFC.sqrt rho.operator (ket k))
    (fun i => quadratureOnSqrt rho.operator rho.positive he i (ket k))
    (fun i => quadrature_on_sqrt_domain rho.operator rho.positive he i (ket k))).tendsto_slope_zero
  convert! h using 1 <;>
    simp only [zero_add,sub_zero,zero_smul,joint_weyl_zero,ContinuousLinearMap.id_apply,
    RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.ofReal_inv,Complex.ofReal_inv,densityWeylSlope,
    densityRawDirection,realHSCombination,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply] <;> rfl

/-- Quadratic characteristic limit obtained by dominated convergence of the
actual square-root column difference quotients. -/
theorem finite_energy_weyl_quadratic_limit (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (a : JointQuadratureDirection) :
    Tendsto (fun t : ℝ => 2*(1-(densityWeylCharacteristic rho (t • a)).re)/t^2)
      (𝓝[≠] 0) (𝓝 (fockHSSquare (densityRawDirection rho he a))) := by
  have hs := density_raw_direction_hs rho he a
  have hl : Tendsto (fun t : ℝ => ∑' k, ‖densityWeylSlope rho a t (ket k)‖^2)
      (𝓝[≠] 0) (𝓝 (∑' k, ‖densityRawDirection rho he a (ket k)‖^2)) := by
    apply tendsto_tsum_of_dominated_convergence hs
    · intro k
      simpa only [norm_smul,Complex.norm_I,one_mul] using
        (density_weyl_slope_column_limit rho he a k).norm.pow 2
    · exact Filter.Eventually.of_forall (fun t k => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (density_weyl_slope_column_bound rho he a t k) 2)
  change Tendsto (fun t : ℝ => fockHSSquare (densityWeylSlope rho a t)) (𝓝[≠] 0)
    (𝓝 (fockHSSquare (densityRawDirection rho he a))) at hl
  simp_rw [density_weyl_slope_square] at hl
  exact hl

lemma density_weyl_slope_root_pairing (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) (t : ℝ) :
    fockHSInner (CFC.sqrt rho.operator) (densityWeylSlope rho a t) =
      (t : ℂ)⁻¹*(densityWeylCharacteristic rho (t • a)-1) := by
  have hQ := density_sqrt_hs rho
  have hW := (hs_left_ideal (jointWeyl (t • a)) _ hQ).1
  rw [densityWeylSlope,fock_hs_inner_smul_right _ _ _ hQ (hs_sub _ _ hW hQ),
    fock_hs_inner_sub_right _ _ _ hQ hW hQ,density_sqrt_bounded_trace,density_sqrt_hs_inner]
  rfl

/-- Actual first derivative of the same characteristic, with a controlled
summation over the same original square-root columns. -/
theorem finite_energy_weyl_characteristic_derivative (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (a : JointQuadratureDirection) :
    HasDerivAt (fun t : ℝ => densityWeylCharacteristic rho (t • a))
      (Complex.I * fockHSInner (CFC.sqrt rho.operator) (densityRawDirection rho he a)) 0 := by
  have hQ := density_sqrt_hs rho
  have hR := density_raw_direction_hs rho he a
  have hs := (hs_column_norm_product_summable (CFC.sqrt rho.operator) (densityRawDirection rho he a) hQ hR).1
  have hl : Tendsto (fun t : ℝ => ∑' k, inner ℂ (CFC.sqrt rho.operator (ket k))
        (densityWeylSlope rho a t (ket k))) (𝓝[≠] 0)
      (𝓝 (∑' k, inner ℂ (CFC.sqrt rho.operator (ket k))
        (Complex.I • densityRawDirection rho he a (ket k)))) := by
    apply tendsto_tsum_of_dominated_convergence hs
    · intro k
      exact tendsto_const_nhds.inner (density_weyl_slope_column_limit rho he a k)
    · exact Filter.Eventually.of_forall (fun t k =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (density_weyl_slope_column_bound rho he a t k) (norm_nonneg _)))
  simp only [inner_smul_right,tsum_mul_left] at hl
  change Tendsto (fun t : ℝ => fockHSInner (CFC.sqrt rho.operator) (densityWeylSlope rho a t)) _
    (𝓝 (Complex.I*fockHSInner (CFC.sqrt rho.operator) (densityRawDirection rho he a))) at hl
  rw [hasDerivAt_iff_tendsto_slope_zero]
  convert! hl using 1 <;>
    simp only [density_weyl_slope_root_pairing,zero_add,sub_zero,zero_smul,
    density_weyl_characteristic_zero,RCLike.real_smul_eq_coe_smul (K:=ℂ),
    RCLike.ofReal_inv,Complex.ofReal_inv,smul_eq_mul] <;> rfl

lemma density_raw_direction_mean (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (a : JointQuadratureDirection) :
    fockHSInner (CFC.sqrt rho.operator) (densityRawDirection rho he a) =
      ((∑ i, a i*densityQuadratureMean rho he i : ℝ):ℂ) := by
  rw [densityRawDirection,real_hs_combination_inner _ _ _ (density_sqrt_hs rho)
    (quadrature_on_sqrt_hs rho.operator rho.positive he)]
  simp only [density_mean_as_complex,Complex.ofReal_sum,Complex.ofReal_mul]

lemma density_raw_direction_square (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (a : JointQuadratureDirection) :
    fockHSSquare (densityRawDirection rho he a) =
      ∑ i, ∑ j, a i*(finiteEnergyCovariance rho he i j+
        densityQuadratureMean rho he i*densityQuadratureMean rho he j)*a j := by
  rw [fock_hs_square_inner _ (density_raw_direction_hs rho he a)]
  simp only [purification_intrinsic_covariance_raw,sub_add_cancel]
  exact real_hs_combination_gram a a _ (quadrature_on_sqrt_hs rho.operator rho.positive he)

end Inflation.Bosonic

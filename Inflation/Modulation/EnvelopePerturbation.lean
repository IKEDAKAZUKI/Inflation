import Inflation.Modulation.FeatureNormalizedError

/-! A relative row perturbation controls the power fraction uniformly over
all beam-splitter phases and all nonzero physical rows. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features

theorem row_norm_sq_le_mass (w : Row4) : ‖w‖^2≤rowMass w := by
  have hD := rowMass_nonneg w
  have hn : ‖w‖≤Real.sqrt (rowMass w) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) hD).mpr
    simpa only [sq_abs] using row_square_le_mass w i
  nlinarith [Real.sq_sqrt hD,norm_nonneg w,Real.sqrt_nonneg (rowMass w)]

theorem row_square_difference_bound (v w : Row4) (a : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (hvw : ‖v-w‖≤a*‖w‖) (i : Phase) : |(v i)^2-(w i)^2|≤3*a*rowMass w := by
  have hi : |v i-w i|≤a*‖w‖ := (norm_le_pi_norm (v-w) i).trans hvw
  have hw : |w i|≤‖w‖ := norm_le_pi_norm w i
  have hvi : |v i|≤(1+a)*‖w‖ := by
    have hn : ‖v‖≤‖w‖+‖v-w‖ := by
      have hh := norm_add_le w (v-w)
      simpa only [add_sub_cancel] using hh
    have hj : |v i|≤‖v‖ := norm_le_pi_norm v i
    nlinarith
  have hsum : |v i+w i|≤(2+a)*‖w‖ := by
    have hh := abs_add_le (v i) (w i)
    nlinarith
  have hprod := mul_le_mul hi hsum (abs_nonneg _) (mul_nonneg ha (norm_nonneg w))
  have hcoeff : a*(2+a)≤3*a := by nlinarith
  have hmass := mul_le_mul_of_nonneg_left (row_norm_sq_le_mass w) (mul_nonneg (by norm_num : (0 : ℝ)≤3) ha)
  have hcoefmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖w‖)
  rw [show (v i)^2-(w i)^2=(v i-w i)*(v i+w i) by ring,abs_mul]
  nlinarith only [hprod,hmass,hcoefmul]

theorem row_quadratic_differences (v w : Row4) (a : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (hvw : ‖v-w‖≤a*‖w‖) :
    |rowMass v-rowMass w|≤12*a*rowMass w ∧
    |rowSq (systemRow v)-rowSq (systemRow w)|≤6*a*rowMass w := by
  have h0 := row_square_difference_bound v w a ha ha1 hvw (0,0)
  have h1 := row_square_difference_bound v w a ha ha1 hvw (0,1)
  have h2 := row_square_difference_bound v w a ha ha1 hvw (1,0)
  have h3 := row_square_difference_bound v w a ha ha1 hvw (1,1)
  constructor
  · have he : rowMass v-rowMass w=
        ((v (0,0))^2-(w (0,0))^2)+((v (0,1))^2-(w (0,1))^2)+
        ((v (1,0))^2-(w (1,0))^2)+((v (1,1))^2-(w (1,1))^2) := by
      rw [rowMass_coordinates,rowMass_coordinates]
      ring
    rw [he]
    calc
      _ ≤ |((v (0,0))^2-(w (0,0))^2)+((v (0,1))^2-(w (0,1))^2)+
        ((v (1,0))^2-(w (1,0))^2)|+|(v (1,1))^2-(w (1,1))^2| := abs_add_le _ _
      _ ≤ (|((v (0,0))^2-(w (0,0))^2)+((v (0,1))^2-(w (0,1))^2)|+
          |(v (1,0))^2-(w (1,0))^2|)+|(v (1,1))^2-(w (1,1))^2| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|(v (0,0))^2-(w (0,0))^2|+|(v (0,1))^2-(w (0,1))^2|)+
          |(v (1,0))^2-(w (1,0))^2|)+|(v (1,1))^2-(w (1,1))^2| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ _ := by linarith
  · have he : rowSq (systemRow v)-rowSq (systemRow w)=
        ((v (0,0))^2-(w (0,0))^2)+((v (0,1))^2-(w (0,1))^2) := by
      dsimp [rowSq,rowDot,systemRow]
      ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith)

theorem feature_fraction_relative_error (v w : Row4) (hw : w ≠ 0) (a : ℝ)
    (ha : 0≤a) (hasmall : a≤1/24) (hvw : ‖v-w‖≤a*‖w‖) :
    |featureEnvelopeFraction v-featureEnvelopeFraction w|≤36*a := by
  let D := rowMass w
  let S := rowSq (systemRow w)
  let d := rowMass v-D
  let s := rowSq (systemRow v)-S
  have hD : 0<D := rowMass_pos w hw
  have hS : 0≤S := rowSq_nonneg _
  have hSD : S≤D := le_add_of_nonneg_right (rowSq_nonneg (environmentRow w))
  obtain ⟨hd,hs⟩ := row_quadratic_differences v w a ha (by linarith) hvw
  have ha0 : |S/(2*D)|≤1/2 := by
    rw [abs_of_nonneg (div_nonneg hS (by positivity))]
    apply (div_le_iff₀ (by positivity : 0<2*D)).mpr
    linarith
  have hn : |s/(2*D)|≤3*a := by
    rw [abs_div,abs_of_pos (by positivity : 0<2*D)]
    apply (div_le_iff₀ (by positivity : 0<2*D)).mpr
    nlinarith only [hs]
  have hv : |d/(2*D)|≤6*a := by
    rw [abs_div,abs_of_pos (by positivity : 0<2*D)]
    apply (div_le_iff₀ (by positivity : 0<2*D)).mpr
    nlinarith only [hd]
  have hsmall : 6*a≤1/4 := by linarith
  have hden : 0<rowMass v := by
    have hh := (abs_le.mp hd).1
    dsimp [D] at *
    nlinarith
  have hb : 1/2+d/(2*D) ≠ 0 := by have hh := (abs_le.mp hv).1;linarith
  have h := normalized_ratio_error (S/(2*D)) (s/(2*D)) (d/(2*D)) (1/2) (3*a) (6*a) ha0 hn hv hsmall
  have hid : (S/(2*D)+s/(2*D))/(1/2+d/(2*D))-2*(S/(2*D))=
      featureEnvelopeFraction v-featureEnvelopeFraction w := by
    dsimp [featureEnvelopeFraction,s,d,S]
    change (rowSq (systemRow w)/(2*D)+(rowSq (systemRow v)-rowSq (systemRow w))/(2*D))/
      (1/2+(rowMass v-D)/(2*D))-2*(rowSq (systemRow w)/(2*D))=
      rowSq (systemRow v)/rowMass v-rowSq (systemRow w)/D
    field_simp [hD.ne',hden.ne',hb]
    ring
  rw [hid] at h
  convert! h using 1
  ring

end Inflation.Modulation

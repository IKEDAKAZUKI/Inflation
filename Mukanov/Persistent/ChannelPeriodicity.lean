import Mukanov.Persistent.UVPositiveScale
import Mukanov.Gaussian.PureEnvironmentTail
import Mukanov.Gaussian.OneEnvironmentContinuity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The symplectic two-dimensional identity also controls cross terms. -/
lemma omega2_cross_norm (A B : Mat2) :
    ‖A * Mat2.omega * B.transpose‖ ≤ ‖A‖ * ‖B‖ := by
  calc
    _ ≤ ‖A * Mat2.omega‖ * ‖B.transpose‖ := norm_mul_le _ _
    _ ≤ (‖A‖ * ‖Mat2.omega‖) * ‖B.transpose‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by simp only [Mat2.transpose, omega2_opNorm, real_opNorm_transpose, mul_one]

/-- Sharp operator-norm determinant difference, derived without a choice of
singular vectors or invertibility of either matrix. -/
theorem det2_difference_opNorm (A D : Mat2) :
    |Matrix.det A - Matrix.det D| ≤ (‖A‖ + ‖D‖) * ‖A-D‖ := by
  have he : (Matrix.det A - Matrix.det D) • Mat2.omega =
      (A-D)*Mat2.omega*A.transpose + D*Mat2.omega*(A-D).transpose := by
    have hA : A*Mat2.omega*A.transpose=Matrix.det A • Mat2.omega :=
      Mat2.mul_omega_mul_transpose A
    have hD : D*Mat2.omega*D.transpose=Matrix.det D • Mat2.omega :=
      Mat2.mul_omega_mul_transpose D
    rw [sub_smul,← hA,← hD]
    simp only [Mat2.transpose,Matrix.transpose_sub]
    noncomm_ring
  have hn : ‖(Matrix.det A-Matrix.det D) • Mat2.omega‖ =
      |Matrix.det A-Matrix.det D| := by
    rw [norm_smul, Real.norm_eq_abs, omega2_opNorm, mul_one]
  rw [← hn, he]
  calc
    _ ≤ ‖(A-D)*Mat2.omega*A.transpose‖ + ‖D*Mat2.omega*(A-D).transpose‖ := norm_add_le _ _
    _ ≤ ‖A-D‖*‖A‖ + ‖D‖*‖A-D‖ := add_le_add (omega2_cross_norm _ _) (omega2_cross_norm _ _)
    _ = _ := by ring

lemma systemBlock_eq_compression (A : Mat4) :
    systemBlock A = selectMode 0 * A * (selectMode 0).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [systemBlock, selectMode, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem systemBlock_opNorm_le (A : Mat4) : ‖systemBlock A‖ ≤ ‖A‖ := by
  rw [systemBlock_eq_compression]
  calc
    _ ≤ ‖selectMode 0 * A‖ * ‖(selectMode 0).transpose‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖selectMode 0‖ * ‖A‖) * ‖(selectMode 0).transpose‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖A‖ := by rw [real_opNorm_transpose, selectMode_opNorm]; ring

@[simp] lemma systemBlock_neg (A : Mat4) : systemBlock (-A) = -systemBlock A := rfl
@[simp] lemma systemBlock_sub (A D : Mat4) : systemBlock (A-D) = systemBlock A-systemBlock D := rfl
@[simp] lemma systemBlock_add (A D : Mat4) : systemBlock (A+D) = systemBlock A+systemBlock D := rfl

theorem systemDet_antiperiodic_bound (A D : Mat4) :
    |Matrix.det (systemBlock A)-Matrix.det (systemBlock D)| ≤
      (‖A‖+‖D‖)*‖A+D‖ := by
  have hn : Matrix.det (-systemBlock D) = Matrix.det (systemBlock D) := by
    simp [Matrix.det_fin_two]
  have h := det2_difference_opNorm (systemBlock A) (-systemBlock D)
  rw [hn, norm_neg, sub_neg_eq_add, ← systemBlock_add] at h
  exact h.trans (mul_le_mul (add_le_add (systemBlock_opNorm_le A) (systemBlock_opNorm_le D))
    (systemBlock_opNorm_le (A+D)) (norm_nonneg _) (by positivity))

noncomputable def freeRotation2 (t : ℝ) : Mat2 :=
  Real.cos t • (1:Mat2) - Real.sin t • Mat2.omega

lemma freeRotation2_det (t : ℝ) : Matrix.det (freeRotation2 t) = 1 := by
  simp [freeRotation2, Matrix.det_fin_two, Mat2.omega]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma systemBlock_mul_freeRotation (S : Mat4) (t : ℝ) :
    systemBlock (S*freeRotation4 t) = systemBlock S*freeRotation2 t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [systemBlock, freeRotation4, freeRotation2, omega4, Mat2.omega,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- Only the local free preparation rotation is removed. This does not assert
invariance of the full noise matrix for an anisotropic environment. -/
theorem systemDet_mul_freeRotation (S : Mat4) (t : ℝ) :
    Matrix.det (systemBlock (S*freeRotation4 t)) = Matrix.det (systemBlock S) := by
  rw [systemBlock_mul_freeRotation, Matrix.det_mul, freeRotation2_det, mul_one]

lemma kBS4_opNorm : ‖BS4.kBS4‖ = 1 := by
  apply orthogonal4_opNorm
  have ht : BS4.kBS4.transpose = -BS4.kBS4 := by
    ext i j
    rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
    fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
      norm_num [BS4.kBS4, BS4.toMat4, BS4.kBS, BS4.modeMatrix]
  rw [ht, neg_mul, kBS4_mul_self, neg_neg]

/-- Unit Lipschitz constant in the actual Euclidean operator norm. -/
theorem bsRotation4_lipschitz (alpha beta : ℝ) :
    ‖bsRotation4 alpha-bsRotation4 beta‖ ≤ |alpha-beta| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ)) (f := bsRotation4)
    (f' := fun t => BS4.kBS4*bsRotation4 t) (C := 1)
    (fun t _ => (bsRotation4_hasDerivAt t).hasDerivWithinAt)
    (fun t _ => (norm_mul_le _ _).trans_eq (by rw [kBS4_opNorm, bsRotation4_opNorm, one_mul]))
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ beta) (mem_univ alpha)
  simpa only [one_mul, Real.norm_eq_abs] using h

lemma bsRotation4_add_pi (t : ℝ) : bsRotation4 (t+Real.pi) = -bsRotation4 t := by
  rw [bsRotation4_scalar_form, bsRotation4_scalar_form]
  simp only [Real.cos_add_pi, Real.sin_add_pi, neg_smul]
  abel

lemma bsRotation4_sub_pi (t : ℝ) : bsRotation4 (t-Real.pi) = -bsRotation4 t := by
  rw [bsRotation4_scalar_form, bsRotation4_scalar_form]
  simp only [Real.cos_sub_pi, Real.sin_sub_pi, neg_smul]
  abel

end Mukanov

namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable def periodShift (r t : ℝ) : ℝ := t * Real.exp (logPreparationPeriod r)
noncomputable def turnHalfPeriod (r : ℝ) : ℝ := (r/2) * logPreparationPeriod r

lemma logPreparationPeriod_pos {r : ℝ} (hr : r ≠ 0) : 0 < logPreparationPeriod r :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hr)

lemma periodShift_ge {r t : ℝ} (hr : r ≠ 0) (ht : 0 ≤ t) : t ≤ periodShift r t := by
  have he := Real.one_le_exp (logPreparationPeriod_pos hr).le
  simpa only [mul_one, periodShift] using mul_le_mul_of_nonneg_left he ht

lemma turnHalfPeriod_eq {r : ℝ} (hr : r ≠ 0) :
    turnHalfPeriod r = if 0 < r then Real.pi else -Real.pi := by
  unfold turnHalfPeriod logPreparationPeriod
  split_ifs with hpos
  · rw [abs_of_pos hpos]; field_simp
  · have hneg : r < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hr
    rw [abs_of_neg hneg]; field_simp

lemma theta_interval_difference {d : UVKernelData} {xMin cK t b : ℝ}
    (h : UVHypotheses d xMin cK) (ht : xMin ≤ t) (hb : xMin ≤ b) :
    d.theta b-d.theta t = (1/2:ℝ) * ∫ u in t..b, d.r u/u := by
  unfold UVKernelData.theta
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left
    (h.turnLocallyIntegrable d.xStar h.xStar_mem b hb)
    (h.turnLocallyIntegrable d.xStar h.xStar_mem t ht)]

/-- Derived from theta's defining integral, not an independent assumption. -/
lemma theta_interval_error_identity {d : UVKernelData} {xMin cK t b : ℝ}
    (h : UVHypotheses d xMin cK) (ht : xMin ≤ t) (htb : t ≤ b) :
    d.theta b-d.theta t-(d.rInf/2)*Real.log (b/t) =
      (1/2:ℝ) * ∫ u in t..b, (d.r u-d.rInf)/u := by
  have htp : 0<t := h.xMin_pos.trans_le ht
  have hbp : 0<b := htp.trans_le htb
  have hc : ContinuousOn (fun u : ℝ => d.rInf/u) (uIcc t b) := by
    apply continuousOn_const.div continuousOn_id
    intro u hu
    rw [uIcc_of_le htb] at hu
    exact ne_of_gt (htp.trans_le hu.1)
  have hi : IntervalIntegrable (fun u : ℝ => d.rInf/u) volume t b := hc.intervalIntegrable
  have hcint : (∫ u in t..b, d.rInf/u) = d.rInf*Real.log (b/t) := by
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul,
      integral_inv_of_pos htp hbp]
  rw [theta_interval_difference h ht (ht.trans htb)]
  simp only [sub_div, intervalIntegral.integral_sub
    (h.turnLocallyIntegrable t ht b (ht.trans htb)) hi, hcint]
  ring

theorem theta_interval_error_bound {d : UVKernelData} {xMin cK t b : ℝ}
    (h : UVHypotheses d xMin cK) (ht : xMin ≤ t) (htb : t ≤ b) :
    |d.theta b-d.theta t-(d.rInf/2)*Real.log (b/t)| ≤ d.epsTurn t/2 := by
  have htp : 0<t := h.xMin_pos.trans_le ht
  have hb : |∫ u in t..b, (d.r u-d.rInf)/u| ≤ d.epsTurn t := by
    calc
      _ ≤ ∫ u in t..b, |(d.r u-d.rInf)/u| := intervalIntegral.abs_integral_le_integral_abs htb
      _ = ∫ u in Ioc t b, |d.r u-d.rInf|/u := by
        rw [intervalIntegral.integral_of_le htb]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        change |(d.r u-d.rInf)/u|=|d.r u-d.rInf|/u
        rw [abs_div, abs_of_pos (htp.trans hu.1)]
      _ ≤ ∫ u in Ici t, |d.r u-d.rInf|/u := by
        apply setIntegral_mono_set (h.turnTail_integrable ht)
        · filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
          exact div_nonneg (abs_nonneg _) (htp.le.trans hu)
        · exact Eventually.of_forall (fun u hu => hu.1.le)
      _ ≤ d.epsTurn t := h.turnTail t ht
  rw [theta_interval_error_identity h ht htb, abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith

/-- Exact preparation shift and the manuscript turn-tail bound. -/
theorem theta_onePeriod_error {d : UVKernelData} {xMin cK t : ℝ}
    (h : UVHypotheses d xMin cK) (ht : xMin ≤ t) :
    |d.theta (periodShift d.rInf t)-d.theta t-turnHalfPeriod d.rInf| ≤ d.epsTurn t/2 := by
  have htp : 0<t := h.xMin_pos.trans_le ht
  have he : Real.log (periodShift d.rInf t/t) = logPreparationPeriod d.rInf := by
    unfold periodShift
    rw [mul_div_cancel_left₀ _ (ne_of_gt htp), Real.log_exp]
  have hb := theta_interval_error_bound h ht (periodShift_ge h.rInf_ne_zero htp.le)
  rwa [he] at hb

lemma bsRotation4_add_halfPeriod (alpha : ℝ) {r : ℝ} (hr : r ≠ 0) :
    bsRotation4 (alpha+turnHalfPeriod r) = -bsRotation4 alpha := by
  rw [turnHalfPeriod_eq hr]
  split_ifs
  · exact bsRotation4_add_pi alpha
  · simpa only [sub_eq_add_neg] using bsRotation4_sub_pi alpha

/-- Actual inverse rotations, with phase error derived from theta. -/
theorem bsRotation4_inverse_onePeriod {d : UVKernelData} {xMin cK t : ℝ}
    (h : UVHypotheses d xMin cK) (ht : xMin ≤ t) :
    ‖(bsRotation4 (d.theta (periodShift d.rInf t)))⁻¹+
      (bsRotation4 (d.theta t))⁻¹‖ ≤ d.epsTurn t/2 := by
  have hi (alpha : ℝ) : (bsRotation4 alpha)⁻¹=(bsRotation4 alpha).transpose :=
    orthogonal4_inverse (BS4.rotation4_orthogonal alpha)
  rw [hi,hi,← Matrix.transpose_add,opNorm_transpose4]
  have hb := bsRotation4_lipschitz (d.theta (periodShift d.rInf t))
    (d.theta t+turnHalfPeriod d.rInf)
  rw [bsRotation4_add_halfPeriod _ h.rInf_ne_zero,sub_neg_eq_add] at hb
  have he : d.theta (periodShift d.rInf t)-(d.theta t+turnHalfPeriod d.rInf)=
      d.theta (periodShift d.rInf t)-d.theta t-turnHalfPeriod d.rInf := by ring
  rw [he] at hb
  exact hb.trans (theta_onePeriod_error h ht)

end Mukanov

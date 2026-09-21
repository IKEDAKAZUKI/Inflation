import Mukanov.QSI.BesselWronskian

namespace Mukanov

/-- Standard first-kind Hankel function on the local noninteger-order chart. -/
noncomputable def qsiHankel1Noninteger (nu z : ℝ) : ℂ :=
  (qsiBesselJ nu z : ℂ)+(qsiBesselYNoninteger nu z : ℂ)*Complex.I

/-- The exact phase and scale in the manuscript; its phase is not approximated. -/
noncomputable def qsiHankelPhase (nu : ℝ) : ℂ :=
  ((Real.sqrt Real.pi/2 : ℝ) : ℂ)*Complex.exp (((Real.pi*(2*nu+1)/4 : ℝ) : ℂ)*Complex.I)
noncomputable def qsiHankelPhi (nu z : ℝ) : ℂ := qsiHankelPhase nu*qsiHankel1Noninteger nu z
noncomputable def qsiHankelMomentum (nu z : ℝ) : ℂ :=
  -(qsiHankelPhase nu*((z : ℂ)*qsiHankel1Noninteger (nu-1) z+
    ((3/2-nu : ℝ) : ℂ)*qsiHankel1Noninteger nu z))

noncomputable def qsiHankelS (nu z : ℝ) : ℝ :=
  Real.pi/4*(qsiBesselJ nu z^2+qsiBesselYNoninteger nu z^2)
noncomputable def qsiHankelQ (nu z : ℝ) : ℝ :=
  -Real.pi/4*(z*(qsiBesselJ nu z*qsiBesselJ (nu-1) z+
    qsiBesselYNoninteger nu z*qsiBesselYNoninteger (nu-1) z)+
    (3/2-nu)*(qsiBesselJ nu z^2+qsiBesselYNoninteger nu z^2))

lemma qsiHankelPhase_normSq (nu : ℝ) : Complex.normSq (qsiHankelPhase nu)=Real.pi/4 := by
  simp [qsiHankelPhase,Complex.normSq_mul,Complex.normSq_eq_norm_sq,Complex.norm_exp,
    Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs,Real.sq_sqrt Real.pi_pos.le]
  norm_num

/-- Exact phase cancellation, not replacement by a neighboring normalized mode. -/
theorem qsiHankelPhi_normSq (nu z : ℝ) : Complex.normSq (qsiHankelPhi nu z)=qsiHankelS nu z := by
  rw [qsiHankelPhi,Complex.normSq_mul,qsiHankelPhase_normSq]
  simp [qsiHankelS,qsiHankel1Noninteger,Complex.normSq_apply]
  ring

lemma qsiHankel_product (nu z : ℝ) :
    star (qsiHankelPhi nu z)*qsiHankelMomentum nu z =
      -((Real.pi/4 : ℝ) : ℂ)*
        (star (qsiHankel1Noninteger nu z)*((z : ℂ)*qsiHankel1Noninteger (nu-1) z+
          ((3/2-nu : ℝ) : ℂ)*qsiHankel1Noninteger nu z)) := by
  have hs : star (qsiHankelPhase nu)*qsiHankelPhase nu=((Real.pi/4 : ℝ) : ℂ) := by
    change (starRingEnd ℂ) (qsiHankelPhase nu)*qsiHankelPhase nu=_
    rw [← Complex.normSq_eq_conj_mul_self,qsiHankelPhase_normSq]
  unfold qsiHankelPhi qsiHankelMomentum
  rw [star_mul]
  calc
    _ = -(star (qsiHankelPhase nu)*qsiHankelPhase nu)*
      (star (qsiHankel1Noninteger nu z)*((z : ℂ)*qsiHankel1Noninteger (nu-1) z+
        ((3/2-nu : ℝ) : ℂ)*qsiHankel1Noninteger nu z)) := by ring
    _ = _ := by rw [hs]

theorem qsiHankel_product_re (nu z : ℝ) :
    (star (qsiHankelPhi nu z)*qsiHankelMomentum nu z).re=qsiHankelQ nu z := by
  rw [qsiHankel_product]
  simp [qsiHankelQ,qsiHankel1Noninteger,Complex.mul_re,Complex.mul_im]
  ring

/-- Signed normalization for the actual canonical noninteger Hankel amplitudes.
The Wronskian follows from convergent 0F1 and Gamma reflection, not decimals. -/
theorem qsiHankel_signed_normalization {nu z : ℝ} (hz : 0 < z)
    (hs : Real.sin (Real.pi*nu) ≠ 0) :
    (star (qsiHankelPhi nu z)*qsiHankelMomentum nu z).im=(-1/2 : ℝ) := by
  have h := (eq_div_iff Real.pi_ne_zero).mp (qsiBessel_cross_wronskian hz hs)
  rw [qsiHankel_product]
  simp [qsiHankel1Noninteger,Complex.mul_re,Complex.mul_im]
  nlinarith only [h]

noncomputable def qsiHankelOrder (mu : ℝ) : ℝ := Real.sqrt (9/4-mu^2)

lemma qsiHankelOrder_benchmark : qsiHankelOrder (1/5)=Real.sqrt 221/10 := by
  have hp := Real.sqrt_nonneg (221 : ℝ)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 221)
  unfold qsiHankelOrder
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr
  nlinarith only [hs]

end Mukanov

import Mukanov.FiniteTurn.InitialData

/-! Stable finite-turn profile formulas. All finite e-folds and the original
benchmark parameters are retained. -/
noncomputable section
set_option autoImplicit false
namespace Mukanov

theorem tanh_sub_stable (a b : ℝ) :
    Real.tanh a-Real.tanh b=Real.sinh (a-b)/(Real.cosh a*Real.cosh b) := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.tanh_eq_sinh_div_cosh,Real.sinh_sub]
  field_simp [(Real.cosh_pos a).ne',(Real.cosh_pos b).ne']

theorem finite_turn_profile_stable (r0 Non Noff w N : ℝ) :
    finiteTurnProfile r0 Non Noff w N=
      (r0/2)*Real.sinh ((Noff-Non)/w)/
        (Real.cosh ((N-Non)/w)*Real.cosh ((N-Noff)/w)) := by
  unfold finiteTurnProfile
  rw [tanh_sub_stable]
  have h : (N-Non)/w-(N-Noff)/w=(Noff-Non)/w := by ring
  rw [h]
  ring

theorem finite_turn_profile_pos {r0 Non Noff w : ℝ}
    (hr : 0<r0) (horder : Non<Noff) (hw : 0<w) (N : ℝ) :
    0<finiteTurnProfile r0 Non Noff w N := by
  rw [finite_turn_profile_stable]
  exact div_pos (mul_pos (div_pos hr (by norm_num))
    (Real.sinh_pos_iff.mpr (div_pos (sub_pos.mpr horder) hw)))
    (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))

theorem original_finite_turn_profile_pos (N : ℝ) :
    0<finiteTurnProfile originalFiniteTurn.r0 originalFiniteTurn.Non
      originalFiniteTurn.Noff originalFiniteTurn.width N := by
  apply finite_turn_profile_pos <;> norm_num [originalFiniteTurn]

theorem tanh_abs_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (Real.cosh_pos x)]
  apply (div_le_one (Real.cosh_pos x)).mpr
  have h := Real.cosh_sq_sub_sinh_sq x
  have hc := Real.cosh_pos x
  nlinarith [sq_abs (Real.sinh x),abs_nonneg (Real.sinh x)]

theorem finite_turn_profile_abs_le {r0 : ℝ} (hr : 0 ≤ r0) (Non Noff w N : ℝ) :
    |finiteTurnProfile r0 Non Noff w N| ≤ r0 := by
  unfold finiteTurnProfile
  rw [abs_mul,abs_of_nonneg (div_nonneg hr (by norm_num))]
  have h : |Real.tanh ((N-Non)/w)-Real.tanh ((N-Noff)/w)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [tanh_abs_le_one ((N-Non)/w),tanh_abs_le_one ((N-Noff)/w)])
  calc
    _ ≤ (r0/2)*2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = r0 := by ring

theorem original_finite_turn_profile_bounds (N : ℝ) :
    0<finiteTurnProfile originalFiniteTurn.r0 originalFiniteTurn.Non
      originalFiniteTurn.Noff originalFiniteTurn.width N ∧
    finiteTurnProfile originalFiniteTurn.r0 originalFiniteTurn.Non
      originalFiniteTurn.Noff originalFiniteTurn.width N ≤ 6/5 := by
  refine ⟨original_finite_turn_profile_pos N,?_⟩
  have h := finite_turn_profile_abs_le (r0 := originalFiniteTurn.r0)
    (by norm_num [originalFiniteTurn]) originalFiniteTurn.Non originalFiniteTurn.Noff originalFiniteTurn.width N
  exact (le_abs_self _).trans h

end Mukanov

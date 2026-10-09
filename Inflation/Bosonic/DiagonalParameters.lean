import Inflation.Bosonic.SqueezingUnitary

/-! Exact parameter conversion for the local squeezing word. The endpoint
 d=1 gives the original lambda=0 implementation. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Bosonic

def diagonalSqueezingParameter (d : ℝ) : ℝ := (d-1)/(d+1)

lemma diagonal_parameter_range (d : ℝ) (hd : 1 ≤ d) :
    0 ≤ diagonalSqueezingParameter d ∧ diagonalSqueezingParameter d < 1 := by
  have hp : 0 < d+1 := by linarith
  exact ⟨div_nonneg (sub_nonneg.mpr hd) hp.le, (div_lt_one hp).mpr (by linarith)⟩

lemma diagonal_parameter_width (d : ℝ) (hd : 1 ≤ d) :
    1-(diagonalSqueezingParameter d)^2 = 4*d/(d+1)^2 := by
  have hn : d+1 ≠ 0 := by linarith
  unfold diagonalSqueezingParameter
  field_simp
  <;> ring

lemma diagonal_parameter_scale_square (d : ℝ) (hd : 1 ≤ d) :
    (squeezingScale (diagonalSqueezingParameter d))^2 = (d+1)^2/(4*d) := by
  have hr := diagonal_parameter_range d hd
  have hc : (squeezingScale (diagonalSqueezingParameter d))^2 *
      (1-(diagonalSqueezingParameter d)^2) = 1 := by
    exact_mod_cast squeezing_scale_identity _ hr.1 hr.2
  have hn : d+1 ≠ 0 := by linarith
  have hd0 : d ≠ 0 := by linarith
  rw [diagonal_parameter_width d hd] at hc
  field_simp at hc
  apply (eq_div_iff (mul_ne_zero (by norm_num) hd0)).mpr
  nlinarith only [hc]

lemma diagonal_parameter_echo_entries (d : ℝ) (hd : 1 ≤ d) :
    let l := diagonalSqueezingParameter d
    (squeezingScale l+squeezingScale l*l)^2 = d ∧
      (squeezingScale l-squeezingScale l*l)^2 = d⁻¹ := by
  dsimp only
  have hn : d+1 ≠ 0 := by linarith
  have hd0 : d ≠ 0 := by linarith
  constructor
  · rw [show (squeezingScale (diagonalSqueezingParameter d)+
        squeezingScale (diagonalSqueezingParameter d)*diagonalSqueezingParameter d)^2 =
      (squeezingScale (diagonalSqueezingParameter d))^2*(1+diagonalSqueezingParameter d)^2 by ring,
      diagonal_parameter_scale_square d hd]
    unfold diagonalSqueezingParameter
    field_simp
    <;> ring
  · rw [show (squeezingScale (diagonalSqueezingParameter d)-
        squeezingScale (diagonalSqueezingParameter d)*diagonalSqueezingParameter d)^2 =
      (squeezingScale (diagonalSqueezingParameter d))^2*(1-diagonalSqueezingParameter d)^2 by ring,
      diagonal_parameter_scale_square d hd]
    unfold diagonalSqueezingParameter
    field_simp
    <;> ring

@[simp] lemma diagonal_squeezing_parameter_one : diagonalSqueezingParameter 1 = 0 := by
  norm_num [diagonalSqueezingParameter]

end Inflation.Bosonic

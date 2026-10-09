import Inflation.Bosonic.BalancedSqueezing
import Inflation.Bosonic.DiagonalParameters
import Inflation.Bosonic.OneModePhase

/-! Actual positive one-mode squeezers from a two-mode unitary word and its
proved reducing vacuum subspace, including d=1 and 0<d<1. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass

def diagonalOneMatrix (d : ℝ) : OnePhaseMatrix := Matrix.diagonal (fun i : Fin 2 => if i=0 then d else d⁻¹)

lemma first_diagonal_one_matrix (d : ℝ) :
    firstDiagonalMatrix d d⁻¹ = firstModeMatrix (diagonalOneMatrix d) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [firstDiagonalMatrix, firstModeMatrix, diagonalOneMatrix]

lemma diagonal_one_matrix_inverse (d : ℝ) (hd : d ≠ 0) :
    diagonalOneMatrix d * diagonalOneMatrix d⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalOneMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd]

lemma large_diagonal_joint_implements (d : ℝ) (hd : 1 ≤ d) :
    ImplementsJoint
      (squeezingEchoUnitary (diagonalSqueezingParameter d)
        (diagonal_parameter_range d hd).1 (diagonal_parameter_range d hd).2)
      (firstModeMatrix (diagonalOneMatrix d)) := by
  have h := implements_joint_squeezing_echo (diagonalSqueezingParameter d)
    (diagonal_parameter_range d hd).1 (diagonal_parameter_range d hd).2
  obtain ⟨hq,hp⟩ := diagonal_parameter_echo_entries d hd
  rw [hq,hp,first_diagonal_one_matrix] at h
  exact h

/-- Restriction after actual ancillary invariance has been proved. -/
def largeDiagonalUnitary (d : ℝ) (hd : 1 ≤ d) : OneFockUnitary :=
  restrictedOneUnitary
    (squeezingEchoUnitary (diagonalSqueezingParameter d)
      (diagonal_parameter_range d hd).1 (diagonal_parameter_range d hd).2)
    (diagonalOneMatrix d) (large_diagonal_joint_implements d hd)

lemma large_diagonal_implements (d : ℝ) (hd : 1 ≤ d) :
    ImplementsOne (largeDiagonalUnitary d hd) (diagonalOneMatrix d) :=
  restricted_one_implements _ _ (large_diagonal_joint_implements d hd)

lemma inverse_diagonal_range (d : ℝ) (hd : 0 < d) (hl : ¬ 1 ≤ d) : 1 ≤ d⁻¹ := by
  have h : 1 ≤ 1/d := (le_div_iff₀ hd).mpr (by simpa using (le_of_not_ge hl : d ≤ 1))
  simpa only [one_div] using h

def positiveDiagonalUnitary (d : ℝ) (hd : 0 < d) : OneFockUnitary :=
  if hl : 1 ≤ d then largeDiagonalUnitary d hl
  else (largeDiagonalUnitary d⁻¹ (inverse_diagonal_range d hd hl)).symm

theorem positive_diagonal_implements (d : ℝ) (hd : 0 < d) :
    ImplementsOne (positiveDiagonalUnitary d hd) (diagonalOneMatrix d) := by
  unfold positiveDiagonalUnitary
  split_ifs with hl
  · exact large_diagonal_implements d hl
  · exact implements_one_inverse _ _ _ (large_diagonal_implements d⁻¹ (inverse_diagonal_range d hd hl))
      (diagonal_one_matrix_inverse d hd.ne')

lemma diagonal_one_amplitude (d : ℝ) (xi : WeylSpace) :
    weylAmplitude (oneWeylPullback (diagonalOneMatrix d) xi) =
      (((d+d⁻¹)/2 : ℝ):ℂ)*weylAmplitude xi +
        (((d⁻¹-d)/2 : ℝ):ℂ)*star (weylAmplitude xi) := by
  apply Complex.ext <;> simp [weylAmplitude, oneWeylPullback, diagonalOneMatrix,
    Fin.sum_univ_two, Complex.star_def] <;> ring

theorem positive_diagonal_amplitude (d : ℝ) (hd : 0 < d) :
    OneAmplitudeLaw (positiveDiagonalUnitary d hd)
      (fun a => (((d+d⁻¹)/2 : ℝ):ℂ)*a + (((d⁻¹-d)/2 : ℝ):ℂ)*star a) := by
  intro a x
  obtain ⟨xi,rfl⟩ := weyl_amplitude_surjective a
  simpa only [weyl, diagonal_one_amplitude] using positive_diagonal_implements d hd xi x

lemma hyperbolic_positive_diagonal (c s : ℝ) (hc : 1 ≤ c) (hs : 0 ≤ s) : 0 < c+s := by linarith

lemma hyperbolic_diagonal_inverse (c s : ℝ) (hc : 1 ≤ c) (hs : 0 ≤ s)
    (h : c^2-s^2=1) : (c+s)⁻¹ = c-s := by
  have hp := hyperbolic_positive_diagonal c s hc hs
  have hm : (c+s)*(c-s)=1 := by nlinarith only [h]
  calc
    _ = (c+s)⁻¹*1 := by ring
    _ = (c+s)⁻¹*((c+s)*(c-s)) := by rw [hm]
    _ = c-s := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

def hyperbolicOneUnitary (c s : ℝ) (hc : 1 ≤ c) (hs : 0 ≤ s) : OneFockUnitary :=
  positiveDiagonalUnitary (c+s) (hyperbolic_positive_diagonal c s hc hs)

theorem hyperbolic_one_amplitude (c s : ℝ) (hc : 1 ≤ c) (hs : 0 ≤ s)
    (h : c^2-s^2=1) : OneAmplitudeLaw (hyperbolicOneUnitary c s hc hs)
      (fun a => (c:ℂ)*a-(s:ℂ)*star a) := by
  intro a x
  have hu := positive_diagonal_amplitude (c+s) (hyperbolic_positive_diagonal c s hc hs) a x
  rw [hyperbolic_diagonal_inverse c s hc hs h] at hu
  have he : (((c+s+(c-s))/2 : ℝ):ℂ)*a + (((c-s-(c+s))/2 : ℝ):ℂ)*star a =
      (c:ℂ)*a-(s:ℂ)*star a := by push_cast; ring
  dsimp only at hu
  rw [he] at hu
  exact hu

end Inflation.Bosonic

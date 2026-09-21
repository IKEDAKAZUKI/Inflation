import Mukanov.QSI.RationalBounds
import Mukanov.QSI.BoundaryDiffusion
import Mukanov.QSI.SlowNoise
import Mukanov.QSI.Threshold

namespace Mukanov
open scoped Matrix.Norms.L2Operator

lemma qsiFastVector_norm_sq_rational (mu : ℝ) :
    ‖qsiFastVector mu‖^2 = (qsiLambdaSlow mu^2+mu^2)/qsiGap mu^2 := by
  simp [qsiFastVector,qsiFastRow,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,
    Fin.sum_univ_two,div_pow]
  ring

lemma qsiEigenDiffusion_fast_entry (mu a b c : ℝ) :
    qsiEigenDiffusion mu a b c 1 1 =
      (qsiLambdaSlow mu^2*a-2*qsiLambdaSlow mu*b+c)/qsiGap mu^2 := by
  simp [qsiEigenDiffusion,qsiEigenPInv,qsiDiffusionMatrix,Mat2.ofEntries,
    Matrix.mul_apply,Matrix.transpose_apply,Mat2.transpose,Fin.sum_univ_two,div_pow]
  ring

lemma qsiH_neg_form (alpha t : ℝ) :
    qsiH alpha t = (1-Real.exp (alpha*t))/(-alpha) := by
  unfold qsiH
  ring

end Mukanov

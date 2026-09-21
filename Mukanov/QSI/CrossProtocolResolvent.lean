import Mukanov.QSI.CrossResolvent
import Mukanov.QSI.FiniteProtocols

namespace Mukanov
open MeasureTheory
open scoped Matrix.Norms.L2Operator

lemma qsiProtocolRate_neg {mu : ℝ} (hm : 0 < mu) (hl : mu < 3/2) (p : QSIProtocol3) :
    qsiProtocolRate mu p < 0 := by
  have hs : qsiLambdaSlow mu < 0 := by simpa using qsiEigenvalue_neg hm hl 0
  cases p
  · change -mu^2/3 < 0
    have h := sq_pos_of_pos hm
    nlinarith
  · exact hs
  · exact hs

/-- The original source resolvent is invertible for every physical protocol. -/
theorem qsiProtocolShiftedDrift_invertible {mu : ℝ} (hm : 0 < mu) (hl : mu < 3/2)
    (p : QSIProtocol3) : IsUnit (qsiShiftedDrift mu (qsiProtocolRate mu p)) :=
  qsiShiftedDrift_isUnit hm (qsiProtocolRate_neg hm hl p).le

theorem qsiShiftedDrift_slow_det {mu : ℝ} (hm : 0 < mu) (hl : mu < 3/2) :
    Matrix.det (qsiShiftedDrift mu (qsiLambdaSlow mu)) = -6*qsiLambdaSlow mu := by
  have hs := qsi_lambda_sum mu
  have hp := qsi_lambda_product hm hl
  rw [qsiShiftedDrift_det]
  nlinarith

/-- The variance of exactly the same reduced scalar noise in the source law. -/
noncomputable def qsiProtocolScalarVariance (mu : ℝ) (p : QSIProtocol3) (D : Mat2) (N : ℝ) : ℝ :=
  (∑ a, ∑ b, qsiProtocolNoiseRow mu p a*D a b*qsiProtocolNoiseRow mu p b)*
    qsiH (2*qsiProtocolRate mu p) N

noncomputable def qsiProtocolCrossIntegral (mu : ℝ) (p : QSIProtocol3) (D : Mat2) (N : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..N, ∑ a, ∑ b, qsiExactLagKernel mu s a*D a b*qsiReducedLagKernel mu p s b

noncomputable def qsiProtocolCrossResolvent (mu : ℝ) (p : QSIProtocol3) (D : Mat2) (N : ℝ) : ℝ :=
  Real.sqrt mu * (((qsiShiftedDrift mu (qsiProtocolRate mu p))⁻¹ *
    (NormedSpace.exp (N • qsiShiftedDrift mu (qsiProtocolRate mu p))-1)*D).mulVec
      (qsiProtocolNoiseRow mu p)) 0

/-- Matrix order is B^-1*(exp(N B)-I)*D*c. D need not commute with B. -/
theorem qsiProtocolCrossIntegral_resolvent {mu : ℝ} (hm : 0 < mu) (hl : mu < 3/2)
    (p : QSIProtocol3) (D : Mat2) (N : ℝ) :
    qsiProtocolCrossIntegral mu p D N = qsiProtocolCrossResolvent mu p D N := by
  have he : qsiProtocolCrossIntegral mu p D N =
      qsiCrossNoiseIntegral mu (qsiProtocolRate mu p) D (qsiProtocolNoiseRow mu p) N := by
    apply intervalIntegral.integral_congr
    intro s _
    simp [qsiExactLagKernel,qsiReducedLagKernel,mul_comm]
  rw [he,qsiCrossNoiseIntegral_resolvent hm (qsiProtocolRate_neg hm hl p).le]
  unfold qsiProtocolCrossResolvent
  simp only [Matrix.mulVec,Matrix.mul_apply,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem qsiProtocolScalarVariance_integral {mu : ℝ} (hm : 0 < mu) (hl : mu < 3/2)
    (p : QSIProtocol3) (D : Mat2) (N : ℝ) :
    qsiProtocolScalarVariance mu p D N =
      ∫ s in (0:ℝ)..N, ∑ a, ∑ b, qsiReducedLagKernel mu p s a*D a b*qsiReducedLagKernel mu p s b := by
  unfold qsiProtocolScalarVariance
  rw [qsiH_eq_integral (by have h := qsiProtocolRate_neg hm hl p; linarith : 2*qsiProtocolRate mu p ≠ 0),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  have he : Real.exp (2*qsiProtocolRate mu p*s) =
      Real.exp (s*qsiProtocolRate mu p)*Real.exp (s*qsiProtocolRate mu p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  simp [qsiReducedLagKernel,Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
  ring

lemma qsiExactNoiseIntegral (mu N : ℝ) (hm : 0 ≤ mu) (D : Mat2) :
    (∫ s in (0:ℝ)..N, ∑ a, ∑ b, qsiExactLagKernel mu s a*D a b*qsiExactLagKernel mu s b) =
      mu*qsiNoise mu N D 0 0 := by
  unfold qsiNoise
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  have hs := Real.sq_sqrt hm
  simp [qsiExactLagKernel,Matrix.mul_apply,Mat2.transpose,Matrix.transpose_apply,
    Fin.sum_univ_two]
  ring_nf
  simp only [hs] <;> ring

/-- The original three-protocol actual noise-error integral equals the source
variance/cross-resolvent formula. Neither the probability law nor its noise
kernel is redefined. Oriented integral equality holds for every real N;
physical covariance applications retain N>=0 as in the existing theory. -/
theorem qsiProtocolNoiseError_resolvent {mu : ℝ} (hm : 0 < mu) (hl : mu < 3/2)
    (p : QSIProtocol3) (D : Mat2) (hD : D.IsSymm) (N : ℝ) :
    qsiProtocolNoiseError mu p D N = mu*qsiNoise mu N D 0 0+
      qsiProtocolScalarVariance mu p D N-2*qsiProtocolCrossResolvent mu p D N := by
  let E := fun s => ∑ a, ∑ b, qsiExactLagKernel mu s a*D a b*qsiExactLagKernel mu s b
  let R := fun s => ∑ a, ∑ b, qsiReducedLagKernel mu p s a*D a b*qsiReducedLagKernel mu p s b
  let J := fun s => ∑ a, ∑ b, qsiExactLagKernel mu s a*D a b*qsiReducedLagKernel mu p s b
  have he := qsiExactLagKernel_continuous mu
  have hr := qsiReducedLagKernel_continuous mu p
  have hE : Continuous E := by dsimp [E]; fun_prop
  have hR : Continuous R := by dsimp [R]; fun_prop
  have hJ : Continuous J := by dsimp [J]; fun_prop
  have hc : qsiProtocolNoiseError mu p D N = ∫ s in (0:ℝ)..N, (E s+R s)-2*J s := by
    apply intervalIntegral.integral_congr
    intro s _
    have hs := hD.apply 0 1
    dsimp [E,R,J]
    simp only [Fin.sum_univ_two,hs]
    ring
  rw [hc]
  have hI : IntervalIntegrable (fun s : ℝ => 2*J s) volume 0 N := (hJ.intervalIntegrable 0 N).const_mul 2
  rw [intervalIntegral.integral_sub (f := fun s => E s+R s) (g := fun s => 2*J s)
    ((hE.add hR).intervalIntegrable 0 N) hI,
    intervalIntegral.integral_add (hE.intervalIntegrable 0 N) (hR.intervalIntegrable 0 N),
    intervalIntegral.integral_const_mul]
  change (∫ s in (0:ℝ)..N,E s)+(∫ s in (0:ℝ)..N,R s)-2*qsiProtocolCrossIntegral mu p D N=_
  rw [qsiProtocolCrossIntegral_resolvent hm hl p D N]
  rw [show (∫ s in (0:ℝ)..N,E s)=mu*qsiNoise mu N D 0 0 from qsiExactNoiseIntegral mu N hm.le D,
    show (∫ s in (0:ℝ)..N,R s)=qsiProtocolScalarVariance mu p D N from (qsiProtocolScalarVariance_integral hm hl p D N).symm]

end Mukanov

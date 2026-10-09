import Mukanov.QSI.HankelCertificateArithmetic
import Mukanov.QSI.HankelInput

namespace Mukanov

set_option maxHeartbeats 1200000 in
theorem qsiHankelBenchmark_constants :
    RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) (qsiHankelOrder (1/5)) ∧
    RationalBound (157079632679489661923/50000000000000000000) (314159265358979323847/100000000000000000000) Real.pi ∧
    RationalBound (34657359027997265470861605053464723/10000000000000000000000000000000000) (69314718055994530941723314578597129/20000000000000000000000000000000000) (Real.log 32) ∧
    RationalBound (299573227355399099343522349457219929/100000000000000000000000000000000000) (149786613677699549671761383693441559/50000000000000000000000000000000000) (Real.log 20) := by
  let z0 : ℝ := qsiHankelOrder (1/5)
  have hz0 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z0 := by
    dsimp only [z0]
    rw [qsiHankelOrder_benchmark]
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 221 by norm_num)
    have hp := Real.sqrt_nonneg (221:ℝ)
    constructor <;> nlinarith only [h,hp]
  let z1 : ℝ := Real.pi
  have hz1 : RationalBound (157079632679489661923/50000000000000000000) (314159265358979323847/100000000000000000000) z1 := by
    dsimp only [z1]
    constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]
  let z2 : ℝ := Real.log ((1+(1/3))/(1-(1/3)))
  have hz2 : RationalBound (34657359027997265470861605053464723/50000000000000000000000000000000000) (69314718055994530941723314578597129/100000000000000000000000000000000000) z2 := by
    dsimp only [z2]
    exact rationalBound_log_ratio (by norm_num) (by norm_num) 25
      (by norm_num [logRatioPolynomial,Finset.sum_range_succ])
      (by norm_num [logRatioPolynomial,Finset.sum_range_succ])
  let z3 : ℝ := Real.log 2
  have hz3 : RationalBound (34657359027997265470861605053464723/50000000000000000000000000000000000) (69314718055994530941723314578597129/100000000000000000000000000000000000) z3 := by
    dsimp only [z3]
    convert hz2 using 1 <;> norm_num [z2]
  let z4 : ℝ := Real.log ((1+(1/9))/(1-(1/9)))
  have hz4 : RationalBound (4462871026284195115325901805900429/20000000000000000000000000000000000) (11157177565710487788314754536247301/50000000000000000000000000000000000) z4 := by
    dsimp only [z4]
    exact rationalBound_log_ratio (by norm_num) (by norm_num) 14
      (by norm_num [logRatioPolynomial,Finset.sum_range_succ])
      (by norm_num [logRatioPolynomial,Finset.sum_range_succ])
  let z5 : ℝ := Real.log (5/4)
  have hz5 : RationalBound (4462871026284195115325901805900429/20000000000000000000000000000000000) (11157177565710487788314754536247301/50000000000000000000000000000000000) z5 := by
    dsimp only [z5]
    convert hz4 using 1 <;> norm_num [z4]
  let z6 : ℝ := 5
  have hz6 : RationalBound 5 5 z6 := by
    dsimp only [z6]
    constructor <;> norm_num
  let z7 : ℝ := z6*z3
  have hz7 : RationalBound (34657359027997265470861605053464723/10000000000000000000000000000000000) (69314718055994530941723314578597129/20000000000000000000000000000000000) z7 := by
    dsimp only [z7]
    exact rationalBound_mul hz6 hz3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z8 : ℝ := 4
  have hz8 : RationalBound 4 4 z8 := by
    dsimp only [z8]
    constructor <;> norm_num
  let z9 : ℝ := z8*z3
  have hz9 : RationalBound (34657359027997265470861605053464723/12500000000000000000000000000000000) (69314718055994530941723314578597129/25000000000000000000000000000000000) z9 := by
    dsimp only [z9]
    exact rationalBound_mul hz8 hz3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z10 : ℝ := z9+z5
  have hz10 : RationalBound (299573227355399099343522349457219929/100000000000000000000000000000000000) (149786613677699549671761383693441559/50000000000000000000000000000000000) z10 := by
    dsimp only [z10]
    exact rationalBound_add hz9 hz5 (by norm_num) (by norm_num)
  let z11 : ℝ := Real.log 32
  have hz11 : RationalBound (34657359027997265470861605053464723/10000000000000000000000000000000000) (69314718055994530941723314578597129/20000000000000000000000000000000000) z11 := by
    dsimp only [z11]
    rw [log_thirtytwo]
    exact hz7
  let z12 : ℝ := Real.log 20
  have hz12 : RationalBound (299573227355399099343522349457219929/100000000000000000000000000000000000) (149786613677699549671761383693441559/50000000000000000000000000000000000) z12 := by
    dsimp only [z12]
    rw [log_twenty]
    exact hz10
  exact ⟨hz0,hz1,hz11,hz12⟩

end Mukanov

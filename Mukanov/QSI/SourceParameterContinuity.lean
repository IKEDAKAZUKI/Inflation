import Mukanov.QSI.StochasticAccuracy

namespace Mukanov
open Filter Topology Set
open scoped Matrix.Norms.L2Operator

variable {X : Type*} [TopologicalSpace X] {x : X} {m a b c : X → ℝ}

lemma qsiStationaryCovariance_continuousAt_parameters
    (hm : ContinuousAt m x) (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hm0 : m x ≠ 0) :
    ContinuousAt (fun y => qsiStationaryCovariance (m y) (a y) (b y) (c y)) x := by
  unfold qsiStationaryCovariance Mat2.ofEntries
  fun_prop (disch := positivity)

lemma qsiStationaryFieldVariance_continuousAt_parameters
    (hm : ContinuousAt m x) (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hm0 : m x ≠ 0) :
    ContinuousAt (fun y => qsiStationaryFieldVariance (m y) (a y) (b y) (c y)) x := by
  have h := qsiStationaryCovariance_continuousAt_parameters hm ha hb hc hm0
  exact hm.mul ((matrix2EntryCLM 0 0).continuous.continuousAt.comp h)

lemma qsiXMatrix_continuousAt_parameter (hm : ContinuousAt m x) (N : ℝ) :
    ContinuousAt (fun y => qsiXMatrix (m y) N) x := by
  letI : NormedAlgebra ℚ Mat2 := NormedAlgebra.restrictScalars ℚ ℝ Mat2
  apply NormedSpace.exp_continuous.continuousAt.comp
  unfold qsiDriftMatrix qsiDrift Mat2.ofEntries
  fun_prop

/-- Actual noise continuity is derived from the proved Lyapunov identity,
not assumed from pointwise convergence of infinite-time noise. -/
lemma qsiNoise_continuousAt_parameters
    (hm : ContinuousAt m x) (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hm0 : m x ≠ 0) (N : ℝ) :
    ContinuousAt (fun y => qsiNoise (m y) N (qsiDiffusionMatrix (a y) (b y) (c y))) x := by
  have he : (fun y => qsiNoise (m y) N (qsiDiffusionMatrix (a y) (b y) (c y))) =ᶠ[𝓝 x]
      (fun y => qsiStationaryCovariance (m y) (a y) (b y) (c y)-
        qsiXMatrix (m y) N*qsiStationaryCovariance (m y) (a y) (b y) (c y)*
          (qsiXMatrix (m y) N).transpose) := by
    filter_upwards [hm.eventually_ne hm0] with y hy
    exact qsiNoise_stationary_formula hy _ _ _ N
  have hS := qsiStationaryCovariance_continuousAt_parameters hm ha hb hc hm0
  have hX := qsiXMatrix_continuousAt_parameter hm N
  apply (continuousAt_congr he).mpr
  unfold Mat2.transpose
  fun_prop

lemma qsiEBWitness_continuousAt_parameters
    (hm : ContinuousAt m x) (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hm0 : m x ≠ 0) (N : ℝ) :
    ContinuousAt (fun y => qsiEBWitness (m y) (a y) (b y) (c y) N) x := by
  have hN := qsiNoise_continuousAt_parameters hm ha hb hc hm0 N
  unfold qsiEBWitness
  fun_prop

lemma qsiSlowCoefficients_continuousAt_parameters
    (hm : ContinuousAt m x) (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hm0 : 0 < m x) (hml : m x < 3/2)
    (hV : 0 < qsiStationaryFieldVariance (m x) (a x) (b x) (c x)) (n : ℝ) :
    ContinuousAt (fun y => qsiSlowA (m y) n (qsiStationaryFieldVariance (m y) (a y) (b y) (c y))) x ∧
    ContinuousAt (fun y => qsiSlowB (m y) (a y) (b y) (c y)
      (qsiStationaryFieldVariance (m y) (a y) (b y) (c y))) x := by
  have hv := qsiStationaryFieldVariance_continuousAt_parameters hm ha hb hc hm0.ne'
  have hg : qsiGap (m x) ≠ 0 := (qsiGap_properties hm0 hml).1.ne'
  have hf : qsiLambdaFast (m x) ≠ 0 := (qsi_lambdaFast_neg hm0 hml).ne
  have hgap : ContinuousAt (fun y => qsiGap (m y)) x := by unfold qsiGap; fun_prop
  have hls : ContinuousAt (fun y => qsiLambdaSlow (m y)) x := by unfold qsiLambdaSlow; fun_prop
  have hlf : ContinuousAt (fun y => qsiLambdaFast (m y)) x := by unfold qsiLambdaFast; fun_prop
  have hrow : ContinuousAt (fun y => qsiFastVector (m y)) x := by
    unfold qsiFastVector qsiFastRow
    fun_prop (disch := assumption)
  have hep : ContinuousAt (fun y => qsiEigenPInv (m y)) x := by
    unfold qsiEigenPInv Mat2.ofEntries
    fun_prop (disch := assumption)
  have hed : ContinuousAt (fun y => qsiEigenDiffusion (m y) (a y) (b y) (c y)) x := by
    unfold qsiEigenDiffusion qsiDiffusionMatrix Mat2.ofEntries Mat2.transpose
    fun_prop
  constructor
  · unfold qsiSlowA
    fun_prop (disch := positivity)
  · have he := (matrix2EntryCLM 1 1).continuous.continuousAt.comp hed
    exact (hm.mul he).div ((continuousAt_const.mul hlf).mul hv)
      (mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℝ) ≠ 0) hf) hV.ne')

lemma qsiActualSlowUpperSq_continuousAt_parameters
    (hm : ContinuousAt m x) (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hm0 : 0 < m x) (hml : m x < 3/2)
    (hV : 0 < qsiStationaryFieldVariance (m x) (a x) (b x) (c x)) (n N : ℝ) :
    ContinuousAt (fun y => qsiActualSlowUpperSq (m y) n (a y) (b y) (c y)
      (qsiStationaryFieldVariance (m y) (a y) (b y) (c y)) N) x := by
  have hv := qsiStationaryFieldVariance_continuousAt_parameters hm ha hb hc hm0.ne'
  have he : (fun y => qsiActualSlowUpperSq (m y) n (a y) (b y) (c y)
      (qsiStationaryFieldVariance (m y) (a y) (b y) (c y)) N) =ᶠ[𝓝 x]
      (fun y => slowUpperSq (qsiLambdaFast (m y))
        (qsiSlowA (m y) n (qsiStationaryFieldVariance (m y) (a y) (b y) (c y)))
        (qsiSlowB (m y) (a y) (b y) (c y) (qsiStationaryFieldVariance (m y) (a y) (b y) (c y))) N) := by
    filter_upwards [hm.eventually (lt_mem_nhds hm0),hm.eventually (gt_mem_nhds hml),
      hv.eventually_ne hV.ne'] with y hy0 hyl hyV
    exact qsiActualSlowUpperSq_eq hy0 hyl hyV n (a y) (b y) (c y) N
  have hcoef := qsiSlowCoefficients_continuousAt_parameters hm ha hb hc hm0 hml hV n
  have hA := hcoef.1
  have hB := hcoef.2
  apply (continuousAt_congr he).mpr
  unfold slowUpperSq qsiLambdaFast
  fun_prop

lemma qsiCoherentLowerSq_continuousAt_parameters
    (hm : ContinuousAt m x) (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hm0 : 0 < m x) (hml : m x < 3/2)
    (hV : 0 < qsiStationaryFieldVariance (m x) (a x) (b x) (c x)) (n N : ℝ) :
    ContinuousAt (fun y => qsiCoherentLowerSq (m y) n
      (qsiStationaryFieldVariance (m y) (a y) (b y) (c y)) N) x := by
  have hv := qsiStationaryFieldVariance_continuousAt_parameters hm ha hb hc hm0.ne'
  have hg : qsiGap (m x) ≠ 0 := (qsiGap_properties hm0 hml).1.ne'
  have hgap : ContinuousAt (fun y => qsiGap (m y)) x := by unfold qsiGap; fun_prop
  have hls : ContinuousAt (fun y => qsiLambdaSlow (m y)) x := by unfold qsiLambdaSlow; fun_prop
  have hrow : ContinuousAt (fun y => qsiFastVector (m y)) x := by
    unfold qsiFastVector qsiFastRow
    fun_prop (disch := assumption)
  unfold qsiCoherentLowerSq qsiLambdaFast
  fun_prop (disch := positivity)

end Mukanov

import Mukanov.QSI.FiniteProtocols
import Mukanov.QSI.StochasticAccuracy


namespace Mukanov
open MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- The source cross-noise resolvent uses A + lambda I, not A - lambda I. -/
def qsiShiftedDrift (mu lam : ℝ) : Mat2 := qsiDrift mu + lam • (1 : Mat2)

theorem qsiShiftedDrift_det (mu lam : ℝ) :
    Matrix.det (qsiShiftedDrift mu lam) = lam^2-3*lam+mu^2 := by
  simp [qsiShiftedDrift,qsiDrift,Mat2.ofEntries,Matrix.det_fin_two]
  ring

theorem qsiShiftedDrift_det_pos {mu lam : ℝ} (hm : 0 < mu) (hl : lam ≤ 0) :
    0 < Matrix.det (qsiShiftedDrift mu lam) := by
  rw [qsiShiftedDrift_det]
  nlinarith [sq_nonneg lam,sq_pos_of_pos hm]

theorem qsiShiftedDrift_isUnit {mu lam : ℝ} (hm : 0 < mu) (hl : lam ≤ 0) :
    IsUnit (qsiShiftedDrift mu lam) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (qsiShiftedDrift_det_pos hm hl).ne')

/-- Explicit inverse with the original ordering and signs. -/
theorem qsiShiftedDrift_inv {mu lam : ℝ} (hm : 0 < mu) (hl : lam ≤ 0) :
    (qsiShiftedDrift mu lam)⁻¹ = (lam^2-3*lam+mu^2)⁻¹ •
      Mat2.ofEntries (lam-3) (-1) (mu^2) lam := by
  rw [Matrix.inv_def,qsiShiftedDrift_det]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qsiShiftedDrift,qsiDrift,Mat2.ofEntries,Matrix.adjugate_fin_two] <;> ring_nf <;> simp

/-- Oriented matrix exponential integral on every real finite interval. -/
theorem matrixExp_integral_resolvent (B : Mat2) (hB : IsUnit B) (N : ℝ) :
    (∫ s in (0:ℝ)..N, NormedSpace.exp (s • B)) =
      B⁻¹ * (NormedSpace.exp (N • B)-1) := by
  have hi : B⁻¹*B=1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  have hd (s : ℝ) : HasDerivAt
      (fun t => B⁻¹*(NormedSpace.exp (t • B)-1)) (NormedSpace.exp (s • B)) s := by
    have h := (hasDerivAt_exp_smul_const B s).sub_const (1 : Mat2)
    have he : NormedSpace.exp (s • B)*B = B*NormedSpace.exp (s • B) := by
      exact ((Commute.refl B).smul_left s).exp_left.eq
    have h' := h.const_mul B⁻¹
    simpa only [he,← mul_assoc,hi,one_mul] using h'
  have hc : Continuous (fun s : ℝ => NormedSpace.exp (s • B)) :=
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_exp_smul_const B s).continuousAt)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 N)
  simpa using h

/-- The scalar drift shift commutes with A; diffusion D need not commute. -/
theorem qsiShiftedDrift_exp (mu lam s : ℝ) :
    NormedSpace.exp (s • qsiShiftedDrift mu lam) = Real.exp (lam*s) • qsiXMatrix mu s := by
  have hc : Commute ((s*lam) • (1 : Mat2)) (s • qsiDrift mu) := by
    exact (Commute.one_left _).smul_left (s*lam)
  unfold qsiShiftedDrift
  rw [smul_add,smul_smul,add_comm,Matrix.exp_add_of_commute _ _ hc]
  rw [matrix2_exp_scalar]
  simp only [qsiXMatrix,qsiDriftMatrix,smul_mul_assoc,one_mul]
  congr 1
  ring

/-- Cross-noise primitive, with the source diffusion and projection order. -/
def matrixCrossEntryCLM (D : Mat2) (c : Quad → ℝ) : Mat2 →L[ℝ] ℝ where
  toFun B := ∑ a, ∑ b, B 0 a*D a b*c b
  map_add' A B := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' r B := by simp [Finset.mul_sum,mul_assoc,mul_add]
  cont := by fun_prop

noncomputable def qsiCrossNoiseIntegral (mu lam : ℝ) (D : Mat2) (c : Quad → ℝ) (N : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..N, ∑ a, ∑ b,
    (Real.sqrt mu*qsiXMatrix mu s 0 a)*D a b*(Real.exp (lam*s)*c b)

/-- Exact identity for the same cross integral. No symmetry or commutation
of D is needed for this identity. -/
theorem qsiCrossNoiseIntegral_resolvent {mu lam : ℝ} (hm : 0 < mu) (hl : lam ≤ 0)
    (D : Mat2) (c : Quad → ℝ) (N : ℝ) :
    qsiCrossNoiseIntegral mu lam D c N = Real.sqrt mu*
      ∑ a, ∑ b, ((qsiShiftedDrift mu lam)⁻¹*
        (NormedSpace.exp (N • qsiShiftedDrift mu lam)-1)) 0 a*D a b*c b := by
  have hc : Continuous (fun s : ℝ => NormedSpace.exp (s • qsiShiftedDrift mu lam)) :=
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_exp_smul_const (qsiShiftedDrift mu lam) s).continuousAt)
  have h := (matrixCrossEntryCLM D c).intervalIntegral_comp_comm (μ := volume)
    (hc.intervalIntegrable 0 N)
  rw [matrixExp_integral_resolvent _ (qsiShiftedDrift_isUnit hm hl)] at h
  unfold qsiCrossNoiseIntegral
  calc
    _ = Real.sqrt mu*(∫ s in (0:ℝ)..N,
        matrixCrossEntryCLM D c (NormedSpace.exp (s • qsiShiftedDrift mu lam))) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [qsiShiftedDrift_exp]
      simp [matrixCrossEntryCLM,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm,mul_add]
      ring
    _ = _ := by rw [h]; rfl

end Mukanov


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


namespace Mukanov

/-- Closed rational enclosures. Every operation below is checked in Lean. -/
def RationalBound (l u x : ℝ) : Prop := l ≤ x ∧ x ≤ u

lemma rationalBound_add {a b c d l u x y : ℝ}
    (hx : RationalBound a b x) (hy : RationalBound c d y)
    (hl : l ≤ a+c) (hu : b+d ≤ u) : RationalBound l u (x+y) := by
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

lemma rationalBound_neg {a b l u x : ℝ} (hx : RationalBound a b x)
    (hl : l ≤ -b) (hu : -a ≤ u) : RationalBound l u (-x) := by
  constructor <;> linarith [hx.1,hx.2]

lemma rationalBound_mul {a b c d l u x y : ℝ}
    (hx : RationalBound a b x) (hy : RationalBound c d y)
    (hlac : l ≤ a*c) (hlad : l ≤ a*d) (hlbc : l ≤ b*c) (hlbd : l ≤ b*d)
    (huac : a*c ≤ u) (huad : a*d ≤ u) (hubc : b*c ≤ u) (hubd : b*d ≤ u) :
    RationalBound l u (x*y) := by
  have ha : RationalBound l u (a*y) := by
    rcases le_total 0 a with h | h
    · exact ⟨hlac.trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans huad⟩
    · exact ⟨hlad.trans (mul_le_mul_of_nonpos_left hy.2 h),
        (mul_le_mul_of_nonpos_left hy.1 h).trans huac⟩
  have hb : RationalBound l u (b*y) := by
    rcases le_total 0 b with h | h
    · exact ⟨hlbc.trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans hubd⟩
    · exact ⟨hlbd.trans (mul_le_mul_of_nonpos_left hy.2 h),
        (mul_le_mul_of_nonpos_left hy.1 h).trans hubc⟩
  rcases le_total 0 y with h | h
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 h),
      (mul_le_mul_of_nonneg_right hx.2 h).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 h),
      (mul_le_mul_of_nonpos_right hx.1 h).trans ha.2⟩

lemma rationalBound_inv_pos {a b l u x : ℝ}
    (hx : RationalBound a b x) (ha : 0 < a)
    (hl : l ≤ 1/b) (hu : 1/a ≤ u) : RationalBound l u (1/x) := by
  exact ⟨hl.trans (one_div_le_one_div_of_le (ha.trans_le hx.1) hx.2),
    (one_div_le_one_div_of_le ha hx.1).trans hu⟩

noncomputable def expTaylor18 (x : ℝ) : ℝ := ∑ k ∈ Finset.range 18, x^k/k.factorial
noncomputable def expRemainder18 (x : ℝ) : ℝ := |x|^18*(19/((Nat.factorial 18 : ℝ)*18))

/-- Finite Taylor certificates retain an analytic remainder, not agreement
between two floating-point computations. -/
lemma rationalBound_exp {a b l u x : ℝ} (hx : RationalBound a b x)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hl : l ≤ expTaylor18 a-expRemainder18 a)
    (hu : expTaylor18 b+expRemainder18 b ≤ u) : RationalBound l u (Real.exp x) := by
  have hea := Real.exp_bound ha (by norm_num : 0 < (18:ℕ))
  have heb := Real.exp_bound hb (by norm_num : 0 < (18:ℕ))
  change |Real.exp a-expTaylor18 a| ≤ expRemainder18 a at hea
  change |Real.exp b-expTaylor18 b| ≤ expRemainder18 b at heb
  constructor
  · apply le_trans _ (Real.exp_le_exp.mpr hx.1)
    linarith [(abs_le.mp hea).1]
  · apply le_trans (Real.exp_le_exp.mpr hx.2)
    linarith [(abs_le.mp heb).2]

lemma exp_eq_half_square (x : ℝ) : Real.exp x = Real.exp (x/2)*Real.exp (x/2) := by
  rw [← Real.exp_add]
  congr 1
  ring


end Mukanov


namespace Mukanov
open Complex FormalMultilinearSeries
open scoped ENNReal

/-- Reciprocal-Gamma coefficients of the canonical regularized 0F1. -/
noncomputable def gamma0F1Coeff (a : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * (Complex.Gamma (a+n))⁻¹

noncomputable def gamma0F1 (a z : ℂ) : ℂ := Complex.regularizedHGFun 0 {a} z

lemma gamma0F1_series_coeff (a : ℂ) (n : ℕ) :
    (Complex.regularizedHGFunSeries 0 {a}).coeff n=gamma0F1Coeff a n := by
  simp [Complex.regularizedHGFunCoeff,gamma0F1Coeff,mul_inv,mul_comm]

lemma gamma0F1_series_apply (a z : ℂ) (n : ℕ) :
    Complex.regularizedHGFunSeries 0 {a} n (fun _ => z)=gamma0F1Coeff a n*z^n := by
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,gamma0F1_series_coeff]
  simp [mul_comm]

lemma gamma0F1_radius (a : ℂ) : (Complex.regularizedHGFunSeries 0 {a}).radius=⊤ :=
  Complex.radius_regularizedHGFunSeries_eq_top (by simp)

lemma gamma0F1_hasSum (a z : ℂ) : HasSum (fun n => gamma0F1Coeff a n*z^n) (gamma0F1 a z) := by
  have h := (Complex.regularizedHGFunSeries 0 {a}).hasSum
    (x := z) (by simp [gamma0F1_radius])
  simpa only [gamma0F1_series_apply,gamma0F1,Complex.regularizedHGFun] using h

lemma gamma0F1_zero (a : ℂ) : gamma0F1 a 0=(Complex.Gamma a)⁻¹ := by
  rw [← (gamma0F1_hasSum a 0).tsum_eq,tsum_eq_single (0:ℕ) (fun n hn => by simp [zero_pow hn])]
  simp [gamma0F1Coeff]

lemma gamma0F1Coeff_deriv (a : ℂ) (n : ℕ) :
    (n+1 : ℂ)*gamma0F1Coeff a (n+1)=gamma0F1Coeff (a+1) n := by
  have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp [gamma0F1Coeff,Nat.factorial_succ,mul_inv,add_assoc,add_comm,add_left_comm,mul_assoc,mul_left_comm,mul_comm,hn]

/-- Derivative of the actual convergent library power series. -/
theorem gamma0F1_hasDerivAt (a z : ℂ) : HasDerivAt (gamma0F1 a) (gamma0F1 (a+1) z) z := by
  let p := Complex.regularizedHGFunSeries 0 {a}
  have hr : ‖z‖ₑ < p.radius := by simp [p,gamma0F1_radius]
  have hd := p.hasFDerivAt_sum hr
  have hs := (ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).hasSum
    (p.derivSeries.hasSum (x := z) (by
      simpa using (show ‖z‖ₑ < p.derivSeries.radius from hr.trans_le p.radius_le_radius_derivSeries)))
  have he (n : ℕ) : (p.derivSeries n (fun _ => z)) 1=gamma0F1Coeff (a+1) n*z^n := by
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp only [ContinuousLinearMap.smul_apply,FormalMultilinearSeries.derivSeries_coeff_one,
      p,gamma0F1_series_coeff,nsmul_eq_mul,smul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [gamma0F1Coeff_deriv]
    ring
  have ht : HasSum (fun n => gamma0F1Coeff (a+1) n*z^n) ((p.derivSeries.sum z) 1) := by
    simpa only [ContinuousLinearMap.apply_apply,he] using hs
  have hv := ht.unique (gamma0F1_hasSum (a+1) z)
  rw [← hv]
  exact hd.hasDerivAt

end Mukanov

namespace Mukanov
open Complex

lemma gamma0F1Coeff_recurrence (a : ℂ) (n : ℕ) :
    gamma0F1Coeff a (n+1)=a*gamma0F1Coeff (a+1) (n+1)+gamma0F1Coeff (a+2) n := by
  have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hg := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a+(n+1))
  simp only [gamma0F1Coeff,Nat.cast_add,Nat.cast_one]
  rw [hg]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_inv]
  have he : a+(n+1)+1 = a+1+(n+1) := by ring
  have he' : a+(n+1)+1 = a+2+n := by ring
  rw [← he,← he']
  field_simp
  <;> ring

/-- Contiguous relation for canonical regularized 0F1, including Gamma poles. -/
theorem gamma0F1_contiguous (a z : ℂ) : gamma0F1 a z=a*gamma0F1 (a+1) z+z*gamma0F1 (a+2) z := by
  have ha := gamma0F1_hasSum a z
  have hb := gamma0F1_hasSum (a+1) z
  have hc := gamma0F1_hasSum (a+2) z
  have he : gamma0F1 a z-a*gamma0F1 (a+1) z = z*gamma0F1 (a+2) z := by
    have h := ha.sub (hb.mul_left a)
    have hzero : gamma0F1Coeff a 0*z^0-a*(gamma0F1Coeff (a+1) 0*z^0)=0 := by
      simp [gamma0F1Coeff,Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a]
    have htail := (hasSum_nat_add_iff' 1).mpr h
    simp only [Finset.sum_range_one,hzero,sub_zero] at htail
    have hc' := hc.mul_left z
    apply htail.unique
    convert! hc' using 1
    funext n
    rw [gamma0F1Coeff_recurrence]
    simp only [pow_succ]
    ring
  linear_combination he

noncomputable def real0F1 (a x : ℝ) : ℝ := (gamma0F1 a x).re

lemma gamma0F1Coeff_ofReal (a : ℝ) (n : ℕ) :
    gamma0F1Coeff a n=((n.factorial : ℝ)⁻¹*(Real.Gamma (a+n))⁻¹ : ℝ) := by
  have he : (a:ℂ)+(n:ℂ)=((a+n:ℝ):ℂ) := by push_cast; rfl
  simp only [gamma0F1Coeff,he,Complex.Gamma_ofReal,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]

lemma real0F1_hasSum (a x : ℝ) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹*(Real.Gamma (a+n))⁻¹*x^n) (real0F1 a x) := by
  have h := Complex.reCLM.hasSum (gamma0F1_hasSum a x)
  simpa [gamma0F1Coeff_ofReal,real0F1,← Complex.ofReal_pow] using h

lemma real0F1_ofReal (a x : ℝ) : (real0F1 a x : ℂ)=gamma0F1 a x := by
  have h := Complex.ofRealCLM.hasSum (real0F1_hasSum a x)
  have he : HasSum (fun n => gamma0F1Coeff a n*(x:ℂ)^n) (real0F1 a x : ℂ) := by
    simpa [gamma0F1Coeff_ofReal] using h
  exact he.unique (gamma0F1_hasSum a x)

@[simp] theorem real0F1_zero (a : ℝ) : real0F1 a 0=(Real.Gamma a)⁻¹ := by
  simp [real0F1,gamma0F1_zero,Complex.Gamma_ofReal]

theorem real0F1_hasDerivAt (a x : ℝ) : HasDerivAt (real0F1 a) (real0F1 (a+1) x) x := by
  convert! (gamma0F1_hasDerivAt a x).real_of_complex using 1 <;> simp [real0F1]

theorem real0F1_contiguous (a x : ℝ) : real0F1 a x=a*real0F1 (a+1) x+x*real0F1 (a+2) x := by
  have h := gamma0F1_contiguous (a:ℂ) (x:ℂ)
  rw [← real0F1_ofReal a x] at h
  have h1 : (a:ℂ)+1=(a+1:ℝ) := by simp
  have h2 : (a:ℂ)+2=(a+2:ℝ) := by simp
  rw [h1,h2,← real0F1_ofReal (a+1) x,← real0F1_ofReal (a+2) x] at h
  exact_mod_cast h

end Mukanov


namespace Mukanov

/-- Constant bilinear invariant of canonical regularized Bessel series. -/
theorem real0F1_wronskian_invariant (nu x : ℝ) :
    real0F1 nu x*real0F1 (1-nu) x-x*real0F1 (nu+1) x*real0F1 (2-nu) x =
      (Real.Gamma nu)⁻¹*(Real.Gamma (1-nu))⁻¹ := by
  let G := fun y => real0F1 nu y*real0F1 (1-nu) y-y*real0F1 (nu+1) y*real0F1 (2-nu) y
  have hd (y : ℝ) : HasDerivAt G 0 y := by
    have h := ((real0F1_hasDerivAt nu y).mul (real0F1_hasDerivAt (1-nu) y)).sub
      (((hasDerivAt_id y).mul (real0F1_hasDerivAt (nu+1) y)).mul (real0F1_hasDerivAt (2-nu) y))
    have he1 : (1-nu)+1=2-nu := by ring
    have he2 : (2-nu)+1=3-nu := by ring
    have he3 : (nu+1)+1=nu+2 := by ring
    simp only [he1,he2,he3] at h
    convert! h using 1
    have h1 := real0F1_contiguous nu y
    have h2 := real0F1_contiguous (1-nu) y
    simp only [he1,show (1-nu)+2=3-nu by ring] at h2
    simp only [id_eq,Pi.mul_apply]
    rw [h1,h2]
    ring
  have he : G x=G 0 := isOpen_univ.is_const_of_deriv_eq_zero
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).isPreconnected
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    (fun y _ => (hd y).deriv) (Set.mem_univ x) (Set.mem_univ 0)
  simpa [G] using he

/-- Canonical real Bessel J from the actual convergent regularized 0F1 series.
The positive-argument domain is used in subsequent identities. -/
noncomputable def qsiBesselJ (nu z : ℝ) : ℝ := (z/2)^nu*real0F1 (nu+1) (-z^2/4)

/-- Local noninteger-order Y. This definition is used only with sin(pi nu)
nonzero, never advertised as the integer-order continuation. -/
noncomputable def qsiBesselYNoninteger (nu z : ℝ) : ℝ :=
  (Real.cos (Real.pi*nu)*qsiBesselJ nu z-qsiBesselJ (-nu) z)/Real.sin (Real.pi*nu)

/-- Cross-order Wronskian, derived from the series and actual Gamma reflection. -/
theorem qsiBesselJ_cross_order (nu : ℝ) {z : ℝ} (hz : 0 < z) :
    z*(qsiBesselJ nu z*qsiBesselJ (1-nu) z+qsiBesselJ (-nu) z*qsiBesselJ (nu-1) z) =
      2*Real.sin (Real.pi*nu)/Real.pi := by
  have hp : 0 < z/2 := by positivity
  have h1 : (z/2)^nu*(z/2)^(1-nu)=z/2 := by
    rw [← Real.rpow_add hp]
    simp
  have h2 : (z/2)^(-nu)*(z/2)^(nu-1)=(z/2)⁻¹ := by
    rw [← Real.rpow_add hp,show -nu+(nu-1)=(-1:ℝ) by ring,Real.rpow_neg_one]
  have he := real0F1_wronskian_invariant nu (-z^2/4)
  have hg : (Real.Gamma nu)⁻¹*(Real.Gamma (1-nu))⁻¹ = Real.sin (Real.pi*nu)/Real.pi := by
    rw [← mul_inv,Real.Gamma_mul_Gamma_one_sub,inv_div]
  rw [hg] at he
  unfold qsiBesselJ
  simp only [show 1-nu+1=2-nu by ring,show -nu+1=1-nu by ring,
    show nu-1+1=nu by ring]
  calc
    _ = z*((z/2)^nu*(z/2)^(1-nu)*real0F1 (nu+1) (-z^2/4)*real0F1 (2-nu) (-z^2/4)+
        (z/2)^(-nu)*(z/2)^(nu-1)*real0F1 (1-nu) (-z^2/4)*real0F1 nu (-z^2/4)) := by ring
    _ = 2*(real0F1 nu (-z^2/4)*real0F1 (1-nu) (-z^2/4)-
        (-z^2/4)*real0F1 (nu+1) (-z^2/4)*real0F1 (2-nu) (-z^2/4)) := by
      rw [h1,h2]
      field_simp
      <;> ring
    _ = _ := by rw [he]; ring

/-- The sign matches the original momentum convention. -/
theorem qsiBessel_cross_wronskian {nu z : ℝ} (hz : 0 < z)
    (hs : Real.sin (Real.pi*nu) ≠ 0) :
    z*(qsiBesselJ nu z*qsiBesselYNoninteger (nu-1) z-
      qsiBesselYNoninteger nu z*qsiBesselJ (nu-1) z)=2/Real.pi := by
  have hsin : Real.sin (Real.pi*(nu-1))= -Real.sin (Real.pi*nu) := by
    rw [mul_sub, mul_one,Real.sin_sub_pi]
  have hcos : Real.cos (Real.pi*(nu-1))= -Real.cos (Real.pi*nu) := by
    rw [mul_sub,mul_one,Real.cos_sub_pi]
  have hcross := (eq_div_iff Real.pi_ne_zero).mp (qsiBesselJ_cross_order nu hz)
  unfold qsiBesselYNoninteger
  rw [hsin,hcos,show -(nu-1)=1-nu by ring]
  field_simp
  nlinarith only [hcross]

end Mukanov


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


namespace Mukanov
open MeasureTheory Set Filter Topology

noncomputable def gammaExpPolynomial (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-x)^k/(k.factorial : ℝ)
noncomputable def gammaFiniteApprox (T : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  T^a*∑ k ∈ Finset.range n, (-T)^k/((k.factorial : ℝ)*(a+k))

/-- A uniform exponential remainder from the actual complex exponential series. -/
theorem gammaExpPolynomial_error {T x : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T)
    (n : ℕ) (hn : T/(n+1 : ℕ) ≤ 1/2) :
    |Real.exp (-x)-gammaExpPolynomial n x| ≤ 2*T^n/(n.factorial : ℝ) := by
  have hh : ‖(-x : ℂ)‖/(n+1 : ℕ) ≤ 1/2 := by
    simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    exact (div_le_div_of_nonneg_right hxT (by positivity)).trans hn
  have h := Complex.exp_bound' (x := (-x : ℂ)) (n := n) hh
  have he : Complex.exp (-x)-∑ k ∈ Finset.range n, (-x : ℂ)^k/(k.factorial : ℂ) =
      ((Real.exp (-x)-gammaExpPolynomial n x : ℝ) : ℂ) := by
    simp [gammaExpPolynomial,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_div,
      Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_exp]
  rw [he] at h
  simp only [Complex.norm_real,Real.norm_eq_abs,norm_neg,abs_of_nonneg hx] at h
  have hp := pow_le_pow_left₀ hx hxT n
  have hn0 : (0:ℝ) < n.factorial := by positivity
  calc
    _ ≤ x^n/(n.factorial : ℝ)*2 := h
    _ ≤ T^n/(n.factorial : ℝ)*2 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hp hn0.le) (by norm_num)
    _ = _ := by ring

lemma gamma_rpow_integral {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    (∫ x in (0:ℝ)..T, x^(a-1))=T^a/a := by
  rw [integral_rpow (Or.inl (by linarith : (-1:ℝ) < a-1))]
  simp [sub_add_cancel,Real.zero_rpow ha.ne']

/-- Exactly integrate the finite polynomial against the Gamma weight. -/
theorem gammaFiniteApprox_integral {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (n : ℕ) :
    (∫ x in (0:ℝ)..T, gammaExpPolynomial n x*x^(a-1))=gammaFiniteApprox T n a := by
  have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ => ((-1:ℝ)^k/(k.factorial : ℝ))*x^(a+k-1)) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith)).const_mul _
  calc
    _ = ∫ x in (0:ℝ)..T, ∑ k ∈ Finset.range n, ((-1:ℝ)^k/(k.factorial : ℝ))*x^(a+k-1) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hT.le
      intro x hx
      dsimp only
      unfold gammaExpPolynomial
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      have hp : x^k*x^(a-1)=x^(a+k-1) := by
        rw [← Real.rpow_natCast,← Real.rpow_add hx.1]
        congr 1
        ring
      rw [neg_pow]
      calc
        _ = ((-1:ℝ)^k/(k.factorial : ℝ))*(x^k*x^(a-1)) := by ring
        _ = _ := by rw [hp]
    _ = ∑ k ∈ Finset.range n, ((-1:ℝ)^k/(k.factorial : ℝ))*(T^(a+k)/(a+k)) := by
      rw [intervalIntegral.integral_finsetSum (fun k _ => hi k)]
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul]
      rw [gamma_rpow_integral (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith) hT.le]
    _ = gammaFiniteApprox T n a := by
      unfold gammaFiniteApprox
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Real.rpow_add hT,Real.rpow_natCast,neg_pow]
      simp only [div_eq_mul_inv,mul_inv]
      ring

/-- A polynomial-exponential tail is integrated exactly. -/
lemma gamma_linear_exp_tail {T : ℝ} (hT : 0 ≤ T) :
    (∫ x in Ioi T, x*Real.exp (-x))=(T+1)*Real.exp (-T) := by
  have hi : IntegrableOn (fun x : ℝ => x*Real.exp (-x)) (Ioi (0:ℝ)) := by
    simpa [mul_comm,show (2:ℝ)-1=1 by norm_num] using (Real.GammaIntegral_convergent (show (0:ℝ) < 2 by norm_num))
  have hd (x : ℝ) : HasDerivAt (fun t => -((t+1)*Real.exp (-t))) (x*Real.exp (-x)) x := by
    have h := (((hasDerivAt_id x).add_const 1).mul (hasDerivAt_id x).neg.exp).neg
    convert! h using 1 <;> simp only [id_eq,Pi.mul_apply,Pi.neg_apply] <;> ring
  have ht : Tendsto (fun x : ℝ => -((x+1)*Real.exp (-x))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)).neg
    simpa [add_mul] using h
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x)
    (hi.mono_set (Ioi_subset_Ioi hT)) ht
  simpa using h

end Mukanov

namespace Mukanov
open MeasureTheory Set Filter Topology

/-- Integrating the analytic exponential remainder against the exact positive
Gamma weight. The singular but integrable endpoint at zero is retained. -/
theorem gamma_weighted_polynomial_error {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (n : ℕ) (hn : T/(n+1 : ℕ) ≤ 1/2) :
    |(∫ x in (0:ℝ)..T, Real.exp (-x)*x^(a-1))-gammaFiniteApprox T n a| ≤
      (2*T^n/(n.factorial : ℝ))*(T^a/a) := by
  have hw : IntervalIntegrable (fun x : ℝ => x^(a-1)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hc : Continuous (gammaExpPolynomial n) := by unfold gammaExpPolynomial; fun_prop
  have hf := hw.continuousOn_mul (by fun_prop : ContinuousOn (fun x : ℝ => Real.exp (-x)) (uIcc 0 T))
  have hp := hw.continuousOn_mul hc.continuousOn
  rw [← gammaFiniteApprox_integral ha hT]
  rw [← intervalIntegral.integral_sub hf hp]
  calc
    _ ≤ ∫ x in (0:ℝ)..T, |Real.exp (-x)*x^(a-1)-gammaExpPolynomial n x*x^(a-1)| :=
      intervalIntegral.abs_integral_le_integral_abs hT.le
    _ ≤ ∫ x in (0:ℝ)..T, (2*T^n/(n.factorial : ℝ))*x^(a-1) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hT.le (hf.sub hp).abs (hw.const_mul _)
      intro x hx
      rw [← sub_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
      exact mul_le_mul_of_nonneg_right (gammaExpPolynomial_error hx.1.le hx.2.le n hn)
        (Real.rpow_nonneg hx.1.le _)
    _ = _ := by rw [intervalIntegral.integral_const_mul,gamma_rpow_integral ha hT.le]

/-- A rigorous upper tail bound for the actual Gamma integral. -/
theorem gamma_tail_bound {a T : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hT : 1 ≤ T) :
    0 ≤ (∫ x in Ioi T, Real.exp (-x)*x^(a-1)) ∧
      (∫ x in Ioi T, Real.exp (-x)*x^(a-1)) ≤ (T+1)*Real.exp (-T) := by
  have ht0 : 0 ≤ T := le_trans (by norm_num) hT
  have hi := (Real.GammaIntegral_convergent ha).mono_set (Ioi_subset_Ioi ht0)
  have hj : IntegrableOn (fun x : ℝ => x*Real.exp (-x)) (Ioi T) := by
    have h := (Real.GammaIntegral_convergent (show (0:ℝ)<2 by norm_num)).mono_set (Ioi_subset_Ioi ht0)
    simpa [mul_comm,show (2:ℝ)-1=1 by norm_num] using h
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (ht0.trans hx.le) _)
  · rw [← gamma_linear_exp_tail ht0]
    apply setIntegral_mono_on hi hj measurableSet_Ioi
    intro x hx
    have hx1 : 1 ≤ x := hT.trans hx.le
    have hr : x^(a-1) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show a-1 ≤ 1 by linarith)
    calc
      _ ≤ Real.exp (-x)*x := mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
      _ = _ := mul_comm _ _

/-- Gamma enclosure from its canonical integral and a finite exponential
polynomial. No Stirling remainder, numerical oracle or Gamma approximation
is assumed as a new axiom. -/
theorem gamma_finite_enclosure {a T : ℝ} (ha : 1/2 ≤ a) (ha2 : a ≤ 2) (hT : 1 ≤ T)
    (n : ℕ) (hn : T/(n+1 : ℕ) ≤ 1/2) :
    |Real.Gamma a-gammaFiniteApprox T n a| ≤
      4*T^(n+2)/(n.factorial : ℝ)+(T+1)*Real.exp (-T) := by
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < T := by linarith
  have hf := Real.GammaIntegral_convergent ha0
  have hs := intervalIntegral.integral_interval_add_Ioi hf (hf.mono_set (Ioi_subset_Ioi ht0.le))
  rw [← Real.Gamma_eq_integral ha0] at hs
  have hp := gamma_weighted_polynomial_error ha0 ht0 n hn
  have htail := gamma_tail_bound ha0 ha2 hT
  have hpow : T^a ≤ T^2 := by simpa using Real.rpow_le_rpow_of_exponent_le hT ha2
  have hweight : T^a/a ≤ 2*T^2 := by
    apply (div_le_iff₀ ha0).mpr
    have hm := mul_nonneg (sq_nonneg T) (show 0 ≤ 2*a-1 by linarith)
    nlinarith only [hpow,hm]
  have hp' : (2*T^n/(n.factorial : ℝ))*(T^a/a) ≤ 4*T^(n+2)/(n.factorial : ℝ) := by
    calc
      _ ≤ (2*T^n/(n.factorial : ℝ))*(2*T^2) :=
        mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by rw [pow_add]; ring
  have he : Real.Gamma a-gammaFiniteApprox T n a =
      ((∫ x in (0:ℝ)..T, Real.exp (-x)*x^(a-1))-gammaFiniteApprox T n a)+
        (∫ x in Ioi T, Real.exp (-x)*x^(a-1)) := by linarith only [hs]
  rw [he]
  calc
    _ ≤ |(∫ x in (0:ℝ)..T, Real.exp (-x)*x^(a-1))-gammaFiniteApprox T n a|+
      |∫ x in Ioi T, Real.exp (-x)*x^(a-1)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg htail.1]; exact add_le_add (hp.trans hp') htail.2

end Mukanov

namespace Mukanov

lemma gamma_exp_one_lower : (5/2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.exp_bound (x := (1:ℝ)) (n := 4) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hh := (abs_le.mp h).1
  linarith only [hh]

lemma gamma_exp_minus32_upper : Real.exp (-(32:ℝ)) ≤ (2/5 : ℝ)^32 := by
  have he : Real.exp (-(1:ℝ)) ≤ (2/5 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 5/2) gamma_exp_one_lower
    simpa [one_div,Real.exp_neg] using h
  calc
    _ = (Real.exp (-(1:ℝ)))^32 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he 32

/-- Canonical Gamma enclosure with a finite rational remainder. -/
theorem gamma_benchmark_truncation {a : ℝ} (ha : 1/2 ≤ a) (ha2 : a ≤ 2) :
    |Real.Gamma a-gammaFiniteApprox 32 128 a| ≤ (1/100000000000 : ℝ) := by
  have h := gamma_finite_enclosure ha ha2 (by norm_num : (1:ℝ) ≤ 32)
    128 (by norm_num)
  have hr : (4*(32:ℝ)^(128+2)/(Nat.factorial 128 : ℝ)+
      ((32:ℝ)+1)*(2/5 : ℝ)^32) ≤ 1/100000000000 := by norm_num [Nat.factorial]
  have he := gamma_exp_minus32_upper
  linarith only [h,hr,he]

end Mukanov


namespace Mukanov

noncomputable def real0F1Term (a x : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹*(Real.Gamma (a+n))⁻¹*x^n

lemma real0F1Term_hasSum (a x : ℝ) : HasSum (real0F1Term a x) (real0F1 a x) :=
  real0F1_hasSum a x

@[simp] lemma real0F1Term_zero (a x : ℝ) : real0F1Term a x 0=(Real.Gamma a)⁻¹ := by
  simp [real0F1Term]

/-- The original Gamma recurrence preserves the negative first factor. -/
lemma real0F1Term_succ (a x : ℝ) (n : ℕ) (ha : a+n ≠ 0) :
    real0F1Term a x (n+1)=real0F1Term a x n*x/((n+1)*(a+n)) := by
  have hg := Real.Gamma_add_one ha
  have he : a+(n+1 : ℕ)=(a+n)+1 := by push_cast; ring
  unfold real0F1Term
  rw [he,hg,Nat.factorial_succ,pow_succ]
  push_cast
  simp only [mul_inv,div_eq_mul_inv]
  ring

/-- For the benchmark order range the tail ratio is uniformly at most 1/2,
after the potentially negative initial factor has been evaluated explicitly. -/
lemma real0F1Term_tail_ratio {a x : ℝ} (ha : -1/2 ≤ a) (hx : |x| ≤ 1/2)
    {n : ℕ} (hn : 1 ≤ n) :
    |real0F1Term a x (n+1)| ≤ (1/2)*|real0F1Term a x n| := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have han : 0 < a+n := by linarith
  have hd : 1 ≤ (n+1 : ℝ)*(a+n) := by nlinarith only [ha,hn']
  rw [real0F1Term_succ a x n han.ne',abs_div,abs_mul,
    abs_of_pos (mul_pos (by positivity : (0:ℝ) < n+1) han)]
  apply (div_le_iff₀ (mul_pos (by positivity : (0:ℝ) < n+1) han)).mpr
  have h1 := mul_le_mul_of_nonneg_left hx (abs_nonneg (real0F1Term a x n))
  have h2 := mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    (abs_nonneg (real0F1Term a x n)))
  nlinarith only [h1,h2]

/-- Certified truncation of the actual canonical 0F1, using its first unused
term and a proved uniform tail ratio. -/
theorem real0F1_truncation {a x : ℝ} (ha : -1/2 ≤ a) (hx : |x| ≤ 1/2)
    {N : ℕ} (hN : 1 ≤ N) :
    |real0F1 a x-∑ k ∈ Finset.range N, real0F1Term a x k| ≤ 2*|real0F1Term a x N| := by
  have hs := (hasSum_nat_add_iff' N).mpr (real0F1Term_hasSum a x)
  have hb (k : ℕ) : ‖real0F1Term a x (k+N)‖ ≤ |real0F1Term a x N| * (1/2 : ℝ)^k := by
    induction k with
    | zero => simp [Real.norm_eq_abs]
    | succ k ih =>
      rw [Real.norm_eq_abs]
      have hr := real0F1Term_tail_ratio ha hx (n := k+N) (by omega)
      rw [show k+1+N=(k+N)+1 by omega,pow_succ]
      have h := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/2)
      rw [Real.norm_eq_abs] at h
      nlinarith only [hr,h]
  have h := norm_sub_le_of_geometric_bound_of_hasSum
    (by norm_num : (1/2 : ℝ) < 1) hb hs 0
  norm_num [Real.norm_eq_abs,abs_sub_comm] at h ⊢
  nlinarith only [h]

end Mukanov


namespace Mukanov

lemma rationalBound_inv_neg {a b x l u : ℝ} (hx : RationalBound a b x)
    (hb : b < 0) (hl : l ≤ 1/b) (hu : 1/a ≤ u) : RationalBound l u (1/x) := by
  have hn : RationalBound (-b) (-a) (-x) := ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩
  have h := rationalBound_inv_pos hn (neg_pos.mpr hb) (l := -u) (u := -l)
    (by rw [div_neg]; linarith only [hu]) (by rw [div_neg]; linarith only [hl])
  rw [div_neg] at h
  constructor <;> linarith only [h.1,h.2]

lemma rationalBound_widen {a b l u x : ℝ} (h : RationalBound a b x)
    (hl : l ≤ a) (hu : b ≤ u) : RationalBound l u x := ⟨hl.trans h.1,h.2.trans hu⟩

lemma rationalBound_of_error {a b l u x y e : ℝ} (hy : RationalBound a b y)
    (he : |x-y| ≤ e) (hl : l ≤ a-e) (hu : b+e ≤ u) : RationalBound l u x := by
  have h := abs_le.mp he
  constructor <;> linarith only [hy.1,hy.2,h.1,h.2,hl,hu]

noncomputable def logRatioPolynomial (x : ℝ) (n : ℕ) : ℝ :=
  2*∑ k ∈ Finset.range n, x^(2*k+1)/(2*k+1)

lemma rationalBound_log_ratio {x l u : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ)
    (hl : l ≤ logRatioPolynomial x n)
    (hu : logRatioPolynomial x n+2*(x^(2*n+1)/(1-x^2)) ≤ u) :
    RationalBound l u (Real.log ((1+x)/(1-x))) := by
  have hlo := Real.sum_range_le_log_div h0 h1 n
  have hhi := Real.log_div_le_sum_range_add h0 h1 n
  unfold logRatioPolynomial at hl hu
  constructor <;> linarith only [hlo,hhi,hl,hu]

lemma log_thirtytwo : Real.log 32=5*Real.log 2 := by
  have h := Real.log_pow (2:ℝ) 5
  norm_num at h
  exact h

lemma log_twenty : Real.log 20=4*Real.log 2+Real.log (5/4) := by
  have h := Real.log_mul (show (16:ℝ) ≠ 0 by norm_num) (show (5/4:ℝ) ≠ 0 by norm_num)
  have hp := Real.log_pow (2:ℝ) 4
  norm_num at h hp
  linarith only [h,hp]

lemma positive_rpow_exp (x a : ℝ) (hx : 0 < x) : x^a=Real.exp (a*Real.log x) := by
  rw [Real.rpow_def_of_pos hx,mul_comm]

noncomputable def trigCos7 (x : ℝ) : ℝ := 1-x^2/2+x^4/24-x^6/720
noncomputable def trigSin7 (x : ℝ) : ℝ := x-x^3/6+x^5/120-x^7/5040

/-- Taylor enclosures of real sine and cosine are projections of the actual
complex exponential remainder, not externally evaluated trigonometric values. -/
theorem trigTaylor7_error {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x-trigCos7 x| ≤ 2*|x|^8/(Nat.factorial 8 : ℝ) ∧
    |Real.sin x-trigSin7 x| ≤ 2*|x|^8/(Nat.factorial 8 : ℝ) := by
  have hnorm : ‖(x:ℂ)*Complex.I‖=|x| := by simp [Complex.norm_real,Real.norm_eq_abs]
  have h := Complex.exp_bound' (x := (x:ℂ)*Complex.I) (n := 8) (by rw [hnorm]; norm_num; linarith)
  have he : Complex.exp ((x:ℂ)*Complex.I)-
      ∑ k ∈ Finset.range 8, ((x:ℂ)*Complex.I)^k/(k.factorial : ℂ) =
      ((Real.cos x-trigCos7 x : ℝ) : ℂ)+((Real.sin x-trigSin7 x : ℝ) : ℂ)*Complex.I := by
    rw [Complex.exp_mul_I]
    norm_num [Finset.sum_range_succ,Nat.factorial,trigCos7,trigSin7,Complex.ofReal_cos,
      Complex.ofReal_sin,mul_pow,Complex.I_sq,Complex.I_pow_four]
    push_cast
    ring_nf
    norm_num [Complex.I_sq,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq]; ring]
    <;> ring
  have hre := Complex.abs_re_le_norm (Complex.exp ((x:ℂ)*Complex.I)-
      ∑ k ∈ Finset.range 8, ((x:ℂ)*Complex.I)^k/(k.factorial : ℂ))
  have him := Complex.abs_im_le_norm (Complex.exp ((x:ℂ)*Complex.I)-
      ∑ k ∈ Finset.range 8, ((x:ℂ)*Complex.I)^k/(k.factorial : ℂ))
  rw [he,hnorm] at h
  rw [he] at hre him
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,
    add_zero,zero_add,sub_zero] at hre him
  constructor <;> linarith only [hre,him,h]

lemma sin_order_shift (nu : ℝ) : Real.sin (Real.pi*nu)= -Real.cos (Real.pi*(nu-3/2)) := by
  have he : Real.pi*nu=(Real.pi*(nu-3/2)+Real.pi/2)+Real.pi := by ring
  rw [he,Real.sin_add_pi,Real.sin_add_pi_div_two]

lemma cos_order_shift (nu : ℝ) : Real.cos (Real.pi*nu)=Real.sin (Real.pi*(nu-3/2)) := by
  have he : Real.pi*nu=(Real.pi*(nu-3/2)+Real.pi/2)+Real.pi := by ring
  rw [he,Real.cos_add_pi,Real.cos_add_pi_div_two,neg_neg]

end Mukanov

namespace Mukanov

lemma one_twentieth_rpow (a : ℝ) : (1/20 : ℝ)^a=Real.exp (-a*Real.log 20) := by
  rw [positive_rpow_exp _ a (by norm_num),one_div,Real.log_inv]
  congr 1
  ring

theorem trigTaylor7_error_of_le {x r : ℝ} (hx : |x| ≤ r) (hr : r ≤ 1) :
    |Real.cos x-trigCos7 x| ≤ 2*r^8/(Nat.factorial 8 : ℝ) ∧
    |Real.sin x-trigSin7 x| ≤ 2*r^8/(Nat.factorial 8 : ℝ) := by
  have h := trigTaylor7_error (hx.trans hr)
  have hp := pow_le_pow_left₀ (abs_nonneg x) hx 8
  have hb : 2*|x|^8/(Nat.factorial 8 : ℝ) ≤ 2*r^8/(Nat.factorial 8 : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)
  exact ⟨h.1.trans hb,h.2.trans hb⟩

end Mukanov


namespace Mukanov

lemma rationalBound_div_shift_pos {a b x c k l u : ℝ} (hx : RationalBound a b x)
    (ha : 0 < a+k) (hc : 0 ≤ c) (hl : l ≤ c/(b+k)) (hu : c/(a+k) ≤ u) :
    RationalBound l u (c/(x+k)) := by
  have hxpos : 0 < x+k := by linarith only [hx.1,ha]
  constructor
  · exact hl.trans (div_le_div_of_nonneg_left hc hxpos (by linarith only [hx.2]))
  · exact (div_le_div_of_nonneg_left hc ha (by linarith only [hx.1])).trans hu

lemma rationalBound_div_shift_neg {a b x c k l u : ℝ} (hx : RationalBound a b x)
    (ha : 0 < a+k) (hc : c ≤ 0) (hl : l ≤ c/(a+k)) (hu : c/(b+k) ≤ u) :
    RationalBound l u (c/(x+k)) := by
  have h := rationalBound_div_shift_pos hx ha (neg_nonneg.mpr hc)
    (l := -u) (u := -l) (by rw [neg_div]; linarith only [hu])
    (by rw [neg_div]; linarith only [hl])
  rw [neg_div] at h
  constructor <;> linarith only [h.1,h.2]

noncomputable def gammaPartial (a : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-(32:ℝ))^k/((k.factorial : ℝ)*(a+k))

@[simp] lemma gammaPartial_zero (a : ℝ) : gammaPartial a 0=0 := by simp [gammaPartial]

lemma gammaPartial_succ (a : ℝ) (n : ℕ) :
    gammaPartial a (n+1)=gammaPartial a n+((-(32:ℝ))^n/(n.factorial : ℝ))/(a+n) := by
  simp only [gammaPartial,Finset.sum_range_succ,div_mul_eq_div_div]

lemma gammaFiniteApprox_partial (a : ℝ) : gammaFiniteApprox 32 128 a=(32:ℝ)^a*gammaPartial a 128 := rfl

noncomputable def besselPartial (a x : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, real0F1Term a x k

@[simp] lemma besselPartial_zero (a x : ℝ) : besselPartial a x 0=0 := by simp [besselPartial]

lemma besselPartial_succ (a x : ℝ) (n : ℕ) :
    besselPartial a x (n+1)=besselPartial a x n+real0F1Term a x n := by simp [besselPartial,Finset.sum_range_succ]

lemma real0F1Term_initial_Gamma (a x : ℝ) : real0F1Term a x 0=1/Real.Gamma a := by simp [one_div]

lemma real_Gamma_reciprocal_recurrence (a : ℝ) :
    (Real.Gamma a)⁻¹=a*(Real.Gamma (a+1))⁻¹ := by
  have h := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a:ℂ)
  have he : (a:ℂ)+1=((a+1:ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.Gamma_ofReal,Complex.Gamma_ofReal] at h
  exact_mod_cast h

end Mukanov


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


namespace Mukanov

set_option maxHeartbeats 1800000 in
theorem qsiGammaPartialNu32 : RationalBound (-8483276663709110609671803411231240653608056739/100000000000000000000000000000000000) (-169665533274182212193436068224624812123018181/2000000000000000000000000000000000)
    (gammaPartial (qsiHankelOrder (1/5)) 32) := by
  let a : ℝ := qsiHankelOrder (1/5)
  have ha : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) a := by
    have h := qsiHankelBenchmark_constants.1
    exact h
  have hs0 : RationalBound 0 0 (gammaPartial a 0) := by simp [RationalBound]
  have ht0 : RationalBound (67267279399631246708651620877517631/100000000000000000000000000000000000) (67267279399631246708651620877517633/100000000000000000000000000000000000) ((-(32:ℝ))^0/(Nat.factorial 0 : ℝ)/(a+0)) := by
    have h := rationalBound_div_shift_pos ha (k := 0) (c := 1) (l := (67267279399631246708651620877517631/100000000000000000000000000000000000)) (u := (67267279399631246708651620877517633/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs1 : RationalBound (67267279399631246708651620877517631/100000000000000000000000000000000000) (67267279399631246708651620877517633/100000000000000000000000000000000000) (gammaPartial a 1) := by
    have h := rationalBound_add (l := (67267279399631246708651620877517631/100000000000000000000000000000000000)) (u := (67267279399631246708651620877517633/100000000000000000000000000000000000)) hs0 ht0 (by norm_num) (by norm_num)
    rw [show (1:ℕ)=0+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht1 : RationalBound (-643447107083438746791670507627292121/50000000000000000000000000000000000) (-257378842833375498716668203050916847/20000000000000000000000000000000000) ((-(32:ℝ))^1/(Nat.factorial 1 : ℝ)/(a+1)) := by
    have h := rationalBound_div_shift_neg ha (k := 1) (c := (-32)) (l := (-643447107083438746791670507627292121/50000000000000000000000000000000000)) (u := (-257378842833375498716668203050916847/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs2 : RationalBound (-1219626934767246246874689394377066611/100000000000000000000000000000000000) (-609813467383623123437344697188533301/50000000000000000000000000000000000) (gammaPartial a 2) := by
    have h := rationalBound_add (l := (-1219626934767246246874689394377066611/100000000000000000000000000000000000)) (u := (-609813467383623123437344697188533301/50000000000000000000000000000000000)) hs1 ht1 (by norm_num) (by norm_num)
    rw [show (2:ℕ)=1+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht2 : RationalBound (7342382126740014448107965906332751147/50000000000000000000000000000000000) (7342382126740014448107965906332751169/50000000000000000000000000000000000) ((-(32:ℝ))^2/(Nat.factorial 2 : ℝ)/(a+2)) := by
    have h := rationalBound_div_shift_pos ha (k := 2) (c := 512) (l := (7342382126740014448107965906332751147/50000000000000000000000000000000000)) (u := (7342382126740014448107965906332751169/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs3 : RationalBound (13465137318712782649341242418288435683/100000000000000000000000000000000000) (1683142164839097831167655302286054467/12500000000000000000000000000000000) (gammaPartial a 3) := by
    have h := rationalBound_add (l := (13465137318712782649341242418288435683/100000000000000000000000000000000000)) (u := (1683142164839097831167655302286054467/12500000000000000000000000000000000)) hs2 ht2 (by norm_num) (by norm_num)
    rw [show (3:ℕ)=2+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht3 : RationalBound (-30431311934699755218154744406351006081/25000000000000000000000000000000000) (-30431311934699755218154744406351006013/25000000000000000000000000000000000) ((-(32:ℝ))^3/(Nat.factorial 3 : ℝ)/(a+3)) := by
    have h := rationalBound_div_shift_neg ha (k := 3) (c := (-16384/3)) (l := (-30431311934699755218154744406351006081/25000000000000000000000000000000000)) (u := (-30431311934699755218154744406351006013/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs4 : RationalBound (-108260110420086238223277735207115588641/100000000000000000000000000000000000) (-27065027605021559555819433801778897079/25000000000000000000000000000000000) (gammaPartial a 4) := by
    have h := rationalBound_add (l := (-108260110420086238223277735207115588641/100000000000000000000000000000000000)) (u := (-27065027605021559555819433801778897079/25000000000000000000000000000000000)) hs3 ht3 (by norm_num) (by norm_num)
    rw [show (4:ℕ)=3+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht4 : RationalBound (398157437412553643236668946021704613873/50000000000000000000000000000000000) (398157437412553643236668946021704614599/50000000000000000000000000000000000) ((-(32:ℝ))^4/(Nat.factorial 4 : ℝ)/(a+4)) := by
    have h := rationalBound_div_shift_pos ha (k := 4) (c := (131072/3)) (l := (398157437412553643236668946021704613873/50000000000000000000000000000000000)) (u := (398157437412553643236668946021704614599/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs5 : RationalBound (137610952881004209650012031367258727821/20000000000000000000000000000000000) (344027382202510524125030078418146820441/50000000000000000000000000000000000) (gammaPartial a 5) := by
    have h := rationalBound_add (l := (137610952881004209650012031367258727821/20000000000000000000000000000000000)) (u := (344027382202510524125030078418146820441/50000000000000000000000000000000000)) hs4 ht4 (by norm_num) (by norm_num)
    rw [show (5:ℕ)=4+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht5 : RationalBound (-538841554734704559794084991590883016733/12500000000000000000000000000000000) (-4310732437877636478352679932727064127217/100000000000000000000000000000000000) ((-(32:ℝ))^5/(Nat.factorial 5 : ℝ)/(a+5)) := by
    have h := rationalBound_div_shift_neg ha (k := 5) (c := (-4194304/15)) (l := (-538841554734704559794084991590883016733/12500000000000000000000000000000000)) (u := (-4310732437877636478352679932727064127217/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs6 : RationalBound (-3622677673472615430102619775890770494759/100000000000000000000000000000000000) (-724535534694523086020523955178154097267/20000000000000000000000000000000000) (gammaPartial a 6) := by
    have h := rationalBound_add (l := (-3622677673472615430102619775890770494759/100000000000000000000000000000000000)) (u := (-724535534694523086020523955178154097267/20000000000000000000000000000000000)) hs5 ht5 (by norm_num) (by norm_num)
    rw [show (6:ℕ)=5+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht6 : RationalBound (9959839710044234152772949972064039310853/50000000000000000000000000000000000) (9959839710044234152772949972064039324157/50000000000000000000000000000000000) ((-(32:ℝ))^6/(Nat.factorial 6 : ℝ)/(a+6)) := by
    have h := rationalBound_div_shift_pos ha (k := 6) (c := (67108864/45)) (l := (9959839710044234152772949972064039310853/50000000000000000000000000000000000)) (u := (9959839710044234152772949972064039324157/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs7 : RationalBound (16297001746615852875443280168237308126947/100000000000000000000000000000000000) (16297001746615852875443280168237308161979/100000000000000000000000000000000000) (gammaPartial a 7) := by
    have h := rationalBound_add (l := (16297001746615852875443280168237308126947/100000000000000000000000000000000000)) (u := (16297001746615852875443280168237308161979/100000000000000000000000000000000000)) hs6 ht6 (by norm_num) (by norm_num)
    rw [show (7:ℕ)=6+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht7 : RationalBound (-40165689933437705635919022892607170833881/50000000000000000000000000000000000) (-16066275973375082254367609157042868314621/20000000000000000000000000000000000) ((-(32:ℝ))^7/(Nat.factorial 7 : ℝ)/(a+7)) := by
    have h := rationalBound_div_shift_neg ha (k := 7) (c := (-2147483648/315)) (l := (-40165689933437705635919022892607170833881/50000000000000000000000000000000000)) (u := (-16066275973375082254367609157042868314621/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs8 : RationalBound (-12806875624051911679278953123395406708163/20000000000000000000000000000000000) (-32017189060129779198197382808488516705563/50000000000000000000000000000000000) (gammaPartial a 8) := by
    have h := rationalBound_add (l := (-12806875624051911679278953123395406708163/20000000000000000000000000000000000)) (u := (-32017189060129779198197382808488516705563/50000000000000000000000000000000000)) hs7 ht7 (by norm_num) (by norm_num)
    rw [show (8:ℕ)=7+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht8 : RationalBound (287454028458069016237574823299893165690499/100000000000000000000000000000000000) (287454028458069016237574823299893165993511/100000000000000000000000000000000000) ((-(32:ℝ))^8/(Nat.factorial 8 : ℝ)/(a+8)) := by
    have h := rationalBound_div_shift_pos ha (k := 8) (c := (8589934592/315)) (l := (287454028458069016237574823299893165690499/100000000000000000000000000000000000)) (u := (287454028458069016237574823299893165993511/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs9 : RationalBound (55854912584452364460295014420729033037421/25000000000000000000000000000000000) (44683930067561891568236011536583226516477/20000000000000000000000000000000000) (gammaPartial a 9) := by
    have h := rationalBound_add (l := (55854912584452364460295014420729033037421/25000000000000000000000000000000000)) (u := (44683930067561891568236011536583226516477/20000000000000000000000000000000000)) hs8 ht8 (by norm_num) (by norm_num)
    rw [show (9:ℕ)=8+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht9 : RationalBound (-924595519723090276115233484869318724230243/100000000000000000000000000000000000) (-18491910394461805522304669697386374466971/2000000000000000000000000000000000) ((-(32:ℝ))^9/(Nat.factorial 9 : ℝ)/(a+9)) := by
    have h := rationalBound_div_shift_neg ha (k := 9) (c := (-274877906944/2835)) (l := (-924595519723090276115233484869318724230243/100000000000000000000000000000000000)) (u := (-18491910394461805522304669697386374466971/2000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs10 : RationalBound (-701175869385280818274053427186402592080559/100000000000000000000000000000000000) (-140235173877056163654810685437280518153233/20000000000000000000000000000000000) (gammaPartial a 10) := by
    have h := rationalBound_add (l := (-701175869385280818274053427186402592080559/100000000000000000000000000000000000)) (u := (-140235173877056163654810685437280518153233/20000000000000000000000000000000000)) hs9 ht9 (by norm_num) (by norm_num)
    rw [show (10:ℕ)=9+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht10 : RationalBound (2701126928559785979355905916476631116285281/100000000000000000000000000000000000) (1350563464279892989677952958238315559318413/50000000000000000000000000000000000) ((-(32:ℝ))^10/(Nat.factorial 10 : ℝ)/(a+10)) := by
    have h := rationalBound_div_shift_pos ha (k := 10) (c := (4398046511104/14175)) (l := (2701126928559785979355905916476631116285281/100000000000000000000000000000000000)) (u := (1350563464279892989677952958238315559318413/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs11 : RationalBound (999975529587252580540926244645114262102361/50000000000000000000000000000000000) (1999951059174505161081852489290228527870661/100000000000000000000000000000000000) (gammaPartial a 11) := by
    have h := rationalBound_add (l := (999975529587252580540926244645114262102361/50000000000000000000000000000000000)) (u := (1999951059174505161081852489290228527870661/100000000000000000000000000000000000)) hs10 ht10 (by norm_num) (by norm_num)
    rw [show (11:ℕ)=10+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht11 : RationalBound (-1807130906280630519594067398212998785509259/25000000000000000000000000000000000) (-3614261812561261039188134796425997568124007/50000000000000000000000000000000000) ((-(32:ℝ))^11/(Nat.factorial 11 : ℝ)/(a+11)) := by
    have h := rationalBound_div_shift_neg ha (k := 11) (c := (-140737488355328/155925)) (l := (-1807130906280630519594067398212998785509259/25000000000000000000000000000000000)) (u := (-3614261812561261039188134796425997568124007/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs12 : RationalBound (-2614286282974008458647208551780883308916157/50000000000000000000000000000000000) (-5228572565948016917294417103561766608377353/100000000000000000000000000000000000) (gammaPartial a 12) := by
    have h := rationalBound_add (l := (-2614286282974008458647208551780883308916157/50000000000000000000000000000000000)) (u := (-5228572565948016917294417103561766608377353/100000000000000000000000000000000000)) hs11 ht11 (by norm_num) (by norm_num)
    rw [show (12:ℕ)=11+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht12 : RationalBound (1115424282647954580686773884795007857289317/6250000000000000000000000000000000) (3569357704473454658197676431344025145972409/20000000000000000000000000000000000) ((-(32:ℝ))^12/(Nat.factorial 12 : ℝ)/(a+12)) := by
    have h := rationalBound_div_shift_pos ha (k := 12) (c := (1125899906842624/467775)) (l := (1115424282647954580686773884795007857289317/6250000000000000000000000000000000)) (u := (3569357704473454658197676431344025145972409/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs13 : RationalBound (6309107978209628186846982526579179549398379/50000000000000000000000000000000000) (3154553989104814093423491263289589780371173/25000000000000000000000000000000000) (gammaPartial a 13) := by
    have h := rationalBound_add (l := (6309107978209628186846982526579179549398379/50000000000000000000000000000000000)) (u := (3154553989104814093423491263289589780371173/25000000000000000000000000000000000)) hs12 ht12 (by norm_num) (by norm_num)
    rw [show (13:ℕ)=12+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht13 : RationalBound (-10224515453754743210704595173760920598797683/25000000000000000000000000000000000) (-8179612363003794568563676139008736473391819/20000000000000000000000000000000000) ((-(32:ℝ))^13/(Nat.factorial 13 : ℝ)/(a+13)) := by
    have h := rationalBound_div_shift_neg ha (k := 13) (c := (-36028797018963968/6081075)) (l := (-10224515453754743210704595173760920598797683/25000000000000000000000000000000000)) (u := (-8179612363003794568563676139008736473391819/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs14 : RationalBound (-14139922929299858234562207820942661648196987/50000000000000000000000000000000000) (-28279845858599716469124415641885323245474403/100000000000000000000000000000000000) (gammaPartial a 14) := by
    have h := rationalBound_add (l := (-14139922929299858234562207820942661648196987/50000000000000000000000000000000000)) (u := (-28279845858599716469124415641885323245474403/100000000000000000000000000000000000)) hs13 ht13 (by norm_num) (by norm_num)
    rw [show (14:ℕ)=13+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht14 : RationalBound (10930627223252971210374417308782945436023647/12500000000000000000000000000000000) (21861254446505942420748834617565890886163527/25000000000000000000000000000000000) ((-(32:ℝ))^14/(Nat.factorial 14 : ℝ)/(a+14)) := by
    have h := rationalBound_div_shift_pos ha (k := 14) (c := (576460752303423488/42567525)) (l := (10930627223252971210374417308782945436023647/12500000000000000000000000000000000)) (u := (21861254446505942420748834617565890886163527/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs15 : RationalBound (29582585963712026606935461414189120095897601/50000000000000000000000000000000000) (11833034385484810642774184565675648059835941/20000000000000000000000000000000000) (gammaPartial a 15) := by
    have h := rationalBound_add (l := (29582585963712026606935461414189120095897601/50000000000000000000000000000000000)) (u := (11833034385484810642774184565675648059835941/20000000000000000000000000000000000)) hs14 ht14 (by norm_num) (by norm_num)
    rw [show (15:ℕ)=14+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht15 : RationalBound (-17523416416999811227076669103416116889682277/10000000000000000000000000000000000) (-17523416416999811227076669103416116879053397/10000000000000000000000000000000000) ((-(32:ℝ))^15/(Nat.factorial 15 : ℝ)/(a+15)) := by
    have h := rationalBound_div_shift_neg ha (k := 15) (c := (-18446744073709551616/638512875)) (l := (-17523416416999811227076669103416116889682277/10000000000000000000000000000000000)) (u := (-17523416416999811227076669103416116879053397/10000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs16 : RationalBound (-7254312015160878691055985512861433044064223/6250000000000000000000000000000000) (-23213798448514811811379153641156585698270853/20000000000000000000000000000000000) (gammaPartial a 16) := by
    have h := rationalBound_add (l := (-7254312015160878691055985512861433044064223/6250000000000000000000000000000000)) (u := (-23213798448514811811379153641156585698270853/20000000000000000000000000000000000)) hs15 ht15 (by norm_num) (by norm_num)
    rw [show (16:ℕ)=15+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht16 : RationalBound (330426228071451672918217424020461522181086379/100000000000000000000000000000000000) (165213114035725836459108712010230761185022991/50000000000000000000000000000000000) ((-(32:ℝ))^16/(Nat.factorial 16 : ℝ)/(a+16)) := by
    have h := rationalBound_div_shift_pos ha (k := 16) (c := (36893488147419103232/638512875)) (l := (330426228071451672918217424020461522181086379/100000000000000000000000000000000000)) (u := (165213114035725836459108712010230761185022991/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs17 : RationalBound (214357235828877613861321655814678593476058811/100000000000000000000000000000000000) (214357235828877613861321655814678593878691717/100000000000000000000000000000000000) (gammaPartial a 17) := by
    have h := rationalBound_add (l := (214357235828877613861321655814678593476058811/100000000000000000000000000000000000)) (u := (214357235828877613861321655814678593878691717/100000000000000000000000000000000000)) hs16 ht16 (by norm_num) (by norm_num)
    rw [show (17:ℕ)=16+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht17 : RationalBound (-147083487567069458528532790573638552312322781/25000000000000000000000000000000000) (-294166975134138917057065581147277104465521187/50000000000000000000000000000000000) ((-(32:ℝ))^17/(Nat.factorial 17 : ℝ)/(a+17)) := by
    have h := rationalBound_div_shift_neg ha (k := 17) (c := (-1180591620717411303424/10854718875)) (l := (-147083487567069458528532790573638552312322781/25000000000000000000000000000000000)) (u := (-294166975134138917057065581147277104465521187/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs18 : RationalBound (-373976714439400220252809506479875615773232313/100000000000000000000000000000000000) (-373976714439400220252809506479875615052350657/100000000000000000000000000000000000) (gammaPartial a 18) := by
    have h := rationalBound_add (l := (-373976714439400220252809506479875615773232313/100000000000000000000000000000000000)) (u := (-373976714439400220252809506479875615052350657/100000000000000000000000000000000000)) hs17 ht17 (by norm_num) (by norm_num)
    rw [show (18:ℕ)=17+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht18 : RationalBound (992252874633115961613533507342837961863043649/100000000000000000000000000000000000) (62015804664569747600845844208927372648265063/6250000000000000000000000000000000) ((-(32:ℝ))^18/(Nat.factorial 18 : ℝ)/(a+18)) := by
    have h := rationalBound_div_shift_pos ha (k := 18) (c := (18889465931478580854784/97692469875)) (l := (992252874633115961613533507342837961863043649/100000000000000000000000000000000000)) (u := (62015804664569747600845844208927372648265063/6250000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs19 : RationalBound (77284520024214467670090500107870293261226417/12500000000000000000000000000000000) (618276160193715741360724000862962347319890351/100000000000000000000000000000000000) (gammaPartial a 19) := by
    have h := rationalBound_add (l := (77284520024214467670090500107870293261226417/12500000000000000000000000000000000)) (u := (618276160193715741360724000862962347319890351/100000000000000000000000000000000000)) hs18 ht18 (by norm_num) (by norm_num)
    rw [show (19:ℕ)=18+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht19 : RationalBound (-397397327234653907009107347043162738917482813/25000000000000000000000000000000000) (-397397327234653907009107347043162738723503727/25000000000000000000000000000000000) ((-(32:ℝ))^19/(Nat.factorial 19 : ℝ)/(a+19)) := by
    have h := rationalBound_div_shift_neg ha (k := 19) (c := (-604462909807314587353088/1856156927625)) (l := (-397397327234653907009107347043162738917482813/25000000000000000000000000000000000)) (u := (-397397327234653907009107347043162738723503727/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs20 : RationalBound (-242828287186224971668926346827422152395029979/25000000000000000000000000000000000) (-971313148744899886675705387309688607574124557/100000000000000000000000000000000000) (gammaPartial a 20) := by
    have h := rationalBound_add (l := (-242828287186224971668926346827422152395029979/25000000000000000000000000000000000)) (u := (-971313148744899886675705387309688607574124557/100000000000000000000000000000000000)) hs19 ht19 (by norm_num) (by norm_num)
    rw [show (20:ℕ)=19+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht20 : RationalBound (1212487069898364454744826502472733228361761633/50000000000000000000000000000000000) (121248706989836445474482650247273322892606063/5000000000000000000000000000000000) ((-(32:ℝ))^20/(Nat.factorial 20 : ℝ)/(a+20)) := by
    have h := rationalBound_div_shift_pos ha (k := 20) (c := (4835703278458516698824704/9280784638125)) (l := (1212487069898364454744826502472733228361761633/50000000000000000000000000000000000)) (u := (121248706989836445474482650247273322892606063/5000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs21 : RationalBound (29073219821036580456278952352715556942868067/2000000000000000000000000000000000) (1453660991051829022813947617635777850277996703/100000000000000000000000000000000000) (gammaPartial a 21) := by
    have h := rationalBound_add (l := (29073219821036580456278952352715556942868067/2000000000000000000000000000000000)) (u := (1453660991051829022813947617635777850277996703/100000000000000000000000000000000000)) hs20 ht20 (by norm_num) (by norm_num)
    rw [show (21:ℕ)=20+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht21 : RationalBound (-706173963919701529973608088829610958323876321/20000000000000000000000000000000000) (-3530869819598507649868040444148054790049171461/100000000000000000000000000000000000) ((-(32:ℝ))^21/(Nat.factorial 21 : ℝ)/(a+21)) := by
    have h := rationalBound_div_shift_neg ha (k := 21) (c := (-154742504910672534362390528/194896477400625)) (l := (-706173963919701529973608088829610958323876321/20000000000000000000000000000000000)) (u := (-3530869819598507649868040444148054790049171461/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs22 : RationalBound (-415441765709335725410818565302455388895195651/20000000000000000000000000000000000) (-1038604414273339313527046413256138469885587379/50000000000000000000000000000000000) (gammaPartial a 22) := by
    have h := rationalBound_add (l := (-415441765709335725410818565302455388895195651/20000000000000000000000000000000000)) (u := (-1038604414273339313527046413256138469885587379/50000000000000000000000000000000000)) hs21 ht21 (by norm_num) (by norm_num)
    rw [show (22:ℕ)=21+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht22 : RationalBound (4917140888469464992111454984789097168927457867/100000000000000000000000000000000000) (1229285222117366248027863746197274292755262857/25000000000000000000000000000000000) ((-(32:ℝ))^22/(Nat.factorial 22 : ℝ)/(a+22)) := by
    have h := rationalBound_div_shift_pos ha (k := 22) (c := (2475880078570760549798248448/2143861251406875)) (l := (4917140888469464992111454984789097168927457867/100000000000000000000000000000000000)) (u := (1229285222117366248027863746197274292755262857/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs23 : RationalBound (709983014980696591264340539569205056112869903/25000000000000000000000000000000000) (283993205992278636505736215827682023124987667/10000000000000000000000000000000000) (gammaPartial a 23) := by
    have h := rationalBound_add (l := (709983014980696591264340539569205056112869903/25000000000000000000000000000000000)) (u := (283993205992278636505736215827682023124987667/10000000000000000000000000000000000)) hs22 ht22 (by norm_num) (by norm_num)
    rw [show (23:ℕ)=22+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht23 : RationalBound (-6561852502633041443682556877085808500472442791/100000000000000000000000000000000000) (-6561852502633041443682556877085808497792670727/100000000000000000000000000000000000) ((-(32:ℝ))^23/(Nat.factorial 23 : ℝ)/(a+23)) := by
    have h := rationalBound_div_shift_neg ha (k := 23) (c := (-79228162514264337593543950336/49308808782358125)) (l := (-6561852502633041443682556877085808500472442791/100000000000000000000000000000000000)) (u := (-6561852502633041443682556877085808497792670727/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs24 : RationalBound (-3721920442710255078625194718808988276020963179/100000000000000000000000000000000000) (-3721920442710255078625194718808988266542794057/100000000000000000000000000000000000) (gammaPartial a 24) := by
    have h := rationalBound_add (l := (-3721920442710255078625194718808988276020963179/100000000000000000000000000000000000)) (u := (-3721920442710255078625194718808988266542794057/100000000000000000000000000000000000)) hs23 ht23 (by norm_num) (by norm_num)
    rw [show (24:ℕ)=23+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht24 : RationalBound (4202926485838617535114294837807008052627778431/50000000000000000000000000000000000) (4202926485838617535114294837807008054276851023/50000000000000000000000000000000000) ((-(32:ℝ))^24/(Nat.factorial 24 : ℝ)/(a+24)) := by
    have h := rationalBound_div_shift_pos ha (k := 24) (c := (316912650057057350374175801344/147926426347074375)) (l := (4202926485838617535114294837807008052627778431/50000000000000000000000000000000000)) (u := (4202926485838617535114294837807008054276851023/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs25 : RationalBound (4683932528966979991603394956805027829234593683/100000000000000000000000000000000000) (4683932528966979991603394956805027842010907989/100000000000000000000000000000000000) (gammaPartial a 25) := by
    have h := rationalBound_add (l := (4683932528966979991603394956805027829234593683/100000000000000000000000000000000000)) (u := (4683932528966979991603394956805027842010907989/100000000000000000000000000000000000)) hs24 ht24 (by norm_num) (by norm_num)
    rw [show (25:ℕ)=24+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht25 : RationalBound (-517663396959320722373701595147111651853299981/5000000000000000000000000000000000) (-10353267939186414447474031902942233033157130511/100000000000000000000000000000000000) ((-(32:ℝ))^25/(Nat.factorial 25 : ℝ)/(a+25)) := by
    have h := rationalBound_div_shift_neg ha (k := 25) (c := (-10141204801825835211973625643008/3698160658676859375)) (l := (-517663396959320722373701595147111651853299981/5000000000000000000000000000000000)) (u := (-10353267939186414447474031902942233033157130511/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs26 : RationalBound (-5669335410219434455870636946137205207831405937/100000000000000000000000000000000000) (-2834667705109717227935318473068602595573111261/50000000000000000000000000000000000) (gammaPartial a 26) := by
    have h := rationalBound_add (l := (-5669335410219434455870636946137205207831405937/100000000000000000000000000000000000)) (u := (-2834667705109717227935318473068602595573111261/50000000000000000000000000000000000)) hs25 ht25 (by norm_num) (by norm_num)
    rw [show (26:ℕ)=25+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht26 : RationalBound (306972369963245923346271216487422433883920247/2500000000000000000000000000000000) (12278894798529836933850848659496897359824038177/100000000000000000000000000000000000) ((-(32:ℝ))^26/(Nat.factorial 26 : ℝ)/(a+26)) := by
    have h := rationalBound_div_shift_pos ha (k := 26) (c := (162259276829213363391578010288128/48076088562799171875)) (l := (306972369963245923346271216487422433883920247/2500000000000000000000000000000000)) (u := (12278894798529836933850848659496897359824038177/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs27 : RationalBound (6609559388310402477980211713359692147525403943/100000000000000000000000000000000000) (1321911877662080495596042342671938433735563131/20000000000000000000000000000000000) (gammaPartial a 27) := by
    have h := rationalBound_add (l := (6609559388310402477980211713359692147525403943/100000000000000000000000000000000000)) (u := (1321911877662080495596042342671938433735563131/20000000000000000000000000000000000)) hs26 ht26 (by norm_num) (by norm_num)
    rw [show (27:ℕ)=26+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht27 : RationalBound (-14041900828020195478845082274118344237864873117/100000000000000000000000000000000000) (-14041900828020195478845082274118344232935573923/100000000000000000000000000000000000) ((-(32:ℝ))^27/(Nat.factorial 27 : ℝ)/(a+27)) := by
    have h := rationalBound_div_shift_neg ha (k := 27) (c := (-5192296858534827628530496329220096/1298054391195577640625)) (l := (-14041900828020195478845082274118344237864873117/100000000000000000000000000000000000)) (u := (-14041900828020195478845082274118344232935573923/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs28 : RationalBound (-3716170719854896500432435280379326045169734587/50000000000000000000000000000000000) (-1858085359927448250216217640189663016064439567/25000000000000000000000000000000000) (gammaPartial a 28) := by
    have h := rationalBound_add (l := (-3716170719854896500432435280379326045169734587/50000000000000000000000000000000000)) (u := (-1858085359927448250216217640189663016064439567/25000000000000000000000000000000000)) hs27 ht27 (by norm_num) (by norm_num)
    rw [show (28:ℕ)=27+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht28 : RationalBound (15503643413863176026129184097967129854849536329/100000000000000000000000000000000000) (3875910853465794006532296024491782465026848941/25000000000000000000000000000000000) ((-(32:ℝ))^28/(Nat.factorial 28 : ℝ)/(a+28)) := by
    have h := rationalBound_div_shift_pos ha (k := 28) (c := (41538374868278621028243970633760768/9086380738369043484375)) (l := (15503643413863176026129184097967129854849536329/100000000000000000000000000000000000)) (u := (3875910853465794006532296024491782465026848941/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs29 : RationalBound (1614260394830676605052862707441695552902013431/20000000000000000000000000000000000) (1008912746769172878158039192151059724481204687/12500000000000000000000000000000000) (gammaPartial a 29) := by
    have h := rationalBound_add (l := (1614260394830676605052862707441695552902013431/20000000000000000000000000000000000)) (u := (1008912746769172878158039192151059724481204687/12500000000000000000000000000000000)) hs28 ht28 (by norm_num) (by norm_num)
    rw [show (29:ℕ)=28+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht29 : RationalBound (-16546321574708002933380886189317975327008660843/100000000000000000000000000000000000) (-16546321574708002933380886189317975321581254099/100000000000000000000000000000000000) ((-(32:ℝ))^29/(Nat.factorial 29 : ℝ)/(a+29)) := by
    have h := rationalBound_div_shift_neg ha (k := 29) (c := (-1329227995784915872903807060280344576/263505041412702261046875)) (l := (-16546321574708002933380886189317975327008660843/100000000000000000000000000000000000)) (u := (-16546321574708002933380886189317975321581254099/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs30 : RationalBound (-1059377450069327488514571581513687195312324211/12500000000000000000000000000000000) (-8475019600554619908116572652109497525731616603/100000000000000000000000000000000000) (gammaPartial a 30) := by
    have h := rationalBound_add (l := (-1059377450069327488514571581513687195312324211/12500000000000000000000000000000000)) (u := (-8475019600554619908116572652109497525731616603/100000000000000000000000000000000000)) hs29 ht29 (by norm_num) (by norm_num)
    rw [show (30:ℕ)=29+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht30 : RationalBound (4272218157838052023106967669401369659922313351/25000000000000000000000000000000000) (17088872631352208092427870677605478645116599927/100000000000000000000000000000000000) ((-(32:ℝ))^30/(Nat.factorial 30 : ℝ)/(a+30)) := by
    have h := rationalBound_div_shift_pos ha (k := 30) (c := (21267647932558653966460912964485513216/3952575621190533915703125)) (l := (4272218157838052023106967669401369659922313351/25000000000000000000000000000000000)) (u := (17088872631352208092427870677605478645116599927/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs31 : RationalBound (2153463257699397046077824506373995269297664929/25000000000000000000000000000000000) (2153463257699397046077824506373995279846245831/25000000000000000000000000000000000) (gammaPartial a 31) := by
    have h := rationalBound_add (l := (2153463257699397046077824506373995269297664929/25000000000000000000000000000000000)) (u := (2153463257699397046077824506373995279846245831/25000000000000000000000000000000000)) hs30 ht30 (by norm_num) (by norm_num)
    rw [show (31:ℕ)=30+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht31 : RationalBound (-3419425938901339758796620287345444346159743291/20000000000000000000000000000000000) (-8548564847253349396991550718363610862767946187/50000000000000000000000000000000000) ((-(32:ℝ))^31/(Nat.factorial 31 : ℝ)/(a+31)) := by
    have h := rationalBound_div_shift_neg ha (k := 31) (c := (-680564733841876926926749214863536422912/122529844256906551386796875)) (l := (-3419425938901339758796620287345444346159743291/20000000000000000000000000000000000)) (u := (-8548564847253349396991550718363610862767946187/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs32 : RationalBound (-8483276663709110609671803411231240653608056739/100000000000000000000000000000000000) (-169665533274182212193436068224624812123018181/2000000000000000000000000000000000) (gammaPartial a 32) := by
    have h := rationalBound_add (l := (-8483276663709110609671803411231240653608056739/100000000000000000000000000000000000)) (u := (-169665533274182212193436068224624812123018181/2000000000000000000000000000000000)) hs31 ht31 (by norm_num) (by norm_num)
    rw [show (32:ℕ)=31+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  exact hs32

set_option maxHeartbeats 1800000 in
theorem qsiGammaPartialNu64 : RationalBound (-17283387662883944413172895993086235743007/100000000000000000000000000000000000) (-8641693831441972206586447996504538595221/50000000000000000000000000000000000)
    (gammaPartial (qsiHankelOrder (1/5)) 64) := by
  let a : ℝ := qsiHankelOrder (1/5)
  have ha : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) a := by
    have h := qsiHankelBenchmark_constants.1
    exact h
  have hs32 := qsiGammaPartialNu32
  have ht32 : RationalBound (8293281746184549232998817204461611099882108373/50000000000000000000000000000000000) (16586563492369098465997634408923222204717409991/100000000000000000000000000000000000) ((-(32:ℝ))^32/(Nat.factorial 32 : ℝ)/(a+32)) := by
    have h := rationalBound_div_shift_pos ha (k := 32) (c := (680564733841876926926749214863536422912/122529844256906551386796875)) (l := (8293281746184549232998817204461611099882108373/50000000000000000000000000000000000)) (u := (16586563492369098465997634408923222204717409991/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs33 : RationalBound (8103286828659987856325830997691981546156160007/100000000000000000000000000000000000) (8103286828659987856325830997691981598566500941/100000000000000000000000000000000000) (gammaPartial a 33) := by
    have h := rationalBound_add (l := (8103286828659987856325830997691981546156160007/100000000000000000000000000000000000)) (u := (8103286828659987856325830997691981598566500941/100000000000000000000000000000000000)) hs32 ht32 (by norm_num) (by norm_num)
    rw [show (33:ℕ)=32+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht33 : RationalBound (-15617558133866738053063481438770446753951529027/100000000000000000000000000000000000) (-7808779066933369026531740719385223374711471277/50000000000000000000000000000000000) ((-(32:ℝ))^33/(Nat.factorial 33 : ℝ)/(a+33)) := by
    have h := rationalBound_div_shift_neg ha (k := 33) (c := (-21778071482940061661655974875633165533184/4043484860477916195764296875)) (l := (-15617558133866738053063481438770446753951529027/100000000000000000000000000000000000)) (u := (-7808779066933369026531740719385223374711471277/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs34 : RationalBound (-375713565260337509836882522053923260389768451/5000000000000000000000000000000000) (-7514271305206750196737650441078465150856441613/100000000000000000000000000000000000) (gammaPartial a 34) := by
    have h := rationalBound_add (l := (-375713565260337509836882522053923260389768451/5000000000000000000000000000000000)) (u := (-7514271305206750196737650441078465150856441613/100000000000000000000000000000000000)) hs33 ht33 (by norm_num) (by norm_num)
    rw [show (34:ℕ)=33+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht34 : RationalBound (14284669066201538543184656773395750893596373073/100000000000000000000000000000000000) (1428466906620153854318465677339575089762174217/10000000000000000000000000000000000) ((-(32:ℝ))^34/(Nat.factorial 34 : ℝ)/(a+34)) := by
    have h := rationalBound_div_shift_pos ha (k := 34) (c := (348449143727040986586495598010130648530944/68739242628124575327993046875)) (l := (14284669066201538543184656773395750893596373073/100000000000000000000000000000000000)) (u := (1428466906620153854318465677339575089762174217/10000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs35 : RationalBound (6770397760994788346447006332317285685801004053/100000000000000000000000000000000000) (6770397760994788346447006332317285746765300557/100000000000000000000000000000000000) (gammaPartial a 35) := by
    have h := rationalBound_add (l := (6770397760994788346447006332317285685801004053/100000000000000000000000000000000000)) (u := (6770397760994788346447006332317285746765300557/100000000000000000000000000000000000)) hs34 ht34 (by norm_num) (by norm_num)
    rw [show (35:ℕ)=34+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht35 : RationalBound (-3175580483018223678621970283564990082278872091/25000000000000000000000000000000000) (-1587790241509111839310985141782495040704265341/12500000000000000000000000000000000) ((-(32:ℝ))^35/(Nat.factorial 35 : ℝ)/(a+35)) := by
    have h := rationalBound_div_shift_neg ha (k := 35) (c := (-11150372599265311570767859136324180752990208/2405873491984360136479756640625)) (l := (-3175580483018223678621970283564990082278872091/25000000000000000000000000000000000)) (u := (-1587790241509111839310985141782495040704265341/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs36 : RationalBound (-5931924171078106368040874801942674643314484311/100000000000000000000000000000000000) (-5931924171078106368040874801942674578868822171/100000000000000000000000000000000000) (gammaPartial a 36) := by
    have h := rationalBound_add (l := (-5931924171078106368040874801942674643314484311/100000000000000000000000000000000000)) (u := (-5931924171078106368040874801942674578868822171/100000000000000000000000000000000000)) hs35 ht35 (by norm_num) (by norm_num)
    rw [show (36:ℕ)=35+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht36 : RationalBound (10989753179625574111277433878428159571207626891/100000000000000000000000000000000000) (5494876589812787055638716939214079787069637389/50000000000000000000000000000000000) ((-(32:ℝ))^36/(Nat.factorial 36 : ℝ)/(a+36)) := by
    have h := rationalBound_div_shift_pos ha (k := 36) (c := (89202980794122492566142873090593446023921664/21652861427859241228317809765625)) (l := (10989753179625574111277433878428159571207626891/100000000000000000000000000000000000)) (u := (5494876589812787055638716939214079787069637389/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs37 : RationalBound (252891450427373387161827953824274246394657129/5000000000000000000000000000000000) (5057829008547467743236559076485484995270452607/100000000000000000000000000000000000) (gammaPartial a 37) := by
    have h := rationalBound_add (l := (252891450427373387161827953824274246394657129/5000000000000000000000000000000000)) (u := (5057829008547467743236559076485484995270452607/100000000000000000000000000000000000)) hs36 ht36 (by norm_num) (by norm_num)
    rw [show (37:ℕ)=36+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht37 : RationalBound (-4628845712746232920050190920155611155229619253/50000000000000000000000000000000000) (-578605714093279115006273865019451394253362909/6250000000000000000000000000000000) ((-(32:ℝ))^37/(Nat.factorial 37 : ℝ)/(a+37)) := by
    have h := rationalBound_div_shift_neg ha (k := 37) (c := (-2854495385411919762116571938898990272765493248/801155872830791925447758961328125)) (l := (-4628845712746232920050190920155611155229619253/50000000000000000000000000000000000)) (u := (-578605714093279115006273865019451394253362909/6250000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs38 : RationalBound (-2099931208472499048431911381912868691283047963/50000000000000000000000000000000000) (-4199862416944998096863822763825737312783353937/100000000000000000000000000000000000) (gammaPartial a 38) := by
    have h := rationalBound_add (l := (-2099931208472499048431911381912868691283047963/50000000000000000000000000000000000)) (u := (-4199862416944998096863822763825737312783353937/100000000000000000000000000000000000)) hs37 ht37 (by norm_num) (by norm_num)
    rw [show (38:ℕ)=37+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht38 : RationalBound (237453684106659664408570137791177408191534113/3125000000000000000000000000000000) (7598517891413109261074244409317677064053419507/100000000000000000000000000000000000) ((-(32:ℝ))^38/(Nat.factorial 38 : ℝ)/(a+38)) := by
    have h := rationalBound_div_shift_pos ha (k := 38) (c := (45671926166590716193865151022383844364247891968/15221961583785046583507420265234375)) (l := (237453684106659664408570137791177408191534113/3125000000000000000000000000000000)) (u := (7598517891413109261074244409317677064053419507/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs39 : RationalBound (339865547446811116421042164549193967956299569/10000000000000000000000000000000000) (339865547446811116421042164549193975127006557/10000000000000000000000000000000000) (gammaPartial a 39) := by
    have h := rationalBound_add (l := (339865547446811116421042164549193967956299569/10000000000000000000000000000000000)) (u := (339865547446811116421042164549193975127006557/10000000000000000000000000000000000)) hs38 ht38 (by norm_num) (by norm_num)
    rw [show (39:ℕ)=38+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht39 : RationalBound (-6080687672643240877756218942043675667241879459/100000000000000000000000000000000000) (-760085959080405109719527367755459458217497303/12500000000000000000000000000000000) ((-(32:ℝ))^39/(Nat.factorial 39 : ℝ)/(a+39)) := by
    have h := rationalBound_div_shift_neg ha (k := 39) (c := (-1461501637330902918203684832716283019655932542976/593656501767616816756789390344140625)) (l := (-6080687672643240877756218942043675667241879459/100000000000000000000000000000000000)) (u := (-760085959080405109719527367755459458217497303/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs40 : RationalBound (-2682032198175129713545797296551735987678883769/100000000000000000000000000000000000) (-1341016099087564856772898648275867957234956427/50000000000000000000000000000000000) (gammaPartial a 40) := by
    have h := rationalBound_add (l := (-2682032198175129713545797296551735987678883769/100000000000000000000000000000000000)) (u := (-1341016099087564856772898648275867957234956427/50000000000000000000000000000000000)) hs39 ht39 (by norm_num) (by norm_num)
    rw [show (40:ℕ)=39+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht40 : RationalBound (4747294220974802879091606444527450069328467461/100000000000000000000000000000000000) (2373647110487401439545803222263725035236381537/50000000000000000000000000000000000) ((-(32:ℝ))^40/(Nat.factorial 40 : ℝ)/(a+40)) := by
    have h := rationalBound_div_shift_pos ha (k := 40) (c := (5846006549323611672814739330865132078623730171904/2968282508838084083783946951720703125)) (l := (4747294220974802879091606444527450069328467461/100000000000000000000000000000000000)) (u := (2373647110487401439545803222263725035236381537/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs41 : RationalBound (516315505699918291386452286993928520412395923/25000000000000000000000000000000000) (103263101139983658277290457398785707800142511/5000000000000000000000000000000000) (gammaPartial a 41) := by
    have h := rationalBound_add (l := (516315505699918291386452286993928520412395923/25000000000000000000000000000000000)) (u := (103263101139983658277290457398785707800142511/5000000000000000000000000000000000)) hs40 ht40 (by norm_num) (by norm_num)
    rw [show (41:ℕ)=40+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht41 : RationalBound (-904499115858050298327312863799123330596387149/25000000000000000000000000000000000) (-723599292686440238661850291039298664306797391/20000000000000000000000000000000000) ((-(32:ℝ))^41/(Nat.factorial 41 : ℝ)/(a+41)) := by
    have h := rationalBound_div_shift_neg ha (k := 41) (c := (-187072209578355573530071658587684226515959365500928/121699582862361447435141825020548828125)) (l := (-904499115858050298327312863799123330596387149/25000000000000000000000000000000000)) (u := (-723599292686440238661850291039298664306797391/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs42 : RationalBound (-194091805079066003470430288402597405091995613/12500000000000000000000000000000000) (-310546888126505605552688461444155833106227347/20000000000000000000000000000000000) (gammaPartial a 42) := by
    have h := rationalBound_add (l := (-194091805079066003470430288402597405091995613/12500000000000000000000000000000000)) (u := (-310546888126505605552688461444155833106227347/20000000000000000000000000000000000)) hs41 ht41 (by norm_num) (by norm_num)
    rw [show (42:ℕ)=41+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht42 : RationalBound (2693179821177048179788179294514874621479567193/100000000000000000000000000000000000) (2693179821177048179788179294514874622098879671/100000000000000000000000000000000000) ((-(32:ℝ))^42/(Nat.factorial 42 : ℝ)/(a+42)) := by
    have h := rationalBound_div_shift_pos ha (k := 42) (c := (2993155353253689176481146537402947624255349848014848/2555691240109590396137978325431525390625)) (l := (2693179821177048179788179294514874621479567193/100000000000000000000000000000000000)) (u := (2693179821177048179788179294514874622098879671/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs43 : RationalBound (1140445380544520152024736987294095380743602289/100000000000000000000000000000000000) (142555672568065019003092123411761932070967867/12500000000000000000000000000000000) (gammaPartial a 43) := by
    have h := rationalBound_add (l := (1140445380544520152024736987294095380743602289/100000000000000000000000000000000000)) (u := (142555672568065019003092123411761932070967867/12500000000000000000000000000000000)) hs42 ht42 (by norm_num) (by norm_num)
    rw [show (43:ℕ)=42+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht43 : RationalBound (-979587239410481544674877476458567226262745807/50000000000000000000000000000000000) (-1959174478820963089349754952917134452085095139/100000000000000000000000000000000000) ((-(32:ℝ))^43/(Nat.factorial 43 : ℝ)/(a+43)) := by
    have h := rationalBound_div_shift_neg ha (k := 43) (c := (-95780971304118053647396689196894323976171195136475136/109894723324712387033933067993555591796875)) (l := (-979587239410481544674877476458567226262745807/50000000000000000000000000000000000)) (u := (-1959174478820963089349754952917134452085095139/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs44 : RationalBound (-32749163931057717493000718624921562871275573/4000000000000000000000000000000000) (-818729098276442937325017965623038995517352203/100000000000000000000000000000000000) (gammaPartial a 44) := by
    have h := rationalBound_add (l := (-32749163931057717493000718624921562871275573/4000000000000000000000000000000000)) (u := (-818729098276442937325017965623038995517352203/100000000000000000000000000000000000)) hs43 ht43 (by norm_num) (by norm_num)
    rw [show (44:ℕ)=43+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht44 : RationalBound (1393529469667932268922874376791209886942317873/100000000000000000000000000000000000) (278705893933586453784574875358241977449735653/20000000000000000000000000000000000) ((-(32:ℝ))^44/(Nat.factorial 44 : ℝ)/(a+44)) := by
    have h := rationalBound_div_shift_pos ha (k := 44) (c := (766247770432944429179173513575154591809369561091801088/1208841956571836257373263747929111509765625)) (l := (1393529469667932268922874376791209886942317873/100000000000000000000000000000000000)) (u := (278705893933586453784574875358241977449735653/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs45 : RationalBound (143700092847872332899464102792042703790107137/25000000000000000000000000000000000) (287400185695744665798928205584085445865663031/50000000000000000000000000000000000) (gammaPartial a 45) := by
    have h := rationalBound_add (l := (143700092847872332899464102792042703790107137/25000000000000000000000000000000000)) (u := (287400185695744665798928205584085445865663031/50000000000000000000000000000000000)) hs44 ht44 (by norm_num) (by norm_num)
    rw [show (45:ℕ)=44+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht45 : RationalBound (-38785492191911947923344688832750254896641171/4000000000000000000000000000000000) (-193927460959559739616723444163751274441489009/20000000000000000000000000000000000) ((-(32:ℝ))^45/(Nat.factorial 45 : ℝ)/(a+45)) := by
    have h := rationalBound_div_shift_neg ha (k := 45) (c := (-24519928653854221733733552434404946937899825954937634816/54397888045732631581796868656810017939453125)) (l := (-38785492191911947923344688832750254896641171/4000000000000000000000000000000000)) (u := (-193927460959559739616723444163751274441489009/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs46 : RationalBound (-394836933406309366485760809650585557255600727/100000000000000000000000000000000000) (-394836933406309366485760809650585480476118983/100000000000000000000000000000000000) (gammaPartial a 46) := by
    have h := rationalBound_add (l := (-394836933406309366485760809650585557255600727/100000000000000000000000000000000000)) (u := (-394836933406309366485760809650585480476118983/100000000000000000000000000000000000)) hs45 ht45 (by norm_num) (by norm_num)
    rw [show (46:ℕ)=45+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht46 : RationalBound (660325655967601253707518241908400400853201749/100000000000000000000000000000000000) (132065131193520250741503648381680080198451377/20000000000000000000000000000000000) ((-(32:ℝ))^46/(Nat.factorial 46 : ℝ)/(a+46)) := by
    have h := rationalBound_div_shift_pos ha (k := 46) (c := (392318858461667547739736838950479151006397215279002157056/1251151425051850526381327979106630412607421875)) (l := (660325655967601253707518241908400400853201749/100000000000000000000000000000000000)) (u := (132065131193520250741503648381680080198451377/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs47 : RationalBound (132744361280645943610878716128907421798800511/50000000000000000000000000000000000) (132744361280645943610878716128907460258068951/50000000000000000000000000000000000) (gammaPartial a 47) := by
    have h := rationalBound_add (l := (132744361280645943610878716128907421798800511/50000000000000000000000000000000000)) (u := (132744361280645943610878716128907460258068951/50000000000000000000000000000000000)) hs46 ht46 (by norm_num) (by norm_num)
    rw [show (47:ℕ)=46+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht47 : RationalBound (-55038887933671976098758466908490765992594439/12500000000000000000000000000000000) (-440311103469375808790067735267926127849944639/100000000000000000000000000000000000) ((-(32:ℝ))^47/(Nat.factorial 47 : ℝ)/(a+47)) := by
    have h := rationalBound_div_shift_neg ha (k := 47) (c := (-12554203470773361527671578846415332832204710888928069025792/58804116977436974739922415018011629392548828125)) (l := (-55038887933671976098758466908490765992594439/12500000000000000000000000000000000)) (u := (-440311103469375808790067735267926127849944639/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs48 : RationalBound (-17482238090808392156831030301011128434315449/10000000000000000000000000000000000) (-174822380908083921568310303010111207333806737/100000000000000000000000000000000000) (gammaPartial a 48) := by
    have h := rationalBound_add (l := (-17482238090808392156831030301011128434315449/10000000000000000000000000000000000)) (u := (-174822380908083921568310303010111207333806737/100000000000000000000000000000000000)) hs47 ht47 (by norm_num) (by norm_num)
    rw [show (48:ℕ)=47+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht48 : RationalBound (143804507419831644842064101823700586224327767/50000000000000000000000000000000000) (287609014839663289684128203647401172506774091/100000000000000000000000000000000000) ((-(32:ℝ))^48/(Nat.factorial 48 : ℝ)/(a+48)) := by
    have h := rationalBound_div_shift_pos ha (k := 48) (c := (25108406941546723055343157692830665664409421777856138051584/176412350932310924219767245054034888177646484375)) (l := (143804507419831644842064101823700586224327767/50000000000000000000000000000000000)) (u := (287609014839663289684128203647401172506774091/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs49 : RationalBound (28196658482894842028954475159322472026375261/25000000000000000000000000000000000) (56393316965789684057908950318644982586483677/50000000000000000000000000000000000) (gammaPartial a 49) := by
    have h := rationalBound_add (l := (28196658482894842028954475159322472026375261/25000000000000000000000000000000000)) (u := (56393316965789684057908950318644982586483677/50000000000000000000000000000000000)) hs48 ht48 (by norm_num) (by norm_num)
    rw [show (49:ℕ)=48+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht49 : RationalBound (-92052988077923014041688629909529313746902259/50000000000000000000000000000000000) (-184105976155846028083377259819058627457338217/100000000000000000000000000000000000) ((-(32:ℝ))^49/(Nat.factorial 49 : ℝ)/(a+49)) := by
    have h := rationalBound_div_shift_neg ha (k := 49) (c := (-803469022129495137770981046170581301261101496891396417650688/8644205195683235286768595007647709520704677734375)) (l := (-92052988077923014041688629909529313746902259/50000000000000000000000000000000000)) (u := (-184105976155846028083377259819058627457338217/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs50 : RationalBound (-35659671112133329983779679590884369694151737/50000000000000000000000000000000000) (-71319342224266659967559359181768662284370863/100000000000000000000000000000000000) (gammaPartial a 50) := by
    have h := rationalBound_add (l := (-35659671112133329983779679590884369694151737/50000000000000000000000000000000000)) (u := (-71319342224266659967559359181768662284370863/100000000000000000000000000000000000)) hs49 ht49 (by norm_num) (by norm_num)
    rw [show (50:ℕ)=49+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht50 : RationalBound (57769655330108724649315577290702700761790493/50000000000000000000000000000000000) (2888482766505436232465778864535135038650541/2500000000000000000000000000000000) ((-(32:ℝ))^50/(Nat.factorial 50 : ℝ)/(a+50)) := by
    have h := rationalBound_div_shift_pos ha (k := 50) (c := (12855504354071922204335696738729300820177623950262342682411008/216105129892080882169214875191192738017616943359375)) (l := (57769655330108724649315577290702700761790493/50000000000000000000000000000000000)) (u := (2888482766505436232465778864535135038650541/2500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs51 : RationalBound (5527496054493848666383974424954582766909689/12500000000000000000000000000000000) (44219968435950789331071795399636739261650777/100000000000000000000000000000000000) (gammaPartial a 51) := by
    have h := rationalBound_add (l := (5527496054493848666383974424954582766909689/12500000000000000000000000000000000)) (u := (44219968435950789331071795399636739261650777/100000000000000000000000000000000000)) hs50 ht50 (by norm_num) (by norm_num)
    rw [show (51:ℕ)=50+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht51 : RationalBound (-71114039413793474690602661488198050064094453/100000000000000000000000000000000000) (-14222807882758694938120532297639610010109093/20000000000000000000000000000000000) ((-(32:ℝ))^51/(Nat.factorial 51 : ℝ)/(a+51)) := by
    have h := rationalBound_div_shift_neg ha (k := 51) (c := (-411376139330301510538742295639337626245683966408394965837152256/11021361624496124990629958634750829638898464111328125)) (l := (-71114039413793474690602661488198050064094453/100000000000000000000000000000000000)) (u := (-14222807882758694938120532297639610010109093/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs52 : RationalBound (-26894070977842685359530866088561387928816941/100000000000000000000000000000000000) (-840439718057583917485339565267540962152959/3125000000000000000000000000000000) (gammaPartial a 52) := by
    have h := rationalBound_add (l := (-26894070977842685359530866088561387928816941/100000000000000000000000000000000000)) (u := (-840439718057583917485339565267540962152959/3125000000000000000000000000000000)) hs51 ht51 (by norm_num) (by norm_num)
    rw [show (52:ℕ)=51+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht52 : RationalBound (8588858115689492850036886924524152512488417/20000000000000000000000000000000000) (21472145289223732125092217311310381285235533/50000000000000000000000000000000000) ((-(32:ℝ))^52/(Nat.factorial 52 : ℝ)/(a+52)) := by
    have h := rationalBound_div_shift_pos ha (k := 52) (c := (3291009114642412084309938365114701009965471731267159726697218048/143277701118449624878189462251760785305680033447265625)) (l := (8588858115689492850036886924524152512488417/20000000000000000000000000000000000)) (u := (21472145289223732125092217311310381285235533/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs53 : RationalBound (2006277450075597361331696066757421829203143/12500000000000000000000000000000000) (8025109800302389445326784267029725890788189/50000000000000000000000000000000000) (gammaPartial a 53) := by
    have h := rationalBound_add (l := (2006277450075597361331696066757421829203143/12500000000000000000000000000000000)) (u := (8025109800302389445326784267029725890788189/50000000000000000000000000000000000)) hs52 ht52 (by norm_num) (by norm_num)
    rw [show (53:ℕ)=52+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht53 : RationalBound (-25452756683291480653623887122932786703064863/100000000000000000000000000000000000) (-25452756683291480653623887122932786698393483/100000000000000000000000000000000000) ((-(32:ℝ))^53/(Nat.factorial 53 : ℝ)/(a+53)) := by
    have h := rationalBound_div_shift_neg ha (k := 53) (c := (-105312291668557186697918027683670432318895095400549111254310977536/7593718159277830118544041499343321621201041772705078125)) (l := (-25452756683291480653623887122932786703064863/100000000000000000000000000000000000)) (u := (-25452756683291480653623887122932786698393483/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs54 : RationalBound (-9402537082686701762970318588873412069439719/100000000000000000000000000000000000) (-1880507416537340352594063717774666983363421/20000000000000000000000000000000000) (gammaPartial a 54) := by
    have h := rationalBound_add (l := (-9402537082686701762970318588873412069439719/100000000000000000000000000000000000)) (u := (-1880507416537340352594063717774666983363421/20000000000000000000000000000000000)) hs53 ht53 (by norm_num) (by norm_num)
    rw [show (54:ℕ)=53+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht54 : RationalBound (7405640817133688719126290860244780187252243/50000000000000000000000000000000000) (1481128163426737743825258172048956037717383/10000000000000000000000000000000000) ((-(32:ℝ))^54/(Nat.factorial 54 : ℝ)/(a+54)) := by
    have h := rationalBound_div_shift_pos ha (k := 54) (c := (1684996666696914987166688442938726917102321526408785780068975640576/205030390300501413200689120482269683772428127863037109375)) (l := (7405640817133688719126290860244780187252243/50000000000000000000000000000000000)) (u := (1481128163426737743825258172048956037717383/10000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs55 : RationalBound (5408744551580675675282263131616148305064767/100000000000000000000000000000000000) (216349782063227027011290525264649018414269/4000000000000000000000000000000000) (gammaPartial a 55) := by
    have h := rationalBound_add (l := (5408744551580675675282263131616148305064767/100000000000000000000000000000000000)) (u := (216349782063227027011290525264649018414269/4000000000000000000000000000000000)) hs54 ht54 (by norm_num) (by norm_num)
    rw [show (55:ℕ)=54+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht55 : RationalBound (-1692983028481912513959630597799036964044379/20000000000000000000000000000000000) (-8464915142409562569798152988995184818723323/100000000000000000000000000000000000) ((-(32:ℝ))^55/(Nat.factorial 55 : ℝ)/(a+55)) := by
    have h := rationalBound_div_shift_neg ha (k := 55) (c := (-53919893334301279589334030174039261347274288845081144962207220498432/11276671466527577726037901626524832607483547032467041015625)) (l := (-1692983028481912513959630597799036964044379/20000000000000000000000000000000000)) (u := (-8464915142409562569798152988995184818723323/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs56 : RationalBound (-382021323853610861814486232172379564394641/12500000000000000000000000000000000) (-1528085295414443447257944928689479679183299/50000000000000000000000000000000000) (gammaPartial a 56) := by
    have h := rationalBound_add (l := (-382021323853610861814486232172379564394641/12500000000000000000000000000000000)) (u := (-1528085295414443447257944928689479679183299/50000000000000000000000000000000000)) hs55 ht55 (by norm_num) (by norm_num)
    rw [show (56:ℕ)=55+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht56 : RationalBound (4752951387881575687524046686835235963339957/100000000000000000000000000000000000) (4752951387881575687524046686835235964166751/100000000000000000000000000000000000) ((-(32:ℝ))^56/(Nat.factorial 56 : ℝ)/(a+56)) := by
    have h := rationalBound_div_shift_pos ha (k := 56) (c := (215679573337205118357336120696157045389097155380324579848828881993728/78936700265693044082265311385673828252384829227269287109375)) (l := (4752951387881575687524046686835235963339957/100000000000000000000000000000000000)) (u := (4752951387881575687524046686835235964166751/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs57 : RationalBound (1696780797052688793008156829456199448182829/100000000000000000000000000000000000) (1696780797052688793008156829456276605800153/100000000000000000000000000000000000) (gammaPartial a 57) := by
    have h := rationalBound_add (l := (1696780797052688793008156829456199448182829/100000000000000000000000000000000000)) (u := (1696780797052688793008156829456276605800153/100000000000000000000000000000000000)) hs56 ht56 (by norm_num) (by norm_num)
    rw [show (57:ℕ)=56+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht57 : RationalBound (-1311350386096044215168564183658577249293899/50000000000000000000000000000000000) (-2622700772192088430337128367317154498139369/100000000000000000000000000000000000) ((-(32:ℝ))^57/(Nat.factorial 57 : ℝ)/(a+57)) := by
    have h := rationalBound_div_shift_neg ha (k := 57) (c := (-6901746346790563787434755862277025452451108972170386555162524223799296/4499391915144503512689122748983408210385935265954349365234375)) (l := (-1311350386096044215168564183658577249293899/50000000000000000000000000000000000)) (u := (-2622700772192088430337128367317154498139369/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs58 : RationalBound (-925919975139399637328971537860955050404969/100000000000000000000000000000000000) (-57869998446212477333060721116304868271201/6250000000000000000000000000000000) (gammaPartial a 58) := by
    have h := rationalBound_add (l := (-925919975139399637328971537860955050404969/100000000000000000000000000000000000)) (u := (-57869998446212477333060721116304868271201/6250000000000000000000000000000000)) hs57 ht57 (by norm_num) (by norm_num)
    rw [show (58:ℕ)=57+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht58 : RationalBound (1422682396380795924827978203580708343795549/100000000000000000000000000000000000) (142268239638079592482797820358070834403471/10000000000000000000000000000000000) ((-(32:ℝ))^58/(Nat.factorial 58 : ℝ)/(a+58)) := by
    have h := rationalBound_div_shift_pos ha (k := 58) (c := (110427941548649020598956093796432407239217743554726184882600387580788736/130482365539190601867984559720518838101192122712676131591796875)) (l := (1422682396380795924827978203580708343795549/100000000000000000000000000000000000)) (u := (142268239638079592482797820358070834403471/10000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs59 : RationalBound (24838121062069814374950333285987664669529/5000000000000000000000000000000000) (248381210620698143749503332859915225847747/50000000000000000000000000000000000) (gammaPartial a 59) := by
    have h := rationalBound_add (l := (24838121062069814374950333285987664669529/5000000000000000000000000000000000)) (u := (248381210620698143749503332859915225847747/50000000000000000000000000000000000)) hs58 ht58 (by norm_num) (by norm_num)
    rw [show (59:ℕ)=58+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht59 : RationalBound (-75886740502653468230293330447964142932199/10000000000000000000000000000000000) (-47429212814158417643933331529977589324783/6250000000000000000000000000000000) ((-(32:ℝ))^59/(Nat.factorial 59 : ℝ)/(a+59)) := by
    have h := rationalBound_div_shift_neg ha (k := 59) (c := (-3533694129556768659166595001485837031654967793751237916243212402585239552/7698459566812245510211089023510611447970335240047891763916015625)) (l := (-75886740502653468230293330447964142932199/10000000000000000000000000000000000)) (u := (-47429212814158417643933331529977589324783/6250000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs60 : RationalBound (-26210498378513839480392663875988813593141/10000000000000000000000000000000000) (-131052491892569197401963319379905488750517/50000000000000000000000000000000000) (gammaPartial a 60) := by
    have h := rationalBound_add (l := (-26210498378513839480392663875988813593141/10000000000000000000000000000000000)) (u := (-131052491892569197401963319379905488750517/50000000000000000000000000000000000)) hs59 ht59 (by norm_num) (by norm_num)
    rw [show (60:ℕ)=59+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht60 : RationalBound (398146885257174950895976630961747158394577/100000000000000000000000000000000000) (398146885257174950895976630961747158459331/100000000000000000000000000000000000) ((-(32:ℝ))^60/(Nat.factorial 60 : ℝ)/(a+60)) := by
    have h := rationalBound_div_shift_pos ha (k := 60) (c := (28269553036454149273332760011886696253239742350009903329945699220681916416/115476893502183682653166335352659171719555028600718376458740234375)) (l := (398146885257174950895976630961747158394577/100000000000000000000000000000000000)) (u := (398146885257174950895976630961747158459331/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs61 : RationalBound (136041901472036556092049992201859022463167/100000000000000000000000000000000000) (136041901472036556092049992201936180958297/100000000000000000000000000000000000) (gammaPartial a 61) := by
    have h := rationalBound_add (l := (136041901472036556092049992201859022463167/100000000000000000000000000000000000)) (u := (136041901472036556092049992201936180958297/100000000000000000000000000000000000)) hs60 ht60 (by norm_num) (by norm_num)
    rw [show (61:ℕ)=60+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht61 : RationalBound (-25690175062170863053868764077145634597861/12500000000000000000000000000000000) (-51380350124341726107737528154291269187499/25000000000000000000000000000000000) ((-(32:ℝ))^61/(Nat.factorial 61 : ℝ)/(a+61)) := by
    have h := rationalBound_div_shift_neg ha (k := 61) (c := (-904625697166532776746648320380374280103671755200316906558262375061821325312/7044090503633204641843146456512209474892856744643820963983154296875)) (l := (-25690175062170863053868764077145634597861/12500000000000000000000000000000000)) (u := (-51380350124341726107737528154291269187499/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs62 : RationalBound (-69479499025330348338900120415306054319721/100000000000000000000000000000000000) (-69479499025330348338900120415228895791699/100000000000000000000000000000000000) (gammaPartial a 62) := by
    have h := rationalBound_add (l := (-69479499025330348338900120415306054319721/100000000000000000000000000000000000)) (u := (-69479499025330348338900120415228895791699/100000000000000000000000000000000000)) hs61 ht61 (by norm_num) (by norm_num)
    rw [show (62:ℕ)=61+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht62 : RationalBound (20880945571667275872388949635414210628529/20000000000000000000000000000000000) (104404727858336379361944748177071053159091/100000000000000000000000000000000000) ((-(32:ℝ))^62/(Nat.factorial 62 : ℝ)/(a+62)) := by
    have h := rationalBound_div_shift_pos ha (k := 62) (c := (14474011154664524427946373126085988481658748083205070504932198000989141204992/218366805612629343897137540151878493721678559083958449883477783203125)) (l := (20880945571667275872388949635414210628529/20000000000000000000000000000000000)) (u := (104404727858336379361944748177071053159091/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs63 : RationalBound (8731307208251507755761156940441249705731/25000000000000000000000000000000000) (1091413401031438469470144617557567417731/3125000000000000000000000000000000) (gammaPartial a 63) := by
    have h := rationalBound_add (l := (8731307208251507755761156940441249705731/25000000000000000000000000000000000)) (u := (1091413401031438469470144617557567417731/3125000000000000000000000000000000)) hs62 ht62 (by norm_num) (by norm_num)
    rw [show (63:ℕ)=62+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht63 : RationalBound (-52208616495889975436217523754851234565931/100000000000000000000000000000000000) (-26104308247944987718108761877425617278917/50000000000000000000000000000000000) ((-(32:ℝ))^63/(Nat.factorial 63 : ℝ)/(a+63)) := by
    have h := rationalBound_div_shift_neg ha (k := 63) (c := (-463168356949264781694283940034751631413079938662562256157830336031652518559744/13757108753595648665519665029568345104465749222289382342659100341796875)) (l := (-52208616495889975436217523754851234565931/100000000000000000000000000000000000)) (u := (-26104308247944987718108761877425617278917/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs64 : RationalBound (-17283387662883944413172895993086235743007/100000000000000000000000000000000000) (-8641693831441972206586447996504538595221/50000000000000000000000000000000000) (gammaPartial a 64) := by
    have h := rationalBound_add (l := (-17283387662883944413172895993086235743007/100000000000000000000000000000000000)) (u := (-8641693831441972206586447996504538595221/50000000000000000000000000000000000)) hs63 ht63 (by norm_num) (by norm_num)
    rw [show (64:ℕ)=63+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  exact hs64

set_option maxHeartbeats 1800000 in
theorem qsiGammaPartialNu96 : RationalBound (400489297826954285331701441009/78125000000000000000000000000000) (64078287652312685653081875381443/12500000000000000000000000000000000)
    (gammaPartial (qsiHankelOrder (1/5)) 96) := by
  let a : ℝ := qsiHankelOrder (1/5)
  have ha : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) a := by
    have h := qsiHankelBenchmark_constants.1
    exact h
  have hs64 := qsiGammaPartialNu64
  have ht64 : RationalBound (12852843841353335958131798253525581720329/50000000000000000000000000000000000) (3213210960338333989532949563381395430573/12500000000000000000000000000000000) ((-(32:ℝ))^64/(Nat.factorial 64 : ℝ)/(a+64)) := by
    have h := rationalBound_div_shift_pos ha (k := 64) (c := (231584178474632390847141970017375815706539969331281128078915168015826259279872/13757108753595648665519665029568345104465749222289382342659100341796875)) (l := (12852843841353335958131798253525581720329/50000000000000000000000000000000000)) (u := (3213210960338333989532949563381395430573/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs65 : RationalBound (8422300019822727503090700513964927697651/100000000000000000000000000000000000) (4211150009911363751545350257021043127071/50000000000000000000000000000000000) (gammaPartial a 65) := by
    have h := rationalBound_add (l := (8422300019822727503090700513964927697651/100000000000000000000000000000000000)) (u := (4211150009911363751545350257021043127071/50000000000000000000000000000000000)) hs64 ht64 (by norm_num) (by norm_num)
    rw [show (65:ℕ)=64+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht65 : RationalBound (-498590682995972358860962312050179236329/4000000000000000000000000000000000) (-249295341497986179430481156025089618127/2000000000000000000000000000000000) ((-(32:ℝ))^65/(Nat.factorial 65 : ℝ)/(a+65)) := by
    have h := rationalBound_div_shift_neg ha (k := 65) (c := (-7410693711188236507108543040556026102609279018600996098525285376506440296955904/894212068983717163258778226921942431790273699448809852272841522216796875)) (l := (-498590682995972358860962312050179236329/4000000000000000000000000000000000)) (u := (-249295341497986179430481156025089618127/2000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs66 : RationalBound (-2021233527538290734216678643644776605287/50000000000000000000000000000000000) (-252654190942286341777084830450774665763/6250000000000000000000000000000000) (gammaPartial a 66) := by
    have h := rationalBound_add (l := (-2021233527538290734216678643644776605287/50000000000000000000000000000000000)) (u := (-252654190942286341777084830450774665763/6250000000000000000000000000000000)) hs65 ht65 (by norm_num) (by norm_num)
    rw [show (66:ℕ)=65+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht66 : RationalBound (5953971981305648591339179956688473257771/100000000000000000000000000000000000) (1190794396261129718267835991337694651731/20000000000000000000000000000000000) ((-(32:ℝ))^66/(Nat.factorial 66 : ℝ)/(a+66)) := by
    have h := rationalBound_div_shift_pos ha (k := 66) (c := (118571099379011784113736688648896417641748464297615937576404566024103044751294464/29508998276462666387539681488424100249079032081810725125003770233154296875)) (l := (5953971981305648591339179956688473257771/100000000000000000000000000000000000)) (u := (1190794396261129718267835991337694651731/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs67 : RationalBound (1911504926229067122905822669398920047197/100000000000000000000000000000000000) (1911504926229067122905822669476078606447/100000000000000000000000000000000000) (gammaPartial a 67) := by
    have h := rationalBound_add (l := (1911504926229067122905822669398920047197/100000000000000000000000000000000000)) (u := (1911504926229067122905822669476078606447/100000000000000000000000000000000000)) hs66 ht66 (by norm_num) (by norm_num)
    rw [show (67:ℕ)=66+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht67 : RationalBound (-560433259416554191916172864522158320349/20000000000000000000000000000000000) (-560433259416554191916172864522158320267/20000000000000000000000000000000000) ((-(32:ℝ))^67/(Nat.factorial 67 : ℝ)/(a+67)) := by
    have h := rationalBound_div_shift_neg ha (k := 67) (c := (-3794275180128377091639574036764685364535950857523710002444946112771297432041422848/1977102884522998647965158659724414716688295149481318583375252605621337890625)) (l := (-560433259416554191916172864522158320349/20000000000000000000000000000000000)) (u := (-560433259416554191916172864522158320267/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs68 : RationalBound (-222665342713425959168760413302967888637/25000000000000000000000000000000000) (-111332671356712979584380206641839124361/12500000000000000000000000000000000) (gammaPartial a 68) := by
    have h := rationalBound_add (l := (-222665342713425959168760413302967888637/25000000000000000000000000000000000)) (u := (-111332671356712979584380206641839124361/12500000000000000000000000000000000)) hs67 ht67 (by norm_num) (by norm_num)
    rw [show (68:ℕ)=67+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht68 : RationalBound (16246115213667453148006536788429932559/1250000000000000000000000000000000) (324922304273349062960130735768598651227/25000000000000000000000000000000000) ((-(32:ℝ))^68/(Nat.factorial 68 : ℝ)/(a+68)) := by
    have h := rationalBound_div_shift_pos ha (k := 68) (c := (30354201441027016733116592294117482916287606860189680019559568902170379456331382784/33610749036890977015407697215315050183701017541182415917379294295562744140625)) (l := (16246115213667453148006536788429932559/1250000000000000000000000000000000)) (u := (324922304273349062960130735768598651227/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs69 : RationalBound (102256961559923103791370322465630762543/25000000000000000000000000000000000) (20451392311984620758274064496984080501/5000000000000000000000000000000000) (gammaPartial a 69) := by
    have h := rationalBound_add (l := (102256961559923103791370322465630762543/25000000000000000000000000000000000)) (u := (20451392311984620758274064496984080501/5000000000000000000000000000000000)) hs68 ht68 (by norm_num) (by norm_num)
    rw [show (69:ℕ)=68+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht69 : RationalBound (-594203086917456610302839998345293071783/100000000000000000000000000000000000) (-297101543458728305151419999172646535849/50000000000000000000000000000000000) ((-(32:ℝ))^69/(Nat.factorial 69 : ℝ)/(a+69)) := by
    have h := rationalBound_div_shift_neg ha (k := 69) (c := (-971334446112864535459730953411759453321203419526069760625906204869452142602604249088/2319141683545477414063131107856738462675370210341586698299171306393829345703125)) (l := (-594203086917456610302839998345293071783/100000000000000000000000000000000000)) (u := (-297101543458728305151419999172646535849/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs70 : RationalBound (-185175240677764195137358708482770021611/100000000000000000000000000000000000) (-92587620338882097568679354202805730839/50000000000000000000000000000000000) (gammaPartial a 70) := by
    have h := rationalBound_add (l := (-185175240677764195137358708482770021611/100000000000000000000000000000000000)) (u := (-92587620338882097568679354202805730839/50000000000000000000000000000000000)) hs69 ht69 (by norm_num) (by norm_num)
    rw [show (70:ℕ)=69+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht70 : RationalBound (267835884453609949628358838947618468023/100000000000000000000000000000000000) (267835884453609949628358838947618468061/100000000000000000000000000000000000) ((-(32:ℝ))^70/(Nat.factorial 70 : ℝ)/(a+70)) := by
    have h := rationalBound_div_shift_pos ha (k := 70) (c := (15541351137805832567355695254588151253139254712417116170014499277911234281641667985408/81169958924091709492209588774985846193637957361955534440470995723784027099609375)) (l := (267835884453609949628358838947618468023/100000000000000000000000000000000000)) (u := (267835884453609949628358838947618468061/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs71 : RationalBound (20665160943961438622750032616212111603/25000000000000000000000000000000000) (82660643775845754491000130542007006383/100000000000000000000000000000000000) (gammaPartial a 71) := by
    have h := rationalBound_add (l := (20665160943961438622750032616212111603/25000000000000000000000000000000000)) (u := (82660643775845754491000130542007006383/100000000000000000000000000000000000)) hs70 ht70 (by norm_num) (by norm_num)
    rw [show (71:ℕ)=70+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht71 : RationalBound (-29762356485639118060999941275728336983/25000000000000000000000000000000000) (-59524712971278236121999882551456673957/50000000000000000000000000000000000) ((-(32:ℝ))^71/(Nat.factorial 71 : ℝ)/(a+71)) := by
    have h := rationalBound_div_shift_neg ha (k := 71) (c := (-497323236409786642155382248146820840100456150797347717440463976893159497012533375533056/5763067083610511373946880803023995079748294972698842945273440696388665924072265625)) (l := (-29762356485639118060999941275728336983/25000000000000000000000000000000000)) (u := (-59524712971278236121999882551456673957/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs72 : RationalBound (-454859777083883971912495432975811269/1250000000000000000000000000000000) (-36388782166710717752999634560906341531/100000000000000000000000000000000000) (gammaPartial a 72) := by
    have h := rationalBound_add (l := (-454859777083883971912495432975811269/1250000000000000000000000000000000)) (u := (-36388782166710717752999634560906341531/100000000000000000000000000000000000)) hs71 ht71 (by norm_num) (by norm_num)
    rw [show (72:ℕ)=71+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht72 : RationalBound (52190849183780956094027663873647908777/100000000000000000000000000000000000) (10438169836756191218805532774729581757/20000000000000000000000000000000000) ((-(32:ℝ))^72/(Nat.factorial 72 : ℝ)/(a+72)) := by
    have h := rationalBound_div_shift_pos ha (k := 72) (c := (1989292945639146568621528992587283360401824603189390869761855907572637988050133502132224/51867603752494602365521927227215955717734654754289586507460966267497993316650390625)) (l := (52190849183780956094027663873647908777/100000000000000000000000000000000000)) (u := (10438169836756191218805532774729581757/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs73 : RationalBound (15802067017070238341028029235583007257/100000000000000000000000000000000000) (7901033508535119170514014656370783627/50000000000000000000000000000000000) (gammaPartial a 73) := by
    have h := rationalBound_add (l := (15802067017070238341028029235583007257/100000000000000000000000000000000000)) (u := (7901033508535119170514014656370783627/50000000000000000000000000000000000)) hs72 ht72 (by norm_num) (by norm_num)
    rw [show (73:ℕ)=72+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht73 : RationalBound (-2821379447119300086612386596117103131/12500000000000000000000000000000000) (-5642758894238600173224773192234206261/25000000000000000000000000000000000) ((-(32:ℝ))^73/(Nat.factorial 73 : ℝ)/(a+73)) := by
    have h := rationalBound_div_shift_neg ha (k := 73) (c := (-63657374260452690195888927762793067532858387302060507832379389042324415617604272068231168/3786335073932105972683100687586764767394629797063139815044650537527353512115478515625)) (l := (-2821379447119300086612386596117103131/12500000000000000000000000000000000)) (u := (-5642758894238600173224773192234206261/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs74 : RationalBound (-6768968559884162351871063533353817791/100000000000000000000000000000000000) (-676896855988416235187106345619525779/10000000000000000000000000000000000) (gammaPartial a 74) := by
    have h := rationalBound_add (l := (-6768968559884162351871063533353817791/100000000000000000000000000000000000)) (u := (-676896855988416235187106345619525779/10000000000000000000000000000000000)) hs73 ht73 (by norm_num) (by norm_num)
    rw [show (74:ℕ)=73+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht74 : RationalBound (9631147425625586533756767675560087229/100000000000000000000000000000000000) (9631147425625586533756767675560087231/100000000000000000000000000000000000) ((-(32:ℝ))^74/(Nat.factorial 74 : ℝ)/(a+74)) := by
    have h := rationalBound_div_shift_pos ha (k := 74) (c := (1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698688/140094397735487920989274725440710296393601302491336173156652069888512079948272705078125)) (l := (9631147425625586533756767675560087229/100000000000000000000000000000000000)) (u := (9631147425625586533756767675560087231/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs75 : RationalBound (1431089432870712090942852071103134719/50000000000000000000000000000000000) (2862178865741424181885704219364829441/100000000000000000000000000000000000) (gammaPartial a 75) := by
    have h := rationalBound_add (l := (1431089432870712090942852071103134719/50000000000000000000000000000000000)) (u := (2862178865741424181885704219364829441/100000000000000000000000000000000000)) hs74 ht74 (by norm_num) (by norm_num)
    rw [show (75:ℕ)=74+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht75 : RationalBound (-253472747426744201970263521204406071/6250000000000000000000000000000000) (-811112791765581446304843267854099427/20000000000000000000000000000000000) ((-(32:ℝ))^75/(Nat.factorial 75 : ℝ)/(a+75)) := by
    have h := rationalBound_div_shift_neg ha (k := 75) (c := (-32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016/10507079830161594074195604408053272229520097686850212986748905241638405996120452880859375)) (l := (-253472747426744201970263521204406071/6250000000000000000000000000000000)) (u := (-811112791765581446304843267854099427/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs76 : RationalBound (-596692546543241524819256098532113849/50000000000000000000000000000000000) (-596692546543241524819256059952833847/50000000000000000000000000000000000) (gammaPartial a 76) := by
    have h := rationalBound_add (l := (-596692546543241524819256098532113849/50000000000000000000000000000000000)) (u := (-596692546543241524819256059952833847/50000000000000000000000000000000000)) hs75 ht75 (by norm_num) (by norm_num)
    rw [show (76:ℕ)=75+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht76 : RationalBound (337113688957672441280560407614148511/20000000000000000000000000000000000) (421392111197090551600700509517685639/25000000000000000000000000000000000) ((-(32:ℝ))^76/(Nat.factorial 76 : ℝ)/(a+76)) := by
    have h := rationalBound_div_shift_pos ha (k := 76) (c := (260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128/199634516773070287409716483753012172360881856050154046748229199591129713926288604736328125)) (l := (337113688957672441280560407614148511/20000000000000000000000000000000000)) (u := (421392111197090551600700509517685639/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs77 : RationalBound (492183351701879156764289841006514857/100000000000000000000000000000000000) (246091675850939578382144959082537431/50000000000000000000000000000000000) (gammaPartial a 77) := by
    have h := rationalBound_add (l := (492183351701879156764289841006514857/100000000000000000000000000000000000)) (u := (246091675850939578382144959082537431/50000000000000000000000000000000000)) hs76 ht76 (by norm_num) (by norm_num)
    rw [show (77:ℕ)=76+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht77 : RationalBound (-6915709386955193913103908107765731/1000000000000000000000000000000000) (-691570938695519391310390810776573099/100000000000000000000000000000000000) ((-(32:ℝ))^77/(Nat.factorial 77 : ℝ)/(a+77)) := by
    have h := rationalBound_div_shift_neg ha (k := 77) (c := (-8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096/15371857791526412130548169248981937271787902915861861599613648368516987972324222564697265625)) (l := (-6915709386955193913103908107765731/1000000000000000000000000000000000)) (u := (-691570938695519391310390810776573099/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs78 : RationalBound (-199387586993640234546100969770058243/100000000000000000000000000000000000) (-199387586993640234546100892611498237/100000000000000000000000000000000000) (gammaPartial a 78) := by
    have h := rationalBound_add (l := (-199387586993640234546100969770058243/100000000000000000000000000000000000)) (u := (-199387586993640234546100892611498237/100000000000000000000000000000000000)) hs77 ht77 (by norm_num) (by norm_num)
    rw [show (78:ℕ)=77+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht78 : RationalBound (280151986640073745808823452009369529/100000000000000000000000000000000000) (28015198664007374580882345200936953/10000000000000000000000000000000000) ((-(32:ℝ))^78/(Nat.factorial 78 : ℝ)/(a+78)) := by
    have h := rationalBound_div_shift_pos ha (k := 78) (c := (133499189745056880149688856635597007162669032647290798121690100488888732861290034376435130433536/599502453869530073091378600710295553599728213718612602384932286372162530920644680023193359375)) (l := (280151986640073745808823452009369529/100000000000000000000000000000000000)) (u := (28015198664007374580882345200936953/10000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs79 : RationalBound (40382199823216755631361241119655643/50000000000000000000000000000000000) (80764399646433511262722559397871293/100000000000000000000000000000000000) (gammaPartial a 79) := by
    have h := rationalBound_add (l := (40382199823216755631361241119655643/50000000000000000000000000000000000)) (u := (80764399646433511262722559397871293/100000000000000000000000000000000000)) hs78 ht78 (by norm_num) (by norm_num)
    rw [show (79:ℕ)=78+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht79 : RationalBound (-112069370586038056373435999413250071/100000000000000000000000000000000000) (-11206937058603805637343599941325007/10000000000000000000000000000000000) ((-(32:ℝ))^79/(Nat.factorial 79 : ℝ)/(a+79)) := by
    have h := rationalBound_div_shift_neg ha (k := 79) (c := (-4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924173873152/47360693855692875774218909456113348734378528883770395588409650623400839942730929721832275390625)) (l := (-112069370586038056373435999413250071/100000000000000000000000000000000000)) (u := (-11206937058603805637343599941325007/10000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs80 : RationalBound (-6260994187920909022142703434787757/20000000000000000000000000000000000) (-31304970939604545110713440015378777/100000000000000000000000000000000000) (gammaPartial a 80) := by
    have h := rationalBound_add (l := (-6260994187920909022142703434787757/20000000000000000000000000000000000)) (u := (-31304970939604545110713440015378777/100000000000000000000000000000000000)) hs79 ht79 (by norm_num) (by norm_num)
    rw [show (80:ℕ)=79+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht80 : RationalBound (44277624110295927049141377214785977/100000000000000000000000000000000000) (22138812055147963524570688607392989/50000000000000000000000000000000000) ((-(32:ℝ))^80/(Nat.factorial 80 : ℝ)/(a+80)) := by
    have h := rationalBound_div_shift_pos ha (k := 80) (c := (8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304/236803469278464378871094547280566743671892644418851977942048253117004199713654648609161376953125)) (l := (44277624110295927049141377214785977/100000000000000000000000000000000000)) (u := (22138812055147963524570688607392989/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs81 : RationalBound (1621581646336422742303482505105899/12500000000000000000000000000000000) (12972653170691381938427937199407201/100000000000000000000000000000000000) (gammaPartial a 81) := by
    have h := rationalBound_add (l := (1621581646336422742303482505105899/12500000000000000000000000000000000)) (u := (12972653170691381938427937199407201/100000000000000000000000000000000000)) hs80 ht80 (by norm_num) (by norm_num)
    rw [show (81:ℕ)=80+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht81 : RationalBound (-17280331256875080376377969713976489/100000000000000000000000000000000000) (-2160041407109385047047246214247061/12500000000000000000000000000000000) ((-(32:ℝ))^81/(Nat.factorial 81 : ℝ)/(a+81)) := by
    have h := rationalBound_div_shift_neg ha (k := 81) (c := (-273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881728/19181081011555614688558658329725906237423304197927010213305908502477340176806026537342071533203125)) (l := (-17280331256875080376377969713976489/100000000000000000000000000000000000)) (u := (-2160041407109385047047246214247061/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs82 : RationalBound (-4307678086183698437950109673129297/100000000000000000000000000000000000) (-4307678086183698437950032514569287/100000000000000000000000000000000000) (gammaPartial a 82) := by
    have h := rationalBound_add (l := (-4307678086183698437950109673129297/100000000000000000000000000000000000)) (u := (-4307678086183698437950032514569287/100000000000000000000000000000000000)) hs81 ht81 (by norm_num) (by norm_num)
    rw [show (82:ℕ)=81+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht82 : RationalBound (6662769944392683967143978658835011/100000000000000000000000000000000000) (1665692486098170991785994664708753/25000000000000000000000000000000000) ((-(32:ℝ))^82/(Nat.factorial 82 : ℝ)/(a+82)) := by
    have h := rationalBound_div_shift_pos ha (k := 82) (c := (4374501449566023848745004454235242730706338861786424872851541212819905998398751846447026354046107648/786424321473780202230904991518762155734355472115007418745542248601570947249047088031024932861328125)) (l := (6662769944392683967143978658835011/100000000000000000000000000000000000)) (u := (1665692486098170991785994664708753/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs83 : RationalBound (1177545929104492764596934492852857/50000000000000000000000000000000000) (94203674328359421167757845770629/4000000000000000000000000000000000) (gammaPartial a 83) := by
    have h := rationalBound_add (l := (1177545929104492764596934492852857/50000000000000000000000000000000000)) (u := (94203674328359421167757845770629/4000000000000000000000000000000000)) hs82 ht82 (by norm_num) (by norm_num)
    rw [show (83:ℕ)=82+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht83 : RationalBound (-1269187102930475823652921957896529/50000000000000000000000000000000000) (-2538374205860951647305843915793057/100000000000000000000000000000000000) ((-(32:ℝ))^83/(Nat.factorial 83 : ℝ)/(a+83)) := by
    have h := rationalBound_div_shift_neg ha (k := 83) (c := (-139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736/65273218682323756785165114296057258925951504185545615755880006633930388621670908306575069427490234375)) (l := (-1269187102930475823652921957896529/50000000000000000000000000000000000)) (u := (-2538374205860951647305843915793057/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs84 : RationalBound (-11455146728247882381998433130459/6250000000000000000000000000000000) (-45820586912991529527974442881833/25000000000000000000000000000000000) (gammaPartial a 84) := by
    have h := rationalBound_add (l := (-11455146728247882381998433130459/6250000000000000000000000000000000)) (u := (-45820586912991529527974442881833/25000000000000000000000000000000000)) hs83 ht83 (by norm_num) (by norm_num)
    rw [show (84:ℕ)=83+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht84 : RationalBound (191137597513773469019900958683831/20000000000000000000000000000000000) (238921996892216836274876198354789/25000000000000000000000000000000000) ((-(32:ℝ))^84/(Nat.factorial 84 : ℝ)/(a+84)) := by
    have h := rationalBound_div_shift_pos ha (k := 84) (c := (1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557888/1370737592328798892488467400217202437444981587896457930873480139312538161055089074438076457977294921875)) (l := (191137597513773469019900958683831/20000000000000000000000000000000000)) (u := (238921996892216836274876198354789/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs85 : RationalBound (772405639916901226987529863331811/100000000000000000000000000000000000) (48275352494806326686725438868239/6250000000000000000000000000000000) (gammaPartial a 85) := by
    have h := rationalBound_add (l := (772405639916901226987529863331811/100000000000000000000000000000000000)) (u := (48275352494806326686725438868239/6250000000000000000000000000000000)) hs84 ht84 (by norm_num) (by norm_num)
    rw [show (85:ℕ)=84+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht85 : RationalBound (-35562837104725024951901503505503/10000000000000000000000000000000000) (-355628371047250249519015035055029/100000000000000000000000000000000000) ((-(32:ℝ))^85/(Nat.factorial 85 : ℝ)/(a+85)) := by
    have h := rationalBound_div_shift_neg ha (k := 85) (c := (-35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852416/116512695347947905861519729018462207182823434971198924124245811841565743689682571327236498928070068359375)) (l := (-35562837104725024951901503505503/10000000000000000000000000000000000)) (u := (-355628371047250249519015035055029/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs86 : RationalBound (416777268869650977468514828276781/100000000000000000000000000000000000) (83355453773930195493718397367359/20000000000000000000000000000000000) (gammaPartial a 86) := by
    have h := rationalBound_add (l := (416777268869650977468514828276781/100000000000000000000000000000000000)) (u := (83355453773930195493718397367359/20000000000000000000000000000000000)) hs85 ht85 (by norm_num) (by norm_num)
    rw [show (86:ℕ)=85+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht86 : RationalBound (130814297528771976435261646368059/100000000000000000000000000000000000) (6540714876438598821763082318403/5000000000000000000000000000000000) ((-(32:ℝ))^86/(Nat.factorial 86 : ℝ)/(a+86)) := by
    have h := rationalBound_div_shift_pos ha (k := 86) (c := (573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638656/5010045899961759952045348347793874908861407703761553737342569909187326978656350567071169453907012939453125)) (l := (130814297528771976435261646368059/100000000000000000000000000000000000)) (u := (6540714876438598821763082318403/5000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs87 : RationalBound (13689789159960573847594411866121/2500000000000000000000000000000000) (109518313279684590780770726640971/20000000000000000000000000000000000) (gammaPartial a 87) := by
    have h := rationalBound_add (l := (13689789159960573847594411866121/2500000000000000000000000000000000)) (u := (109518313279684590780770726640971/20000000000000000000000000000000000)) hs86 ht86 (by norm_num) (by norm_num)
    rw [show (87:ℕ)=86+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht87 : RationalBound (-9514368452203745977716443089913/20000000000000000000000000000000000) (-11892960565254682472145553862391/25000000000000000000000000000000000) ((-(32:ℝ))^87/(Nat.factorial 87 : ℝ)/(a+87)) := by
    have h := rationalBound_div_shift_neg ha (k := 87) (c := (-18347988927920572092886567162416695526372519913346248989900710715095383008707878464560148424881005492436992/435873993296673115827945306258067117070942470227255175148803582099297447143102499335191742489910125732421875)) (l := (-9514368452203745977716443089913/20000000000000000000000000000000000)) (u := (-11892960565254682472145553862391/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs88 : RationalBound (20000788965496168960607770367811/4000000000000000000000000000000000) (500019724137404224015271417755291/100000000000000000000000000000000000) (gammaPartial a 88) := by
    have h := rationalBound_add (l := (20000788965496168960607770367811/4000000000000000000000000000000000)) (u := (500019724137404224015271417755291/100000000000000000000000000000000000)) hs87 ht87 (by norm_num) (by norm_num)
    rw [show (88:ℕ)=87+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht88 : RationalBound (1069096221483167195239489480443/6250000000000000000000000000000000) (17105539543730675123831831687089/100000000000000000000000000000000000) ((-(32:ℝ))^88/(Nat.factorial 88 : ℝ)/(a+88)) := by
    have h := rationalBound_div_shift_pos ha (k := 88) (c := (73391955711682288371546268649666782105490079653384995959602842860381532034831513858240593699524021969747968/4794613926263404274107398368838738287780367172499806926636839403092271918574127492687109167389011383056640625)) (l := (1069096221483167195239489480443/6250000000000000000000000000000000)) (u := (17105539543730675123831831687089/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs89 : RationalBound (517125263681134899139026090882363/100000000000000000000000000000000000) (25856263184056744956955162472119/5000000000000000000000000000000000) (gammaPartial a 89) := by
    have h := rationalBound_add (l := (517125263681134899139026090882363/100000000000000000000000000000000000)) (u := (25856263184056744956955162472119/5000000000000000000000000000000000)) hs88 ht88 (by norm_num) (by norm_num)
    rw [show (89:ℕ)=88+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht89 : RationalBound (-760292138473991467239300543639/12500000000000000000000000000000000) (-6082337107791931737914404349111/100000000000000000000000000000000000) ((-(32:ℝ))^89/(Nat.factorial 89 : ℝ)/(a+89)) := by
    have h := rationalBound_div_shift_neg ha (k := 89) (c := (-2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934976/426720639437442980395558454826647707612452678352482816470678706875212200753097346849152715897622013092041015625)) (l := (-760292138473991467239300543639/12500000000000000000000000000000000)) (u := (-6082337107791931737914404349111/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs90 : RationalBound (511042926573342967401111686533251/100000000000000000000000000000000000) (511042926573342967401188845093269/100000000000000000000000000000000000) (gammaPartial a 90) := by
    have h := rationalBound_add (l := (511042926573342967401111686533251/100000000000000000000000000000000000)) (u := (511042926573342967401188845093269/100000000000000000000000000000000000)) hs89 ht89 (by norm_num) (by norm_num)
    rw [show (90:ℕ)=89+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht90 : RationalBound (427794044219211266749258521309/20000000000000000000000000000000000) (1069485110548028166873146303273/50000000000000000000000000000000000) ((-(32:ℝ))^90/(Nat.factorial 90 : ℝ)/(a+90)) := by
    have h := rationalBound_div_shift_pos ha (k := 90) (c := (37576681324381331646231689548629392438010920782533117931316655544515344401833735095419183974156299248510959616/19202428774684934117800130467199146842560370525861726741180541809384549033889380608211872215392990589141845703125)) (l := (427794044219211266749258521309/20000000000000000000000000000000000)) (u := (1069485110548028166873146303273/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs91 : RationalBound (128295474198609755933714494784949/25000000000000000000000000000000000) (102636379358887804746987027539963/20000000000000000000000000000000000) (gammaPartial a 91) := by
    have h := rationalBound_add (l := (128295474198609755933714494784949/25000000000000000000000000000000000)) (u := (102636379358887804746987027539963/20000000000000000000000000000000000)) hs90 ht90 (by norm_num) (by norm_num)
    rw [show (91:ℕ)=90+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht91 : RationalBound (-14880653152239875956885656817/2000000000000000000000000000000000) (-744032657611993797844282840849/100000000000000000000000000000000000) ((-(32:ℝ))^91/(Nat.factorial 91 : ℝ)/(a+91)) := by
    have h := rationalBound_div_shift_neg ha (k := 91) (c := (-1202453802380202612679414065556140558016349465041059773802132977424491020858679523053413887173001575952350707712/1747421018496329004719811872515122362672993717853417133447429304653993962083933635347280371600762143611907958984375)) (l := (-14880653152239875956885656817/2000000000000000000000000000000000)) (u := (-744032657611993797844282840849/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs92 : RationalBound (256218932068413514968506848149473/50000000000000000000000000000000000) (256218932068413514968545427429483/50000000000000000000000000000000000) (gammaPartial a 92) := by
    have h := rationalBound_add (l := (256218932068413514968506848149473/50000000000000000000000000000000000)) (u := (256218932068413514968545427429483/50000000000000000000000000000000000)) hs91 ht91 (by norm_num) (by norm_num)
    rw [show (92:ℕ)=91+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht92 : RationalBound (10241028856489756905068766301/4000000000000000000000000000000000) (128012860706121961313359578763/50000000000000000000000000000000000) ((-(32:ℝ))^92/(Nat.factorial 92 : ℝ)/(a+92)) := by
    have h := rationalBound_div_shift_pos ha (k := 92) (c := (9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661696/40190683425415567108555673067847814341478855510628594069290874007041861127930473612987448546817529303073883056640625)) (l := (10241028856489756905068766301/4000000000000000000000000000000000)) (u := (128012860706121961313359578763/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs93 : RationalBound (512693889858239273859640415456471/100000000000000000000000000000000000) (128173472464559818464929393504123/25000000000000000000000000000000000) (gammaPartial a 93) := by
    have h := rationalBound_add (l := (512693889858239273859640415456471/100000000000000000000000000000000000)) (u := (128173472464559818464929393504123/25000000000000000000000000000000000)) hs92 ht92 (by norm_num) (by norm_num)
    rw [show (93:ℕ)=92+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht93 : RationalBound (-17432503775689105467010223159/20000000000000000000000000000000000) (-43581259439222763667525557897/50000000000000000000000000000000000) ((-(32:ℝ))^93/(Nat.factorial 93 : ℝ)/(a+93)) := by
    have h := rationalBound_div_shift_neg ha (k := 93) (c := (-307828173409331868845930000782371982852185463050511302093346042220669701339821957901673955116288403443801781174272/3737733558563647741095677595309846733757533562488459248444051282654893084897534046007832714854030225185871124267578125)) (l := (-17432503775689105467010223159/20000000000000000000000000000000000)) (u := (-43581259439222763667525557897/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs94 : RationalBound (128151681834840207083076341085169/25000000000000000000000000000000000) (256303363669680414166191261450349/50000000000000000000000000000000000) (gammaPartial a 94) := by
    have h := rationalBound_add (l := (128151681834840207083076341085169/25000000000000000000000000000000000)) (u := (256303363669680414166191261450349/50000000000000000000000000000000000)) hs93 ht93 (by norm_num) (by norm_num)
    rw [show (94:ℕ)=93+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht94 : RationalBound (14680799034759169577927093453/50000000000000000000000000000000000) (29361598069518339155854186907/100000000000000000000000000000000000) ((-(32:ℝ))^94/(Nat.factorial 94 : ℝ)/(a+94)) := by
    have h := rationalBound_div_shift_pos ha (k := 94) (c := (4925250774549309901534880012517951725634967408808180833493536675530715221437151326426783281860614455100828498788352/175673477252491443831496846979562796486604077436957584676870410284779974990184100162368137598139420583735942840576171875)) (l := (14680799034759169577927093453/50000000000000000000000000000000000)) (u := (29361598069518339155854186907/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs95 : RationalBound (256318044468715173335730609263791/50000000000000000000000000000000000) (102527217787486069334307675417521/20000000000000000000000000000000000) (gammaPartial a 95) := by
    have h := rationalBound_add (l := (256318044468715173335730609263791/50000000000000000000000000000000000)) (u := (102527217787486069334307675417521/20000000000000000000000000000000000)) hs94 ht94 (by norm_num) (by norm_num)
    rw [show (95:ℕ)=94+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht95 : RationalBound (-4893859464430723441687018031/50000000000000000000000000000000000) (-9787718928861446883374036061/100000000000000000000000000000000000) ((-(32:ℝ))^95/(Nat.factorial 95 : ℝ)/(a+95)) := by
    have h := rationalBound_div_shift_neg ha (k := 95) (c := (-157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227264/16688980338986687163992200463058465666227387356510970544302688977054097624067489515424973071823244955454914569854736328125)) (l := (-4893859464430723441687018031/50000000000000000000000000000000000)) (u := (-9787718928861446883374036061/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs96 : RationalBound (400489297826954285331701441009/78125000000000000000000000000000) (64078287652312685653081875381443/12500000000000000000000000000000000) (gammaPartial a 96) := by
    have h := rationalBound_add (l := (400489297826954285331701441009/78125000000000000000000000000000)) (u := (64078287652312685653081875381443/12500000000000000000000000000000000)) hs95 ht95 (by norm_num) (by norm_num)
    rw [show (96:ℕ)=95+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  exact hs96

set_option maxHeartbeats 1800000 in
theorem qsiGammaPartialNu128 : RationalBound (512628733934961498469182655120193/100000000000000000000000000000000000) (512628733934961498469259813680249/100000000000000000000000000000000000)
    (gammaPartial (qsiHankelOrder (1/5)) 128) := by
  let a : ℝ := qsiHankelOrder (1/5)
  have ha : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) a := by
    have h := qsiHankelBenchmark_constants.1
    exact h
  have hs96 := qsiGammaPartialNu96
  have ht96 : RationalBound (3229106092159368376827661821/100000000000000000000000000000000000) (1614553046079684188413830911/50000000000000000000000000000000000) ((-(32:ℝ))^96/(Nat.factorial 96 : ℝ)/(a+96)) := by
    have h := rationalBound_div_shift_pos ha (k := 96) (c := (157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227264/50066941016960061491976601389175396998682162069532911632908066931162292872202468546274919215469734866364743709564208984375)) (l := (3229106092159368376827661821/100000000000000000000000000000000000)) (u := (1614553046079684188413830911/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs97 : RationalBound (512629530324593644592954672153341/100000000000000000000000000000000000) (256314765162296822296515915356683/50000000000000000000000000000000000) (gammaPartial a 97) := by
    have h := rationalBound_add (l := (512629530324593644592954672153341/100000000000000000000000000000000000)) (u := (256314765162296822296515915356683/50000000000000000000000000000000000)) hs96 ht96 (by norm_num) (by norm_num)
    rw [show (97:ℕ)=96+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht97 : RationalBound (-26361392421300423221173979/2500000000000000000000000000000000) (-1054455696852016928846959159/100000000000000000000000000000000000) ((-(32:ℝ))^97/(Nat.factorial 97 : ℝ)/(a+97)) := by
    have h := rationalBound_div_shift_neg ha (k := 97) (c := (-5043456793138493339171717132818382567050206626619577173497381555743452386751642958261026080625269202023248382759272448/4856493278645125964721730334750013508872169720744692428392082492322742408603639448988667163900564282037380139827728271484375)) (l := (-26361392421300423221173979/2500000000000000000000000000000000)) (u := (-1054455696852016928846959159/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs98 : RationalBound (512628475868896792576025825194181/100000000000000000000000000000000000) (512628475868896792576102983754207/100000000000000000000000000000000000) (gammaPartial a 98) := by
    have h := rationalBound_add (l := (512628475868896792576025825194181/100000000000000000000000000000000000)) (u := (512628475868896792576102983754207/100000000000000000000000000000000000)) hs97 ht97 (by norm_num) (by norm_num)
    rw [show (98:ℕ)=97+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht98 : RationalBound (85212793917811543606252383/25000000000000000000000000000000000) (340851175671246174425009533/100000000000000000000000000000000000) ((-(32:ℝ))^98/(Nat.factorial 98 : ℝ)/(a+98)) := by
    have h := rationalBound_div_shift_pos ha (k := 98) (c := (80695308690215893426747474125094121072803306025913234775958104891895238188026287332176417290004307232371974124148359168/237968170653611172271364786402750661934736316316489928991212042123814378021578333000444691031127649819831626851558685302734375)) (l := (85212793917811543606252383/25000000000000000000000000000000000)) (u := (340851175671246174425009533/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs99 : RationalBound (512628816720072463822200250203713/100000000000000000000000000000000000) (25631440836003623191113870438187/5000000000000000000000000000000000) (gammaPartial a 99) := by
    have h := rationalBound_add (l := (512628816720072463822200250203713/100000000000000000000000000000000000)) (u := (25631440836003623191113870438187/5000000000000000000000000000000000)) hs98 ht98 (by norm_num) (by norm_num)
    rw [show (99:ℕ)=98+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht99 : RationalBound (-109077711401706388414184053/100000000000000000000000000000000000) (-27269427850426597103546013/25000000000000000000000000000000000) ((-(32:ℝ))^99/(Nat.factorial 99 : ℝ)/(a+99)) := by
    have h := rationalBound_div_shift_neg ha (k := 99) (c := (-2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493376/23558848894707506054865113853872315531538895315332502970129992170257623424136254967044024412081637332163331058304309844970703125)) (l := (-109077711401706388414184053/100000000000000000000000000000000000)) (u := (-27269427850426597103546013/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs100 : RationalBound (25631435382118053105790591800983/5000000000000000000000000000000000) (64078588455295132764486124322461/12500000000000000000000000000000000) (gammaPartial a 100) := by
    have h := rationalBound_add (l := (25631435382118053105790591800983/5000000000000000000000000000000000)) (u := (64078588455295132764486124322461/12500000000000000000000000000000000)) hs99 ht99 (by norm_num) (by norm_num)
    rw [show (100:ℕ)=99+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht100 : RationalBound (34560931943890648398342489/100000000000000000000000000000000000) (3456093194389064839834249/10000000000000000000000000000000000) ((-(32:ℝ))^100/(Nat.factorial 100 : ℝ)/(a+100)) := by
    have h := rationalBound_div_shift_pos ha (k := 100) (c := (20657999024695268717247353376024094994637646342633788102645274852325180976134729557037162826241102651487225375781979947008/588971222367687651371627846346807888288472382883312574253249804256440585603406374176100610302040933304083276457607746124267578125)) (l := (34560931943890648398342489/100000000000000000000000000000000000)) (u := (3456093194389064839834249/10000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs101 : RationalBound (512628742203293006006460234362149/100000000000000000000000000000000000) (256314371101646503003268696461089/50000000000000000000000000000000000) (gammaPartial a 101) := by
    have h := rationalBound_add (l := (512628742203293006006460234362149/100000000000000000000000000000000000)) (u := (256314371101646503003268696461089/50000000000000000000000000000000000)) hs100 ht100 (by norm_num) (by norm_num)
    rw [show (101:ℕ)=100+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht101 : RationalBound (-5421577513950273257675297/50000000000000000000000000000000000) (-10843155027900546515350593/100000000000000000000000000000000000) ((-(32:ℝ))^101/(Nat.factorial 101 : ℝ)/(a+101)) := by
    have h := rationalBound_div_shift_neg ha (k := 101) (c := (-661055968790248598951915308032771039828404682964281219284648795274405791236311345825189210439715284847591212025023358304256/59486093459136452788534412481027596717135710671214569999578230229900499145944043791786161640506134263712410922218382358551025390625)) (l := (-5421577513950273257675297/50000000000000000000000000000000000)) (u := (-10843155027900546515350593/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs102 : RationalBound (102525746272027595621182743802311/20000000000000000000000000000000000) (102525746272027595621198175514317/20000000000000000000000000000000000) (gammaPartial a 102) := by
    have h := rationalBound_add (l := (102525746272027595621182743802311/20000000000000000000000000000000000)) (u := (102525746272027595621198175514317/20000000000000000000000000000000000)) hs101 ht101 (by norm_num) (by norm_num)
    rw [show (102:ℕ)=101+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht102 : RationalBound (3368902489875090093986693/100000000000000000000000000000000000) (1684451244937545046993347/50000000000000000000000000000000000) ((-(32:ℝ))^102/(Nat.factorial 102 : ℝ)/(a+102)) := by
    have h := rationalBound_div_shift_pos ha (k := 102) (c := (10576895500643977583230644928524336637254474927428499508554380724390492659780981533203027367035444557561459392400373732868096/3033790766415959092215255036532407432573921244231943069978489741724925456443146233381094243665812847449332957033137500286102294921875)) (l := (3368902489875090093986693/100000000000000000000000000000000000)) (u := (1684451244937545046993347/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs103 : RationalBound (64078591841130058497625476624781/12500000000000000000000000000000000) (512628734729040467981080971558279/100000000000000000000000000000000000) (gammaPartial a 103) := by
    have h := rationalBound_add (l := (64078591841130058497625476624781/12500000000000000000000000000000000)) (u := (512628734729040467981080971558279/100000000000000000000000000000000000)) hs102 ht102 (by norm_num) (by norm_num)
    rw [show (103:ℕ)=102+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht103 : RationalBound (-1036632250476499870517617/100000000000000000000000000000000000) (-64789515654781241907351/6250000000000000000000000000000000) ((-(32:ℝ))^103/(Nat.factorial 103 : ℝ)/(a+103)) := by
    have h := rationalBound_div_shift_neg ha (k := 103) (c := (-338460656020607282663380637712778772392143197677711984273740183180495765112991409062496875745134225841966700556811959451779072/312480448940843786498171268762837965555113888155890136207784443397667322013644062038252707097578723287281294574413162529468536376953125)) (l := (-1036632250476499870517617/100000000000000000000000000000000000)) (u := (-64789515654781241907351/6250000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs104 : RationalBound (512628733692408217504503942480631/100000000000000000000000000000000000) (512628733692408217504581101040663/100000000000000000000000000000000000) (gammaPartial a 104) := by
    have h := rationalBound_add (l := (512628733692408217504503942480631/100000000000000000000000000000000000)) (u := (512628733692408217504581101040663/100000000000000000000000000000000000)) hs103 ht103 (by norm_num) (by norm_num)
    rw [show (104:ℕ)=103+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht104 : RationalBound (31594003225257438490437/10000000000000000000000000000000000) (315940032252574384904371/100000000000000000000000000000000000) ((-(32:ℝ))^104/(Nat.factorial 104 : ℝ)/(a+104)) := by
    have h := rationalBound_div_shift_pos ha (k := 104) (c := (1353842624082429130653522550851115089568572790710847937094960732721983060451965636249987502980536903367866802227247837807116288/4062245836230969224476226493916893552216480546026571770701197764169675186177372806497285192268523402734656829467371112883090972900390625)) (l := (31594003225257438490437/10000000000000000000000000000000000)) (u := (315940032252574384904371/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs105 : RationalBound (512628734008348249757078327385001/100000000000000000000000000000000000) (256314367004174124878577742972517/50000000000000000000000000000000000) (gammaPartial a 105) := by
    have h := rationalBound_add (l := (512628734008348249757078327385001/100000000000000000000000000000000000)) (u := (256314367004174124878577742972517/50000000000000000000000000000000000)) hs104 ht104 (by norm_num) (by norm_num)
    rw [show (105:ℕ)=104+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht105 : RationalBound (-95382273848501566170749/100000000000000000000000000000000000) (-23845568462125391542687/25000000000000000000000000000000000) ((-(32:ℝ))^105/(Nat.factorial 105 : ℝ)/(a+105)) := by
    have h := rationalBound_div_shift_neg ha (k := 105) (c := (-43322963970637732180912721627235682866194329302747133987038743447103457934462900359999600095377180907771737671271930809827721216/426535812804251768570003781861273822982730457332790035923625765237815894548624144682214945188194957287138967094073966852724552154541015625)) (l := (-95382273848501566170749/100000000000000000000000000000000000)) (u := (-23845568462125391542687/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs106 : RationalBound (128157183478241493977144190303563/25000000000000000000000000000000000) (256314366956482987954326959887143/50000000000000000000000000000000000) (gammaPartial a 106) := by
    have h := rationalBound_add (l := (128157183478241493977144190303563/25000000000000000000000000000000000)) (u := (256314366956482987954326959887143/50000000000000000000000000000000000)) hs105 ht105 (by norm_num) (by norm_num)
    rw [show (106:ℕ)=105+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht106 : RationalBound (28526758135949192004287/100000000000000000000000000000000000) (445730595874206125067/1562500000000000000000000000000000) ((-(32:ℝ))^106/(Nat.factorial 106 : ℝ)/(a+106)) := by
    have h := rationalBound_div_shift_pos ha (k := 106) (c := (693167423530203714894603546035770925859109268843954143792619895153655326951406405759993601526034894524347802740350892957243539456/22606398078625343734210200438647512618084714238637871903952165557604242411077079668157392094974332736218365255985920243194401264190673828125)) (l := (28526758135949192004287/100000000000000000000000000000000000)) (u := (445730595874206125067/1562500000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs107 : RationalBound (512628733941492734044525953218539/100000000000000000000000000000000000) (256314366970746367022301555889287/50000000000000000000000000000000000) (gammaPartial a 107) := by
    have h := rationalBound_add (l := (512628733941492734044525953218539/100000000000000000000000000000000000)) (u := (256314366970746367022301555889287/50000000000000000000000000000000000)) hs106 ht106 (by norm_num) (by norm_num)
    rw [show (107:ℕ)=106+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht107 : RationalBound (-8452727102092481569441/100000000000000000000000000000000000) (-52829544388078009809/625000000000000000000000000000000) ((-(32:ℝ))^107/(Nat.factorial 107 : ℝ)/(a+107)) := by
    have h := rationalBound_div_shift_neg ha (k := 107) (c := (-22181357552966518876627313473144669627491496603006532601363836644916970462445004984319795248833116624779129687691228574631793262592/2418884594412911779560491446935283850135064423534252293722881714663653937985247524492840954162253602775365082390493466021800935268402099609375)) (l := (-8452727102092481569441/100000000000000000000000000000000000)) (u := (-52829544388078009809/625000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs108 : RationalBound (256314366966520003471216735824549/50000000000000000000000000000000000) (256314366966520003471255315104567/50000000000000000000000000000000000) (gammaPartial a 108) := by
    have h := rationalBound_add (l := (256314366966520003471216735824549/50000000000000000000000000000000000)) (u := (256314366966520003471255315104567/50000000000000000000000000000000000)) hs107 ht107 (by norm_num) (by norm_num)
    rw [show (108:ℕ)=107+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht108 : RationalBound (31020458534875608337/1250000000000000000000000000000000) (2481636682790048666961/100000000000000000000000000000000000) ((-(32:ℝ))^108/(Nat.factorial 108 : ℝ)/(a+108)) := by
    have h := rationalBound_div_shift_pos ha (k := 108) (c := (177450860423732151013018507785157357019931972824052260810910693159335763699560039874558361990664932998233037501529828597054346100736/65309884049148618048133269067252663953646739435424811930517806295918656325601683161306705762380847274934857224543323582588625252246856689453125)) (l := (31020458534875608337/1250000000000000000000000000000000)) (u := (2481636682790048666961/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs109 : RationalBound (256314366967760821812611760158029/50000000000000000000000000000000000) (102525746787104328725060135775219/20000000000000000000000000000000000) (gammaPartial a 109) := by
    have h := rationalBound_add (l := (256314366967760821812611760158029/50000000000000000000000000000000000)) (u := (102525746787104328725060135775219/20000000000000000000000000000000000)) hs108 ht108 (by norm_num) (by norm_num)
    rw [show (109:ℕ)=108+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht109 : RationalBound (-90244980179463369743/12500000000000000000000000000000000) (-721959841435706957943/100000000000000000000000000000000000) ((-(32:ℝ))^109/(Nat.factorial 109 : ℝ)/(a+109)) := by
    have h := rationalBound_div_shift_neg ha (k := 109) (c := (-5678427533559428832416592249125035424637823130369672345949142181098744438385921275985867583701277855943457200048954515105739075223552/7118777361357199367246526328330540370947494598461304500426440886255133539490583464582430928099512352967899437475222270502160152494907379150390625)) (l := (-90244980179463369743/12500000000000000000000000000000000)) (u := (-721959841435706957943/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs110 : RationalBound (256314366967399841891893906679057/50000000000000000000000000000000000) (64078591741849960472983121489769/12500000000000000000000000000000000) (gammaPartial a 110) := by
    have h := rationalBound_add (l := (256314366967399841891893906679057/50000000000000000000000000000000000)) (u := (64078591741849960472983121489769/12500000000000000000000000000000000)) hs109 ht109 (by norm_num) (by norm_num)
    rw [show (110:ℕ)=109+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht110 : RationalBound (52035206358294965231/25000000000000000000000000000000000) (8325633017327194437/4000000000000000000000000000000000) ((-(32:ℝ))^110/(Nat.factorial 110 : ℝ)/(a+110)) := by
    have h := rationalBound_div_shift_pos ha (k := 110) (c := (90854840536950861318665475986000566794205170085914757535186274897579911014174740415773881339220445695095315200783272241691825203576832/391532754874645965198558948058179720402112202915371747523454248744032344671982090552033701045473179413234469061137224877618808387219905853271484375)) (l := (52035206358294965231/25000000000000000000000000000000000)) (u := (8325633017327194437/4000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs111 : RationalBound (256314366967503912304610496609519/50000000000000000000000000000000000) (512628733935007824609298151779077/100000000000000000000000000000000000) (gammaPartial a 111) := by
    have h := rationalBound_add (l := (256314366967503912304610496609519/50000000000000000000000000000000000)) (u := (512628733935007824609298151779077/100000000000000000000000000000000000)) hs110 ht110 (by norm_num) (by norm_num)
    rw [show (111:ℕ)=110+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht111 : RationalBound (-743389061179050397/1250000000000000000000000000000000) (-59471124894324031759/100000000000000000000000000000000000) ((-(32:ℝ))^111/(Nat.factorial 111 : ℝ)/(a+111)) := by
    have h := rationalBound_div_shift_neg ha (k := 111) (c := (-2907354897182427562197295231552018137414565442749272241125960796722557152453591693304764202855054262243050086425064711734138406514458624/43460135791085702137040043234457948964634454523606263975103421610587590258590012051275740816047522914869026065786231961415687730981409549713134765625)) (l := (-743389061179050397/1250000000000000000000000000000000)) (u := (-59471124894324031759/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs112 : RationalBound (256314366967474176742163334593639/50000000000000000000000000000000000) (256314366967474176742201913873659/50000000000000000000000000000000000) (gammaPartial a 112) := by
    have h := rationalBound_add (l := (256314366967474176742163334593639/50000000000000000000000000000000000)) (u := (256314366967474176742201913873659/50000000000000000000000000000000000)) hs111 ht111 (by norm_num) (by norm_num)
    rw [show (112:ℕ)=111+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht112 : RationalBound (1052626578370813333/6250000000000000000000000000000000) (16842025253933013329/100000000000000000000000000000000000) ((-(32:ℝ))^112/(Nat.factorial 112 : ℝ)/(a+112)) := by
    have h := rationalBound_div_shift_pos ha (k := 112) (c := (5814709794364855124394590463104036274829130885498544482251921593445114304907183386609528405710108524486100172850129423468276813028917248/304220950537599914959280302641205642752441181665243847825723951274113131810130084358930185712332660404083182460503623729909814116869866847991943359375)) (l := (1052626578370813333/6250000000000000000000000000000000)) (u := (16842025253933013329/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs113 : RationalBound (256314366967482597754790301100303/50000000000000000000000000000000000) (512628733934965195509657760760647/100000000000000000000000000000000000) (gammaPartial a 113) := by
    have h := rationalBound_add (l := (256314366967482597754790301100303/50000000000000000000000000000000000)) (u := (512628733934965195509657760760647/100000000000000000000000000000000000)) hs112 ht112 (by norm_num) (by norm_num)
    rw [show (113:ℕ)=112+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht113 : RationalBound (-2363881928904125583/50000000000000000000000000000000000) (-945552771561650233/20000000000000000000000000000000000) ((-(32:ℝ))^113/(Nat.factorial 113 : ℝ)/(a+113)) := by
    have h := rationalBound_div_shift_neg ha (k := 113) (c := (-186070713419675363980626894819329160794532188335953423432061490990243657757029868371504908982723472783555205531204141550984858016925351936/34376967410748790390398674198456237631025853528172554804306806493974783894544699532559110985493590625661399618036909481479808995206294953823089599609375)) (l := (-2363881928904125583/50000000000000000000000000000000000)) (u := (-945552771561650233/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs114 : RationalBound (400491198386687865426345932773/78125000000000000000000000000000) (256314366967480233872899976254741/50000000000000000000000000000000000) (gammaPartial a 114) := by
    have h := rationalBound_add (l := (400491198386687865426345932773/78125000000000000000000000000000)) (u := (256314366967480233872899976254741/50000000000000000000000000000000000)) hs113 ht113 (by norm_num) (by norm_num)
    rw [show (114:ℕ)=113+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht114 : RationalBound (1315600306060659217/100000000000000000000000000000000000) (657800153030329609/50000000000000000000000000000000000) ((-(32:ℝ))^114/(Nat.factorial 114 : ℝ)/(a+114)) := by
    have h := rationalBound_div_shift_pos ha (k := 114) (c := (2977131414714805823690030317109266572712515013375254774912983855843898524112477893944078543723575564536883288499266264815757728270805630976/1959487142412681052252724429312005544968473651105835623845487970156562681989047873355869326173134665662699778228103840444349112726758812367916107177734375)) (l := (1315600306060659217/100000000000000000000000000000000000)) (u := (657800153030329609/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs115 : RationalBound (512628733934961783346028854608657/100000000000000000000000000000000000) (5126287339349617833461060131687/1000000000000000000000000000000000) (gammaPartial a 115) := by
    have h := rationalBound_add (l := (512628733934961783346028854608657/100000000000000000000000000000000000)) (u := (5126287339349617833461060131687/1000000000000000000000000000000000)) hs114 ht114 (by norm_num) (by norm_num)
    rw [show (115:ℕ)=114+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht115 : RationalBound (-362937405546966949/100000000000000000000000000000000000) (-90734351386741737/25000000000000000000000000000000000) ((-(32:ℝ))^115/(Nat.factorial 115 : ℝ)/(a+115)) := by
    have h := rationalBound_div_shift_neg ha (k := 115) (c := (-95268205270873786358080970147496530326800480428008152797215483387004752771599292606210513399154418065180265231976520474104247304665780191232/225341021377458321009063309370880637671374469877171096742231116568004708428740505435924972509910486551210474496231941651100147963577263422310352325439453125)) (l := (-362937405546966949/100000000000000000000000000000000000)) (u := (-90734351386741737/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs116 : RationalBound (128157183483740355102155826910427/25000000000000000000000000000000000) (64078591741870177551087558275219/12500000000000000000000000000000000) (gammaPartial a 116) := by
    have h := rationalBound_add (l := (128157183483740355102155826910427/25000000000000000000000000000000000)) (u := (64078591741870177551087558275219/12500000000000000000000000000000000)) hs115 ht115 (by norm_num) (by norm_num)
    rw [show (116:ℕ)=115+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht116 : RationalBound (49634237854652609/50000000000000000000000000000000000) (99268475709305219/100000000000000000000000000000000000) ((-(32:ℝ))^116/(Nat.factorial 116 : ℝ)/(a+116)) := by
    have h := rationalBound_div_shift_pos ha (k := 116) (c := (762145642166990290864647761179972242614403843424065222377723867096038022172794340849684107193235344521442121855812163792833978437326241529856/6534889619946291309262835971755538492469859626437961805524702380472136544433474657641824202787404109985103760390726307881904290943740639247000217437744140625)) (l := (49634237854652609/50000000000000000000000000000000000)) (u := (99268475709305219/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs117 : RationalBound (256314366967480759838549508473463/50000000000000000000000000000000000) (512628733934961519677176175506971/100000000000000000000000000000000000) (gammaPartial a 117) := by
    have h := rationalBound_add (l := (256314366967480759838549508473463/50000000000000000000000000000000000)) (u := (512628733934961519677176175506971/100000000000000000000000000000000000)) hs116 ht116 (by norm_num) (by norm_num)
    rw [show (117:ℕ)=116+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht117 : RationalBound (-26921209535231877/100000000000000000000000000000000000) (-6730302383807969/25000000000000000000000000000000000) ((-(32:ℝ))^117/(Nat.factorial 117 : ℝ)/(a+117)) := by
    have h := rationalBound_div_shift_neg ha (k := 117) (c := (-24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392/764582085533716083183751808695398003618973576293241531246390178515239975698716534944093431726126280868257139965714978022182802040417654791899025440216064453125)) (l := (-26921209535231877/100000000000000000000000000000000000)) (u := (-6730302383807969/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs118 : RationalBound (512628733934961492755889481715049/100000000000000000000000000000000000) (102525746786992298551193328055019/20000000000000000000000000000000000) (gammaPartial a 118) := by
    have h := rationalBound_add (l := (512628733934961492755889481715049/100000000000000000000000000000000000)) (u := (102525746786992298551193328055019/20000000000000000000000000000000000)) hs117 ht117 (by norm_num) (by norm_num)
    rw [show (118:ℕ)=117+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht118 : RationalBound (1447913339413909/20000000000000000000000000000000000) (3619783348534773/50000000000000000000000000000000000) ((-(32:ℝ))^118/(Nat.factorial 118 : ℝ)/(a+118)) := by
    have h := rationalBound_div_shift_pos ha (k := 118) (c := (390218568789499028922699653724145788218574767833121393857394619953171467352470702515038262882936496394978366390175827861930996959911035663286272/45110343046489248907841356713028482213519441001301250343537020532399158566224275561701512471841450571227171257977183703308785320384641632722042500972747802734375)) (l := (1447913339413909/20000000000000000000000000000000000)) (u := (3619783348534773/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs119 : RationalBound (256314366967480749997728089392297/50000000000000000000000000000000000) (512628733934961499995533337344641/100000000000000000000000000000000000) (gammaPartial a 119) := by
    have h := rationalBound_add (l := (256314366967480749997728089392297/50000000000000000000000000000000000)) (u := (512628733934961499995533337344641/100000000000000000000000000000000000)) hs118 ht118 (by norm_num) (by norm_num)
    rw [show (119:ℕ)=118+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht119 : RationalBound (-77224665568271/4000000000000000000000000000000000) (-965308319603387/50000000000000000000000000000000000) ((-(32:ℝ))^119/(Nat.factorial 119 : ℝ)/(a+119)) := by
    have h := rationalBound_div_shift_neg ha (k := 119) (c := (-12486994201263968925526388919172665222994392570659884603436627838501486955279062480481224412253967884639307724485626491581791902717153141225160704/5368130822532220620033121448850389383408813479154848790880905443355499869380688791842479984149132617976033379699284860693745453125772354293923057615756988525390625)) (l := (-77224665568271/4000000000000000000000000000000000)) (u := (-965308319603387/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs120 : RationalBound (512628733934961498064839539577819/100000000000000000000000000000000000) (512628733934961498064916698137867/100000000000000000000000000000000000) (gammaPartial a 120) := by
    have h := rationalBound_add (l := (512628733934961498064839539577819/100000000000000000000000000000000000)) (u := (512628733934961498064916698137867/100000000000000000000000000000000000)) hs119 ht119 (by norm_num) (by norm_num)
    rw [show (120:ℕ)=119+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht120 : RationalBound (102118668723717/20000000000000000000000000000000000) (255296671809293/50000000000000000000000000000000000) ((-(32:ℝ))^120/(Nat.factorial 120 : ℝ)/(a+120)) := by
    have h := rationalBound_div_shift_pos ha (k := 120) (c := (49947976805055875702105555676690660891977570282639538413746511354005947821116249921924897649015871538557230897942505966327167610868612564900642816/80521962337983309300496821732755840751132202187322731863213581650332498040710331877637199762236989269640500695489272910406181796886585314408845864236354827880859375)) (l := (102118668723717/20000000000000000000000000000000000)) (u := (255296671809293/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs121 : RationalBound (128157183483740374643858220799101/25000000000000000000000000000000000) (512628733934961498575510041756453/100000000000000000000000000000000000) (gammaPartial a 121) := by
    have h := rationalBound_add (l := (128157183483740374643858220799101/25000000000000000000000000000000000)) (u := (512628733934961498575510041756453/100000000000000000000000000000000000)) hs120 ht120 (by norm_num) (by norm_num)
    rw [show (121:ℕ)=120+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht121 : RationalBound (-133930520048951/100000000000000000000000000000000000) (-2678610400979/2000000000000000000000000000000000) ((-(32:ℝ))^121/(Nat.factorial 121 : ℝ)/(a+121)) := by
    have h := rationalBound_div_shift_neg ha (k := 121) (c := (-1598335257761788022467377781654101148543282249044465229239888363328190330275719997501596724768507889233831388734160190922469363547795602076820570112/9743157442895980425360115429663456730886996464666050555448843379690232262925950157194101171230675701626500584154202022159147997423276823043470349572598934173583984375)) (l := (-133930520048951/100000000000000000000000000000000000)) (u := (-2678610400979/2000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs122 : RationalBound (512628733934961498441502363147453/100000000000000000000000000000000000) (512628733934961498441579521707503/100000000000000000000000000000000000) (gammaPartial a 122) := by
    have h := rationalBound_add (l := (512628733934961498441502363147453/100000000000000000000000000000000000)) (u := (512628733934961498441579521707503/100000000000000000000000000000000000)) hs121 ht121 (by norm_num) (by norm_num)
    rw [show (122:ℕ)=121+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht122 : RationalBound (17422418987343/50000000000000000000000000000000000) (34844837974687/100000000000000000000000000000000000) ((-(32:ℝ))^122/(Nat.factorial 122 : ℝ)/(a+122)) := by
    have h := rationalBound_div_shift_pos ha (k := 122) (c := (25573364124188608359478044506465618376692515984711443667838213813251045284411519960025547596296126227741302219746563054759509816764729633229129121792/594332604016654805946967041209470860584106784344629083882379446161104168038482959588840171445071217799216535633406323351708027842819886205651691323928534984588623046875)) (l := (17422418987343/50000000000000000000000000000000000)) (u := (34844837974687/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs123 : RationalBound (512628733934961498476347201122139/100000000000000000000000000000000000) (51262873393496149847642435968219/10000000000000000000000000000000000) (gammaPartial a 123) := by
    have h := rationalBound_add (l := (512628733934961498476347201122139/100000000000000000000000000000000000)) (u := (51262873393496149847642435968219/10000000000000000000000000000000000)) hs122 ht122 (by norm_num) (by norm_num)
    rw [show (123:ℕ)=122+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht123 : RationalBound (-2248125505483/25000000000000000000000000000000000) (-8992502021931/100000000000000000000000000000000000) ((-(32:ℝ))^123/(Nat.factorial 123 : ℝ)/(a+123)) := by
    have h := rationalBound_div_shift_neg ha (k := 123) (c := (-818347651974035467503297424206899788054160511510766197370822842024033449101168638720817523081476039287721671031890017752304314136471348263332131897344/73102910294048541131476946068764915851845134474389377317532671877815812668733404029427341087743759789303633882908977772260087424666846003295158032843209803104400634765625)) (l := (-2248125505483/25000000000000000000000000000000000)) (u := (-8992502021931/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs124 : RationalBound (512628733934961498467354699100207/100000000000000000000000000000000000) (512628733934961498467431857660259/100000000000000000000000000000000000) (gammaPartial a 124) := by
    have h := rationalBound_add (l := (512628733934961498467354699100207/100000000000000000000000000000000000)) (u := (512628733934961498467431857660259/100000000000000000000000000000000000)) hs123 ht123 (by norm_num) (by norm_num)
    rw [show (124:ℕ)=123+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht124 : RationalBound (115107625443/5000000000000000000000000000000000) (2302152508861/100000000000000000000000000000000000) ((-(32:ℝ))^124/(Nat.factorial 124 : ℝ)/(a+124)) := by
    have h := rationalBound_div_shift_pos ha (k := 124) (c := (6546781215792283740026379393655198304433284092086129578966582736192267592809349109766540184651808314301773368255120142018434513091770786106657055178752/2266190219115504775075785328131712391407199168706070696843512828212290192730735524912247573720056553468412650370178310940062710164672226102149899018139503896236419677734375)) (l := (115107625443/5000000000000000000000000000000000)) (u := (2302152508861/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs125 : RationalBound (512628733934961498469656851609067/100000000000000000000000000000000000) (3203929587093509365435837563557/625000000000000000000000000000000) (gammaPartial a 125) := by
    have h := rationalBound_add (l := (512628733934961498469656851609067/100000000000000000000000000000000000)) (u := (3203929587093509365435837563557/625000000000000000000000000000000)) hs124 ht124 (by norm_num) (by norm_num)
    rw [show (125:ℕ)=124+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht125 : RationalBound (-292345823719/50000000000000000000000000000000000) (-584691647437/100000000000000000000000000000000000) ((-(32:ℝ))^125/(Nat.factorial 125 : ℝ)/(a+125)) := by
    have h := rationalBound_div_shift_neg ha (k := 125) (c := (-209496998905353079680844140596966345741865090946756146526930647558152562969899171512529285908857866057656747784163844544589904418936665155413025765720064/283273777389438096884473166016464048925899896088258837105439103526536274091341940614030946715007069183551581296272288867507838770584028262768737377267437987029552459716796875)) (l := (-292345823719/50000000000000000000000000000000000)) (u := (-584691647437/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs126 : RationalBound (512628733934961498469072159961629/100000000000000000000000000000000000) (512628733934961498469149318521683/100000000000000000000000000000000000) (gammaPartial a 126) := by
    have h := rationalBound_add (l := (512628733934961498469072159961629/100000000000000000000000000000000000)) (u := (512628733934961498469149318521683/100000000000000000000000000000000000)) hs125 ht125 (by norm_num) (by norm_num)
    rw [show (126:ℕ)=125+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht126 : RationalBound (920802141/625000000000000000000000000000000) (147328342561/100000000000000000000000000000000000) ((-(32:ℝ))^126/(Nat.factorial 126 : ℝ)/(a+126)) := by
    have h := rationalBound_div_shift_pos ha (k := 126) (c := (3351951982485649274893506249551461531869841455148098344430890360930441007518386744200468574541725856922507964546621512713438470702986642486608412251521024/17846247975534600103721809459037235082331693453560306737642663522171785267754542258683949643045445358563749621665154198652993842546793780554430454767848593182861804962158203125)) (l := (920802141/625000000000000000000000000000000)) (u := (147328342561/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs127 : RationalBound (512628733934961498469219488304189/100000000000000000000000000000000000) (128157183483740374617324161716061/25000000000000000000000000000000000) (gammaPartial a 127) := by
    have h := rationalBound_add (l := (512628733934961498469219488304189/100000000000000000000000000000000000)) (u := (128157183483740374617324161716061/25000000000000000000000000000000000)) hs126 ht126 (by norm_num) (by norm_num)
    rw [show (127:ℕ)=126+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht127 : RationalBound (-9208295999/25000000000000000000000000000000000) (-7366636799/20000000000000000000000000000000000) ((-(32:ℝ))^127/(Nat.factorial 127 : ℝ)/(a+127)) := by
    have h := rationalBound_div_shift_neg ha (k := 127) (c := (-107262463439540776796592199985646769019834926564739147021788491549774112240588375814414994385335227421520254865491888406830031062495572559571469192048672768/2266473492892894213172669801297728855456125068602158955680618267315816729004826866852861604666771560537596201951474583228930218003442810130412667755516771334223449230194091796875)) (l := (-9208295999/25000000000000000000000000000000000)) (u := (-7366636799/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs128 : RationalBound (512628733934961498469182655120193/100000000000000000000000000000000000) (512628733934961498469259813680249/100000000000000000000000000000000000) (gammaPartial a 128) := by
    have h := rationalBound_add (l := (512628733934961498469182655120193/100000000000000000000000000000000000)) (u := (512628733934961498469259813680249/100000000000000000000000000000000000)) hs127 ht127 (by norm_num) (by norm_num)
    rw [show (128:ℕ)=127+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  exact hs128

set_option maxHeartbeats 1800000 in
theorem qsiGammaNu_bound : RationalBound (88586848318476645280464715688839533/100000000000000000000000000000000000) (88586848320476645325061050149653251/100000000000000000000000000000000000)
    (Real.Gamma (qsiHankelOrder (1/5))) := by
  let z0 : ℝ := qsiHankelOrder (1/5)
  have hz0 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z0 := by
    dsimp only [z0]
    have h := qsiHankelBenchmark_constants.1
    exact h
  let z1 : ℝ := Real.log 32
  have hz1 : RationalBound (34657359027997265470861605053464723/10000000000000000000000000000000000) (69314718055994530941723314578597129/20000000000000000000000000000000000) z1 := by
    dsimp only [z1]
    exact qsiHankelBenchmark_constants.2.2.1
  let z2 : ℝ := z0*z1
  have hz2 : RationalBound (515218681910707006467402216099242303/100000000000000000000000000000000000) (515218681910707006467402992640739269/100000000000000000000000000000000000) z2 := by
    dsimp only [z2]
    exact rationalBound_mul hz0 hz1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z3 : ℝ := z2/2
  have hz3 : RationalBound (257609340955353503233701108049621151/100000000000000000000000000000000000) (51521868191070700646740299264073927/20000000000000000000000000000000000) z3 := by
    dsimp only [z3]
    constructor <;> linarith only [hz2.1,hz2.2]
  let z4 : ℝ := z3/2
  have hz4 : RationalBound (5152186819107070064674022160992423/4000000000000000000000000000000000) (64402335238838375808425374080092409/50000000000000000000000000000000000) z4 := by
    dsimp only [z4]
    constructor <;> linarith only [hz3.1,hz3.2]
  let z5 : ℝ := z4/2
  have hz5 : RationalBound (64402335238838375808425277012405287/100000000000000000000000000000000000) (64402335238838375808425374080092409/100000000000000000000000000000000000) z5 := by
    dsimp only [z5]
    constructor <;> linarith only [hz4.1,hz4.2]
  let z6 : ℝ := Real.exp z5
  have hz6 : RationalBound (190412646030002456840424901137750149/100000000000000000000000000000000000) (190412646030002456852403495174826603/100000000000000000000000000000000000) z6 := by
    dsimp only [z6]
    exact rationalBound_exp hz5 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z7 : ℝ := z6*z6
  have hz7 : RationalBound (90642439420367525969680894490790979/25000000000000000000000000000000000) (177036014492905324181807174653097/48828125000000000000000000000000) z7 := by
    dsimp only [z7]
    exact rationalBound_mul hz6 hz6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z8 : ℝ := Real.exp z4
  have hz8 : RationalBound (90642439420367525969680894490790979/25000000000000000000000000000000000) (177036014492905324181807174653097/48828125000000000000000000000000) z8 := by
    dsimp only [z8]
    rw [exp_eq_half_square]
    exact hz7
  let z9 : ℝ := z8*z8
  have hz9 : RationalBound (256751619502343651165134048330133/19531250000000000000000000000000) (131456829185199949429627695990915679/10000000000000000000000000000000000) z9 := by
    dsimp only [z9]
    exact rationalBound_mul hz8 hz8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z10 : ℝ := Real.exp z3
  have hz10 : RationalBound (256751619502343651165134048330133/19531250000000000000000000000000) (131456829185199949429627695990915679/10000000000000000000000000000000000) z10 := by
    dsimp only [z10]
    rw [exp_eq_half_square]
    exact hz9
  let z11 : ℝ := z10*z10
  have hz11 : RationalBound (1728089793942683719156051486637809231/10000000000000000000000000000000000) (8640448969713418600128726199910115947/50000000000000000000000000000000000) z11 := by
    dsimp only [z11]
    exact rationalBound_mul hz10 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z12 : ℝ := Real.exp z2
  have hz12 : RationalBound (1728089793942683719156051486637809231/10000000000000000000000000000000000) (8640448969713418600128726199910115947/50000000000000000000000000000000000) z12 := by
    dsimp only [z12]
    rw [exp_eq_half_square]
    exact hz11
  let z13 : ℝ := (32:ℝ)^z0
  have hz13 : RationalBound (1728089793942683719156051486637809231/10000000000000000000000000000000000) (8640448969713418600128726199910115947/50000000000000000000000000000000000) z13 := by
    dsimp only [z13]
    rw [positive_rpow_exp 32 _ (by norm_num)]
    exact hz12
  let z14 : ℝ := gammaPartial z0 128
  have hz14 : RationalBound (512628733934961498469182655120193/100000000000000000000000000000000000) (512628733934961498469259813680249/100000000000000000000000000000000000) z14 := by
    dsimp only [z14]
    exact qsiGammaPartialNu128
  let z15 : ℝ := z13*z14
  have hz15 : RationalBound (88586848319476645280464715688839533/100000000000000000000000000000000000) (88586848319476645325061050149653251/100000000000000000000000000000000000) z15 := by
    dsimp only [z15]
    exact rationalBound_mul hz13 hz14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z16 : ℝ := gammaFiniteApprox 32 128 z0
  have hz16 : RationalBound (88586848319476645280464715688839533/100000000000000000000000000000000000) (88586848319476645325061050149653251/100000000000000000000000000000000000) z16 := by
    dsimp only [z16]
    rw [gammaFiniteApprox_partial]
    exact hz15
  let z17 : ℝ := Real.Gamma z0
  have hz17 : RationalBound (88586848318476645280464715688839533/100000000000000000000000000000000000) (88586848320476645325061050149653251/100000000000000000000000000000000000) z17 := by
    dsimp only [z17]
    exact rationalBound_of_error (e := (1/100000000000)) hz16 (by apply gamma_benchmark_truncation <;> linarith only [hz0.1,hz0.2]) (by norm_num) (by norm_num)
  exact hz17

end Mukanov


namespace Mukanov

set_option maxHeartbeats 1800000 in
theorem qsiGammaPartialTwoMinusNu32 : RationalBound (-8741043846247535308862915057253037291931552773/100000000000000000000000000000000000) (-4370521923123767654431457528626518620457185093/50000000000000000000000000000000000)
    (gammaPartial (2-qsiHankelOrder (1/5)) 32) := by
  let a : ℝ := 2-qsiHankelOrder (1/5)
  have ha : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) a := by
    have h := qsiHankelBenchmark_constants.1
    constructor <;> linarith only [h.1,h.2]
  have hs0 : RationalBound 0 0 (gammaPartial a 0) := by simp [RationalBound]
  have ht0 : RationalBound (194782506968259807388893900636488247/100000000000000000000000000000000000) (48695626742064951847223475159122063/25000000000000000000000000000000000) ((-(32:ℝ))^0/(Nat.factorial 0 : ℝ)/(a+0)) := by
    have h := rationalBound_div_shift_pos ha (k := 0) (c := 1) (l := (194782506968259807388893900636488247/100000000000000000000000000000000000)) (u := (48695626742064951847223475159122063/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs1 : RationalBound (194782506968259807388893900636488247/100000000000000000000000000000000000) (48695626742064951847223475159122063/25000000000000000000000000000000000) (gammaPartial a 1) := by
    have h := rationalBound_add (l := (194782506968259807388893900636488247/100000000000000000000000000000000000)) (u := (48695626742064951847223475159122063/25000000000000000000000000000000000)) hs0 ht0 (by norm_num) (by norm_num)
    rw [show (1:ℕ)=0+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht1 : RationalBound (-528613475667964718970391849354125441/25000000000000000000000000000000000) (-2114453902671858875881567397416501749/100000000000000000000000000000000000) ((-(32:ℝ))^1/(Nat.factorial 1 : ℝ)/(a+1)) := by
    have h := rationalBound_div_shift_neg ha (k := 1) (c := (-32)) (l := (-528613475667964718970391849354125441/25000000000000000000000000000000000)) (u := (-2114453902671858875881567397416501749/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs2 : RationalBound (-1919671395703599068492673496780013517/100000000000000000000000000000000000) (-1919671395703599068492673496780013497/100000000000000000000000000000000000) (gammaPartial a 2) := by
    have h := rationalBound_add (l := (-1919671395703599068492673496780013517/100000000000000000000000000000000000)) (u := (-1919671395703599068492673496780013497/100000000000000000000000000000000000)) hs1 ht1 (by norm_num) (by norm_num)
    rw [show (2:ℕ)=1+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht2 : RationalBound (2546358520542700763921079423996816083/12500000000000000000000000000000000) (10185434082170803055684317695987264373/50000000000000000000000000000000000) ((-(32:ℝ))^2/(Nat.factorial 2 : ℝ)/(a+2)) := by
    have h := rationalBound_div_shift_pos ha (k := 2) (c := 512) (l := (2546358520542700763921079423996816083/12500000000000000000000000000000000)) (u := (10185434082170803055684317695987264373/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs3 : RationalBound (18451196768638007042875961895194515147/100000000000000000000000000000000000) (18451196768638007042875961895194515249/100000000000000000000000000000000000) (gammaPartial a 3) := by
    have h := rationalBound_add (l := (18451196768638007042875961895194515147/100000000000000000000000000000000000)) (u := (18451196768638007042875961895194515249/100000000000000000000000000000000000)) hs2 ht2 (by norm_num) (by norm_num)
    rw [show (3:ℕ)=2+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht3 : RationalBound (-38860818720055082436831766219725464539/25000000000000000000000000000000000) (-9715204680013770609207941554931366107/6250000000000000000000000000000000) ((-(32:ℝ))^3/(Nat.factorial 3 : ℝ)/(a+3)) := by
    have h := rationalBound_div_shift_neg ha (k := 3) (c := (-16384/3)) (l := (-38860818720055082436831766219725464539/25000000000000000000000000000000000)) (u := (-9715204680013770609207941554931366107/6250000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs4 : RationalBound (-136992078111582322704451102983707343009/100000000000000000000000000000000000) (-136992078111582322704451102983707342463/100000000000000000000000000000000000) (gammaPartial a 4) := by
    have h := rationalBound_add (l := (-136992078111582322704451102983707343009/100000000000000000000000000000000000)) (u := (-136992078111582322704451102983707342463/100000000000000000000000000000000000)) hs3 ht3 (by norm_num) (by norm_num)
    rw [show (4:ℕ)=3+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht4 : RationalBound (968022626304481716075742442598048338829/100000000000000000000000000000000000) (38720905052179268643029697703921933639/4000000000000000000000000000000000) ((-(32:ℝ))^4/(Nat.factorial 4 : ℝ)/(a+4)) := by
    have h := rationalBound_div_shift_pos ha (k := 4) (c := (131072/3)) (l := (968022626304481716075742442598048338829/100000000000000000000000000000000000)) (u := (38720905052179268643029697703921933639/4000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs5 : RationalBound (41551527409644969668564566980717049791/5000000000000000000000000000000000) (51939409262056212085705708725896312407/6250000000000000000000000000000000) (gammaPartial a 5) := by
    have h := rationalBound_add (l := (41551527409644969668564566980717049791/5000000000000000000000000000000000)) (u := (51939409262056212085705708725896312407/6250000000000000000000000000000000)) hs4 ht4 (by norm_num) (by norm_num)
    rw [show (5:ℕ)=4+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht5 : RationalBound (-5071654792493452974104347602760209631891/100000000000000000000000000000000000) (-5071654792493452974104347602760209622691/100000000000000000000000000000000000) ((-(32:ℝ))^5/(Nat.factorial 5 : ℝ)/(a+5)) := by
    have h := rationalBound_div_shift_neg ha (k := 5) (c := (-4194304/15)) (l := (-5071654792493452974104347602760209631891/100000000000000000000000000000000000)) (u := (-5071654792493452974104347602760209622691/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs6 : RationalBound (-4240624244300553580733056263145868636071/100000000000000000000000000000000000) (-4240624244300553580733056263145868624179/100000000000000000000000000000000000) (gammaPartial a 6) := by
    have h := rationalBound_add (l := (-4240624244300553580733056263145868636071/100000000000000000000000000000000000)) (u := (-4240624244300553580733056263145868624179/100000000000000000000000000000000000)) hs5 ht5 (by norm_num) (by norm_num)
    rw [show (6:ℕ)=5+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht6 : RationalBound (22896024548303206026865973221109510701779/100000000000000000000000000000000000) (22896024548303206026865973221109510736933/100000000000000000000000000000000000) ((-(32:ℝ))^6/(Nat.factorial 6 : ℝ)/(a+6)) := by
    have h := rationalBound_div_shift_pos ha (k := 6) (c := (67108864/45)) (l := (22896024548303206026865973221109510701779/100000000000000000000000000000000000)) (u := (22896024548303206026865973221109510736933/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs7 : RationalBound (4663850076000663111533229239490910516427/25000000000000000000000000000000000) (9327700152001326223066458478981821056377/50000000000000000000000000000000000) (gammaPartial a 7) := by
    have h := rationalBound_add (l := (4663850076000663111533229239490910516427/25000000000000000000000000000000000)) (u := (9327700152001326223066458478981821056377/50000000000000000000000000000000000)) hs6 ht6 (by norm_num) (by norm_num)
    rw [show (7:ℕ)=6+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht7 : RationalBound (-2835523300144224229486949711205638056461/3125000000000000000000000000000000) (-18147349120923035068716478151716083537197/20000000000000000000000000000000000) ((-(32:ℝ))^7/(Nat.factorial 7 : ℝ)/(a+7)) := by
    have h := rationalBound_div_shift_neg ha (k := 7) (c := (-2147483648/315)) (l := (-2835523300144224229486949711205638056461/3125000000000000000000000000000000)) (u := (-18147349120923035068716478151716083537197/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs8 : RationalBound (-18020336325153130724362368450154193935261/25000000000000000000000000000000000) (-72081345300612522897449473800616775573231/100000000000000000000000000000000000) (gammaPartial a 8) := by
    have h := rationalBound_add (l := (-18020336325153130724362368450154193935261/25000000000000000000000000000000000)) (u := (-72081345300612522897449473800616775573231/100000000000000000000000000000000000)) hs7 ht7 (by norm_num) (by norm_num)
    rw [show (8:ℕ)=7+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht8 : RationalBound (320314511783313234491931342202821218716123/100000000000000000000000000000000000) (80078627945828308622982835550705304773093/25000000000000000000000000000000000) ((-(32:ℝ))^8/(Nat.factorial 8 : ℝ)/(a+8)) := by
    have h := rationalBound_div_shift_pos ha (k := 8) (c := (8589934592/315)) (l := (320314511783313234491931342202821218716123/100000000000000000000000000000000000)) (u := (80078627945828308622982835550705304773093/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs9 : RationalBound (248233166482700711594481868402204442975079/100000000000000000000000000000000000) (248233166482700711594481868402204443519141/100000000000000000000000000000000000) (gammaPartial a 9) := by
    have h := rationalBound_add (l := (248233166482700711594481868402204442975079/100000000000000000000000000000000000)) (u := (248233166482700711594481868402204443519141/100000000000000000000000000000000000)) hs8 ht8 (by norm_num) (by norm_num)
    rw [show (9:ℕ)=8+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht9 : RationalBound (-1019181022565083368129333913600765333535057/100000000000000000000000000000000000) (-203836204513016673625866782720153066492749/20000000000000000000000000000000000) ((-(32:ℝ))^9/(Nat.factorial 9 : ℝ)/(a+9)) := by
    have h := rationalBound_div_shift_neg ha (k := 9) (c := (-274877906944/2835)) (l := (-1019181022565083368129333913600765333535057/100000000000000000000000000000000000)) (u := (-203836204513016673625866782720153066492749/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs10 : RationalBound (-385473928041191328267426022599280445279989/50000000000000000000000000000000000) (-192736964020595664133713011299640222236151/25000000000000000000000000000000000) (gammaPartial a 10) := by
    have h := rationalBound_add (l := (-385473928041191328267426022599280445279989/50000000000000000000000000000000000)) (u := (-192736964020595664133713011299640222236151/25000000000000000000000000000000000)) hs9 ht9 (by norm_num) (by norm_num)
    rw [show (10:ℕ)=9+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht10 : RationalBound (2951167408792849822590449914721418224757431/100000000000000000000000000000000000) (2951167408792849822590449914721418227564487/100000000000000000000000000000000000) ((-(32:ℝ))^10/(Nat.factorial 10 : ℝ)/(a+10)) := by
    have h := rationalBound_div_shift_pos ha (k := 10) (c := (4398046511104/14175)) (l := (2951167408792849822590449914721418224757431/100000000000000000000000000000000000)) (u := (2951167408792849822590449914721418227564487/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs11 : RationalBound (2180219552710467166055597869522857334197453/100000000000000000000000000000000000) (2180219552710467166055597869522857338619883/100000000000000000000000000000000000) (gammaPartial a 11) := by
    have h := rationalBound_add (l := (2180219552710467166055597869522857334197453/100000000000000000000000000000000000)) (u := (2180219552710467166055597869522857338619883/100000000000000000000000000000000000)) hs10 ht10 (by norm_num) (by norm_num)
    rw [show (11:ℕ)=10+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht11 : RationalBound (-783954233209719513822925673385638870902443/10000000000000000000000000000000000) (-1567908466419439027645851346771277740443073/20000000000000000000000000000000000) ((-(32:ℝ))^11/(Nat.factorial 11 : ℝ)/(a+11)) := by
    have h := rationalBound_div_shift_neg ha (k := 11) (c := (-140737488355328/155925)) (l := (-783954233209719513822925673385638870902443/10000000000000000000000000000000000)) (u := (-1567908466419439027645851346771277740443073/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs12 : RationalBound (-5659322779386727972173658864333531374826977/100000000000000000000000000000000000) (-2829661389693363986086829432166765681797741/50000000000000000000000000000000000) (gammaPartial a 12) := by
    have h := rationalBound_add (l := (-5659322779386727972173658864333531374826977/100000000000000000000000000000000000)) (u := (-2829661389693363986086829432166765681797741/50000000000000000000000000000000000)) hs11 ht11 (by norm_num) (by norm_num)
    rw [show (12:ℕ)=11+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht12 : RationalBound (19234800534765917187173836702348226484823547/100000000000000000000000000000000000) (9617400267382958593586918351174113250097459/50000000000000000000000000000000000) ((-(32:ℝ))^12/(Nat.factorial 12 : ℝ)/(a+12)) := by
    have h := rationalBound_div_shift_pos ha (k := 12) (c := (1125899906842624/467775)) (l := (19234800534765917187173836702348226484823547/100000000000000000000000000000000000)) (u := (9617400267382958593586918351174113250097459/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs13 : RationalBound (1357547775537918921500017783801469510999657/10000000000000000000000000000000000) (3393869438844797303750044459503673784149859/25000000000000000000000000000000000) (gammaPartial a 13) := by
    have h := rationalBound_add (l := (1357547775537918921500017783801469510999657/10000000000000000000000000000000000)) (u := (3393869438844797303750044459503673784149859/25000000000000000000000000000000000)) hs12 ht12 (by norm_num) (by norm_num)
    rw [show (13:ℕ)=12+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht13 : RationalBound (-8768695441040910786814724717180185768958001/20000000000000000000000000000000000) (-21921738602602276967036811792950464406172771/50000000000000000000000000000000000) ((-(32:ℝ))^13/(Nat.factorial 13 : ℝ)/(a+13)) := by
    have h := rationalBound_div_shift_neg ha (k := 13) (c := (-36028797018963968/6081075)) (l := (-8768695441040910786814724717180185768958001/20000000000000000000000000000000000)) (u := (-21921738602602276967036811792950464406172771/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs14 : RationalBound (-6053599889965072943814689149577246746958687/20000000000000000000000000000000000) (-15133999724912682359536722873943116837873053/50000000000000000000000000000000000) (gammaPartial a 14) := by
    have h := rationalBound_add (l := (-6053599889965072943814689149577246746958687/20000000000000000000000000000000000)) (u := (-15133999724912682359536722873943116837873053/50000000000000000000000000000000000)) hs13 ht13 (by norm_num) (by norm_num)
    rw [show (14:ℕ)=13+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht14 : RationalBound (46654376475489564976772422817596985739013771/50000000000000000000000000000000000) (93308752950979129953544845635193971542319023/100000000000000000000000000000000000) ((-(32:ℝ))^14/(Nat.factorial 14 : ℝ)/(a+14)) := by
    have h := rationalBound_div_shift_pos ha (k := 14) (c := (576460752303423488/42567525)) (l := (46654376475489564976772422817596985739013771/50000000000000000000000000000000000)) (u := (93308752950979129953544845635193971542319023/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs15 : RationalBound (63040753501153765234471399887307737743234107/100000000000000000000000000000000000) (63040753501153765234471399887307737866572917/100000000000000000000000000000000000) (gammaPartial a 15) := by
    have h := rationalBound_add (l := (63040753501153765234471399887307737743234107/100000000000000000000000000000000000)) (u := (63040753501153765234471399887307737866572917/100000000000000000000000000000000000)) hs14 ht14 (by norm_num) (by norm_num)
    rw [show (15:ℕ)=14+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht15 : RationalBound (-186227265200116809638044333913042892741840023/100000000000000000000000000000000000) (-1489818121600934477104354671304343140974377/800000000000000000000000000000000) ((-(32:ℝ))^15/(Nat.factorial 15 : ℝ)/(a+15)) := by
    have h := rationalBound_div_shift_neg ha (k := 15) (c := (-18446744073709551616/638512875)) (l := (-186227265200116809638044333913042892741840023/100000000000000000000000000000000000)) (u := (-1489818121600934477104354671304343140974377/800000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs16 : RationalBound (-30796627924740761100893233506433788749651479/25000000000000000000000000000000000) (-7699156981185190275223308376608447172201513/6250000000000000000000000000000000) (gammaPartial a 16) := by
    have h := rationalBound_add (l := (-30796627924740761100893233506433788749651479/25000000000000000000000000000000000)) (u := (-7699156981185190275223308376608447172201513/6250000000000000000000000000000000)) hs15 ht15 (by norm_num) (by norm_num)
    rw [show (16:ℕ)=15+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht16 : RationalBound (69979967261175897869104476147173335700485727/20000000000000000000000000000000000) (10934369884558734042047574397995833709822411/3125000000000000000000000000000000) ((-(32:ℝ))^16/(Nat.factorial 16 : ℝ)/(a+16)) := by
    have h := rationalBound_div_shift_pos ha (k := 16) (c := (36893488147419103232/638512875)) (l := (69979967261175897869104476147173335700485727/20000000000000000000000000000000000)) (u := (10934369884558734042047574397995833709822411/3125000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs17 : RationalBound (226713324606916444941949446710131523503822719/100000000000000000000000000000000000) (14169582787932277808871840419383220247443309/6250000000000000000000000000000000) (gammaPartial a 17) := by
    have h := rationalBound_add (l := (226713324606916444941949446710131523503822719/100000000000000000000000000000000000)) (u := (14169582787932277808871840419383220247443309/6250000000000000000000000000000000)) hs16 ht16 (by norm_num) (by norm_num)
    rw [show (17:ℕ)=16+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht17 : RationalBound (-621027482902526548642358120667122978602959623/100000000000000000000000000000000000) (-621027482902526548642358120667122978248358159/100000000000000000000000000000000000) ((-(32:ℝ))^17/(Nat.factorial 17 : ℝ)/(a+17)) := by
    have h := rationalBound_div_shift_neg ha (k := 17) (c := (-1180591620717411303424/10854718875)) (l := (-621027482902526548642358120667122978602959623/100000000000000000000000000000000000)) (u := (-621027482902526548642358120667122978248358159/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs18 : RationalBound (-49289269786951262962551084244623931887392113/12500000000000000000000000000000000) (-78862831659122020740081734791398290857853043/20000000000000000000000000000000000) (gammaPartial a 18) := by
    have h := rationalBound_add (l := (-49289269786951262962551084244623931887392113/12500000000000000000000000000000000)) (u := (-78862831659122020740081734791398290857853043/20000000000000000000000000000000000)) hs17 ht17 (by norm_num) (by norm_num)
    rw [show (18:ℕ)=17+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht18 : RationalBound (2611034287105873194578777210215535331546153/250000000000000000000000000000000) (208882742968469855566302176817242826636520149/20000000000000000000000000000000000) ((-(32:ℝ))^18/(Nat.factorial 18 : ℝ)/(a+18)) := by
    have h := rationalBound_div_shift_pos ha (k := 18) (c := (18889465931478580854784/97692469875)) (l := (2611034287105873194578777210215535331546153/250000000000000000000000000000000)) (u := (208882742968469855566302176817242826636520149/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs19 : RationalBound (81262444568342396766387776266152834689915537/12500000000000000000000000000000000) (65009955654673917413110221012922267889333553/10000000000000000000000000000000000) (gammaPartial a 19) := by
    have h := rationalBound_add (l := (81262444568342396766387776266152834689915537/12500000000000000000000000000000000)) (u := (65009955654673917413110221012922267889333553/10000000000000000000000000000000000)) hs18 ht18 (by norm_num) (by norm_num)
    rw [show (19:ℕ)=18+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht19 : RationalBound (-166886871265525165600040158948550483198715509/10000000000000000000000000000000000) (-26076073635238307125006274835711012986436131/1562500000000000000000000000000000) ((-(32:ℝ))^19/(Nat.factorial 19 : ℝ)/(a+19)) := by
    have h := rationalBound_div_shift_neg ha (k := 19) (c := (-604462909807314587353088/1856156927625)) (l := (-166886871265525165600040158948550483198715509/10000000000000000000000000000000000)) (u := (-26076073635238307125006274835711012986436131/1562500000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs20 : RationalBound (-509384578054256240934649689678141077233915397/50000000000000000000000000000000000) (-509384578054256240934649689678141076119288427/50000000000000000000000000000000000) (gammaPartial a 20) := by
    have h := rationalBound_add (l := (-509384578054256240934649689678141077233915397/50000000000000000000000000000000000)) (u := (-509384578054256240934649689678141076119288427/50000000000000000000000000000000000)) hs19 ht19 (by norm_num) (by norm_num)
    rw [show (20:ℕ)=19+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht20 : RationalBound (1270010907142946044574451742528761356418011303/50000000000000000000000000000000000) (2540021814285892089148903485057522714074248677/100000000000000000000000000000000000) ((-(32:ℝ))^20/(Nat.factorial 20 : ℝ)/(a+20)) := by
    have h := rationalBound_div_shift_pos ha (k := 20) (c := (4835703278458516698824704/9280784638125)) (l := (1270010907142946044574451742528761356418011303/50000000000000000000000000000000000)) (u := (2540021814285892089148903485057522714074248677/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs21 : RationalBound (380313164544344901819901026425310139592047953/25000000000000000000000000000000000) (1521252658177379607279604105701240561835671823/100000000000000000000000000000000000) (gammaPartial a 21) := by
    have h := rationalBound_add (l := (380313164544344901819901026425310139592047953/25000000000000000000000000000000000)) (u := (1521252658177379607279604105701240561835671823/100000000000000000000000000000000000)) hs20 ht20 (by norm_num) (by norm_num)
    rw [show (21:ℕ)=20+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht21 : RationalBound (-73811956205004624813181548472026244701892583/2000000000000000000000000000000000) (-3690597810250231240659077423601312233379140667/100000000000000000000000000000000000) ((-(32:ℝ))^21/(Nat.factorial 21 : ℝ)/(a+21)) := by
    have h := rationalBound_div_shift_neg ha (k := 21) (c := (-154742504910672534362390528/194896477400625)) (l := (-73811956205004624813181548472026244701892583/2000000000000000000000000000000000)) (u := (-3690597810250231240659077423601312233379140667/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs22 : RationalBound (-1084672576036425816689736658950035838363218669/50000000000000000000000000000000000) (-542336288018212908344868329475017917885867211/25000000000000000000000000000000000) (gammaPartial a 22) := by
    have h := rationalBound_add (l := (-1084672576036425816689736658950035838363218669/50000000000000000000000000000000000)) (u := (-542336288018212908344868329475017917885867211/25000000000000000000000000000000000)) hs21 ht21 (by norm_num) (by norm_num)
    rw [show (22:ℕ)=21+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht22 : RationalBound (2564850050646830026612707827871480961264411591/50000000000000000000000000000000000) (5129700101293660053225415655742961924807333611/100000000000000000000000000000000000) ((-(32:ℝ))^22/(Nat.factorial 22 : ℝ)/(a+22)) := by
    have h := rationalBound_div_shift_pos ha (k := 22) (c := (2475880078570760549798248448/2143861251406875)) (l := (2564850050646830026612707827871480961264411591/50000000000000000000000000000000000)) (u := (5129700101293660053225415655742961924807333611/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs23 : RationalBound (740088737305202104961485584460722561450596461/25000000000000000000000000000000000) (2960354949220808419845942337842890253263864767/100000000000000000000000000000000000) (gammaPartial a 23) := by
    have h := rationalBound_add (l := (740088737305202104961485584460722561450596461/25000000000000000000000000000000000)) (u := (2960354949220808419845942337842890253263864767/100000000000000000000000000000000000)) hs22 ht22 (by norm_num) (by norm_num)
    rw [show (23:ℕ)=22+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht23 : RationalBound (-6833446017167215899923692082754647583549838423/100000000000000000000000000000000000) (-6833446017167215899923692082754647580643645351/100000000000000000000000000000000000) ((-(32:ℝ))^23/(Nat.factorial 23 : ℝ)/(a+23)) := by
    have h := rationalBound_div_shift_neg ha (k := 23) (c := (-79228162514264337593543950336/49308808782358125)) (l := (-6833446017167215899923692082754647583549838423/100000000000000000000000000000000000)) (u := (-6833446017167215899923692082754647580643645351/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs24 : RationalBound (-3873091067946407480077749744911757337747452579/100000000000000000000000000000000000) (-484136383493300935009718718113969665922472573/12500000000000000000000000000000000) (gammaPartial a 24) := by
    have h := rationalBound_add (l := (-3873091067946407480077749744911757337747452579/100000000000000000000000000000000000)) (u := (-484136383493300935009718718113969665922472573/12500000000000000000000000000000000)) hs23 ht23 (by norm_num) (by norm_num)
    rw [show (24:ℕ)=23+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht24 : RationalBound (4369788161131827445154315051095701068068463579/50000000000000000000000000000000000) (8739576322263654890308630102191402139702152209/100000000000000000000000000000000000) ((-(32:ℝ))^24/(Nat.factorial 24 : ℝ)/(a+24)) := by
    have h := rationalBound_div_shift_pos ha (k := 24) (c := (316912650057057350374175801344/147926426347074375)) (l := (4369788161131827445154315051095701068068463579/50000000000000000000000000000000000)) (u := (8739576322263654890308630102191402139702152209/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs25 : RationalBound (4866485254317247410230880357279644798389474579/100000000000000000000000000000000000) (38931882034537979281847042858237158498578973/800000000000000000000000000000000) (gammaPartial a 25) := by
    have h := rationalBound_add (l := (4866485254317247410230880357279644798389474579/100000000000000000000000000000000000)) (u := (38931882034537979281847042858237158498578973/800000000000000000000000000000000)) hs24 ht24 (by norm_num) (by norm_num)
    rw [show (25:ℕ)=24+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht25 : RationalBound (-10748195523331184551608341844634854429015097503/100000000000000000000000000000000000) (-10748195523331184551608341844634854424802331497/100000000000000000000000000000000000) ((-(32:ℝ))^25/(Nat.factorial 25 : ℝ)/(a+25)) := by
    have h := rationalBound_div_shift_neg ha (k := 25) (c := (-10141204801825835211973625643008/3698160658676859375)) (l := (-10748195523331184551608341844634854429015097503/100000000000000000000000000000000000)) (u := (-10748195523331184551608341844634854424802331497/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs26 : RationalBound (-1470427567253484285344365371838802407656405731/25000000000000000000000000000000000) (-91901722953342767834022835739925150194999373/1562500000000000000000000000000000) (gammaPartial a 26) := by
    have h := rationalBound_add (l := (-1470427567253484285344365371838802407656405731/25000000000000000000000000000000000)) (u := (-91901722953342767834022835739925150194999373/1562500000000000000000000000000000)) hs25 ht25 (by norm_num) (by norm_num)
    rw [show (26:ℕ)=25+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht26 : RationalBound (12729609997059398975320828255525214688280147447/100000000000000000000000000000000000) (12729609997059398975320828255525214693081347331/100000000000000000000000000000000000) ((-(32:ℝ))^26/(Nat.factorial 26 : ℝ)/(a+26)) := by
    have h := rationalBound_div_shift_pos ha (k := 26) (c := (162259276829213363391578010288128/48076088562799171875)) (l := (12729609997059398975320828255525214688280147447/100000000000000000000000000000000000)) (u := (12729609997059398975320828255525214693081347331/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs27 : RationalBound (6847899728045461833943366768170005057654524523/100000000000000000000000000000000000) (6847899728045461833943366768170005080601387459/100000000000000000000000000000000000) (gammaPartial a 27) := by
    have h := rationalBound_add (l := (6847899728045461833943366768170005057654524523/100000000000000000000000000000000000)) (u := (6847899728045461833943366768170005080601387459/100000000000000000000000000000000000)) hs26 ht26 (by norm_num) (by norm_num)
    rw [show (27:ℕ)=26+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht27 : RationalBound (-14538596051768676522049163961381907181257105227/100000000000000000000000000000000000) (-2907719210353735304409832792276381435194583309/20000000000000000000000000000000000) ((-(32:ℝ))^27/(Nat.factorial 27 : ℝ)/(a+27)) := by
    have h := rationalBound_div_shift_neg ha (k := 27) (c := (-5192296858534827628530496329220096/1298054391195577640625)) (l := (-14538596051768676522049163961381907181257105227/100000000000000000000000000000000000)) (u := (-2907719210353735304409832792276381435194583309/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs28 : RationalBound (-240334260116350459003306162287871941362580647/3125000000000000000000000000000000) (-3845348161861607344052898596605951047685764543/50000000000000000000000000000000000) (gammaPartial a 28) := by
    have h := rationalBound_add (l := (-240334260116350459003306162287871941362580647/3125000000000000000000000000000000)) (u := (-3845348161861607344052898596605951047685764543/50000000000000000000000000000000000)) hs27 ht27 (by norm_num) (by norm_num)
    rw [show (28:ℕ)=27+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht28 : RationalBound (2004101355379770825367035223734641358727497117/12500000000000000000000000000000000) (8016405421519083301468140894938565437721441103/50000000000000000000000000000000000) ((-(32:ℝ))^28/(Nat.factorial 28 : ℝ)/(a+28)) := by
    have h := rationalBound_div_shift_pos ha (k := 28) (c := (41538374868278621028243970633760768/9086380738369043484375)) (l := (2004101355379770825367035223734641358727497117/12500000000000000000000000000000000)) (u := (8016405421519083301468140894938565437721441103/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs29 : RationalBound (1042764314914368989353810574583153593277174529/12500000000000000000000000000000000) (52138215745718449467690528729157679875445957/625000000000000000000000000000000) (gammaPartial a 29) := by
    have h := rationalBound_add (l := (1042764314914368989353810574583153593277174529/12500000000000000000000000000000000)) (u := (52138215745718449467690528729157679875445957/625000000000000000000000000000000)) hs28 ht28 (by norm_num) (by norm_num)
    rw [show (29:ℕ)=28+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht29 : RationalBound (-136735535336093957598616992243540540493540893/800000000000000000000000000000000) (-854597095850587234991356201522128377795068113/5000000000000000000000000000000000) ((-(32:ℝ))^29/(Nat.factorial 29 : ℝ)/(a+29)) := by
    have h := rationalBound_div_shift_neg ha (k := 29) (c := (-1329227995784915872903807060280344576/263505041412702261046875)) (l := (-136735535336093957598616992243540540493540893/800000000000000000000000000000000)) (u := (-854597095850587234991356201522128377795068113/5000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs30 : RationalBound (-8749827397696792784996639433777338815475215393/100000000000000000000000000000000000) (-437491369884839639249831971688866938791500457/5000000000000000000000000000000000) (gammaPartial a 30) := by
    have h := rationalBound_add (l := (-8749827397696792784996639433777338815475215393/100000000000000000000000000000000000)) (u := (-437491369884839639249831971688866938791500457/5000000000000000000000000000000000)) hs29 ht29 (by norm_num) (by norm_num)
    rw [show (30:ℕ)=29+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht30 : RationalBound (3526783221169690083397689489924823655873113161/20000000000000000000000000000000000) (2204239513231056302123555931203014785643079993/12500000000000000000000000000000000) ((-(32:ℝ))^30/(Nat.factorial 30 : ℝ)/(a+30)) := by
    have h := rationalBound_div_shift_pos ha (k := 30) (c := (21267647932558653966460912964485513216/3952575621190533915703125)) (l := (3526783221169690083397689489924823655873113161/20000000000000000000000000000000000)) (u := (2204239513231056302123555931203014785643079993/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs31 : RationalBound (2221022177037914407997952003961694865972587603/25000000000000000000000000000000000) (2221022177037914407997952003961694877328657701/25000000000000000000000000000000000) (gammaPartial a 31) := by
    have h := rationalBound_add (l := (2221022177037914407997952003961694865972587603/25000000000000000000000000000000000)) (u := (2221022177037914407997952003961694877328657701/25000000000000000000000000000000000)) hs30 ht30 (by norm_num) (by norm_num)
    rw [show (31:ℕ)=30+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht31 : RationalBound (-3525026510879838588170944614619963351164380637/20000000000000000000000000000000000) (-1762513255439919294085472307309981675022900099/10000000000000000000000000000000000) ((-(32:ℝ))^31/(Nat.factorial 31 : ℝ)/(a+31)) := by
    have h := rationalBound_div_shift_neg ha (k := 31) (c := (-680564733841876926926749214863536422912/122529844256906551386796875)) (l := (-3525026510879838588170944614619963351164380637/20000000000000000000000000000000000)) (u := (-1762513255439919294085472307309981675022900099/10000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs32 : RationalBound (-8741043846247535308862915057253037291931552773/100000000000000000000000000000000000) (-4370521923123767654431457528626518620457185093/50000000000000000000000000000000000) (gammaPartial a 32) := by
    have h := rationalBound_add (l := (-8741043846247535308862915057253037291931552773/100000000000000000000000000000000000)) (u := (-4370521923123767654431457528626518620457185093/50000000000000000000000000000000000)) hs31 ht31 (by norm_num) (by norm_num)
    rw [show (32:ℕ)=31+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  exact hs32

set_option maxHeartbeats 1800000 in
theorem qsiGammaPartialTwoMinusNu64 : RationalBound (-140363265021583666638069563317015228673/800000000000000000000000000000000) (-17545408127697958329758695414544552693617/100000000000000000000000000000000000)
    (gammaPartial (2-qsiHankelOrder (1/5)) 64) := by
  let a : ℝ := 2-qsiHankelOrder (1/5)
  have ha : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) a := by
    have h := qsiHankelBenchmark_constants.1
    constructor <;> linarith only [h.1,h.2]
  have hs32 := qsiGammaPartialTwoMinusNu32
  have ht32 : RationalBound (4270761044008710918165387445893125295605690633/25000000000000000000000000000000000) (85415220880174218363307748917862505938384593/500000000000000000000000000000000) ((-(32:ℝ))^32/(Nat.factorial 32 : ℝ)/(a+32)) := by
    have h := rationalBound_div_shift_pos ha (k := 32) (c := (680564733841876926926749214863536422912/122529844256906551386796875)) (l := (4270761044008710918165387445893125295605690633/25000000000000000000000000000000000)) (u := (85415220880174218363307748917862505938384593/500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs33 : RationalBound (8342000329787308363798634726319463890491209759/100000000000000000000000000000000000) (4171000164893654181899317363159731973381274207/50000000000000000000000000000000000) (gammaPartial a 33) := by
    have h := rationalBound_add (l := (8342000329787308363798634726319463890491209759/100000000000000000000000000000000000)) (u := (4171000164893654181899317363159731973381274207/50000000000000000000000000000000000)) hs32 ht32 (by norm_num) (by norm_num)
    rw [show (33:ℕ)=32+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht33 : RationalBound (-16071084944837961009460052630528908133714307811/100000000000000000000000000000000000) (-3214216988967592201892010526105781625783777241/20000000000000000000000000000000000) ((-(32:ℝ))^33/(Nat.factorial 33 : ℝ)/(a+33)) := by
    have h := rationalBound_div_shift_neg ha (k := 33) (c := (-21778071482940061661655974875633165533184/4043484860477916195764296875)) (l := (-16071084944837961009460052630528908133714307811/100000000000000000000000000000000000)) (u := (-3214216988967592201892010526105781625783777241/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs34 : RationalBound (-1932271153762663161415354476052361060805774513/25000000000000000000000000000000000) (-7729084615050652645661417904209444182156337791/100000000000000000000000000000000000) (gammaPartial a 34) := by
    have h := rationalBound_add (l := (-1932271153762663161415354476052361060805774513/25000000000000000000000000000000000)) (u := (-7729084615050652645661417904209444182156337791/100000000000000000000000000000000000)) hs33 ht33 (by norm_num) (by norm_num)
    rw [show (34:ℕ)=33+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht34 : RationalBound (14687470271267293271646420278574465179165132439/100000000000000000000000000000000000) (7343735135633646635823210139287232591710359077/50000000000000000000000000000000000) ((-(32:ℝ))^34/(Nat.factorial 34 : ℝ)/(a+34)) := by
    have h := rationalBound_div_shift_pos ha (k := 34) (c := (348449143727040986586495598010130648530944/68739242628124575327993046875)) (l := (14687470271267293271646420278574465179165132439/100000000000000000000000000000000000)) (u := (7343735135633646635823210139287232591710359077/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs35 : RationalBound (6958385656216640625985002374365020935942034387/100000000000000000000000000000000000) (6958385656216640625985002374365021001264380363/100000000000000000000000000000000000) (gammaPartial a 35) := by
    have h := rationalBound_add (l := (6958385656216640625985002374365020935942034387/100000000000000000000000000000000000)) (u := (6958385656216640625985002374365021001264380363/100000000000000000000000000000000000)) hs34 ht34 (by norm_num) (by norm_num)
    rw [show (35:ℕ)=34+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht35 : RationalBound (-407825564126809077862402161622539435064938149/3125000000000000000000000000000000) (-652520902602894524579843458596063095920161653/5000000000000000000000000000000000) ((-(32:ℝ))^35/(Nat.factorial 35 : ℝ)/(a+35)) := by
    have h := rationalBound_div_shift_neg ha (k := 35) (c := (-11150372599265311570767859136324180752990208/2405873491984360136479756640625)) (l := (-407825564126809077862402161622539435064938149/3125000000000000000000000000000000)) (u := (-652520902602894524579843458596063095920161653/5000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs36 : RationalBound (-6092032395841249865611866797556240986135986381/100000000000000000000000000000000000) (-6092032395841249865611866797556240917138852697/100000000000000000000000000000000000) (gammaPartial a 36) := by
    have h := rationalBound_add (l := (-6092032395841249865611866797556240986135986381/100000000000000000000000000000000000)) (u := (-6092032395841249865611866797556240917138852697/100000000000000000000000000000000000)) hs35 ht35 (by norm_num) (by norm_num)
    rw [show (36:ℕ)=35+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht36 : RationalBound (5641334888839269145433996388161487328319309789/50000000000000000000000000000000000) (1410333722209817286358499097040371832466078519/12500000000000000000000000000000000) ((-(32:ℝ))^36/(Nat.factorial 36 : ℝ)/(a+36)) := by
    have h := rationalBound_div_shift_pos ha (k := 36) (c := (89202980794122492566142873090593446023921664/21652861427859241228317809765625)) (l := (5641334888839269145433996388161487328319309789/50000000000000000000000000000000000)) (u := (1410333722209817286358499097040371832466078519/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs37 : RationalBound (5190637381837288425256125978766733670502633197/100000000000000000000000000000000000) (1038127476367457685051225195753346748517955091/20000000000000000000000000000000000) (gammaPartial a 37) := by
    have h := rationalBound_add (l := (5190637381837288425256125978766733670502633197/100000000000000000000000000000000000)) (u := (1038127476367457685051225195753346748517955091/20000000000000000000000000000000000)) hs36 ht36 (by norm_num) (by norm_num)
    rw [show (37:ℕ)=36+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht37 : RationalBound (-4748932324926253842555760170490470035786582031/50000000000000000000000000000000000) (-1187233081231563460638940042622617508630163051/12500000000000000000000000000000000) ((-(32:ℝ))^37/(Nat.factorial 37 : ℝ)/(a+37)) := by
    have h := rationalBound_div_shift_neg ha (k := 37) (c := (-2854495385411919762116571938898990272765493248/801155872830791925447758961328125)) (l := (-4748932324926253842555760170490470035786582031/50000000000000000000000000000000000)) (u := (-1187233081231563460638940042622617508630163051/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs38 : RationalBound (-861445453603043851971078872442841280214106173/20000000000000000000000000000000000) (-4307227268015219259855394362214206326451528953/100000000000000000000000000000000000) (gammaPartial a 38) := by
    have h := rationalBound_add (l := (-861445453603043851971078872442841280214106173/20000000000000000000000000000000000)) (u := (-4307227268015219259855394362214206326451528953/100000000000000000000000000000000000)) hs37 ht37 (by norm_num) (by norm_num)
    rw [show (38:ℕ)=37+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht38 : RationalBound (3895264276416008714218027851987729127854552271/50000000000000000000000000000000000) (7790528552832017428436055703975458257731914771/100000000000000000000000000000000000) ((-(32:ℝ))^38/(Nat.factorial 38 : ℝ)/(a+38)) := by
    have h := rationalBound_div_shift_pos ha (k := 38) (c := (45671926166590716193865151022383844364247891968/15221961583785046583507420265234375)) (l := (3895264276416008714218027851987729127854552271/50000000000000000000000000000000000)) (u := (7790528552832017428436055703975458257731914771/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs39 : RationalBound (3483301284816798168580661341761251854638573677/100000000000000000000000000000000000) (1741650642408399084290330670880625965640192909/50000000000000000000000000000000000) (gammaPartial a 39) := by
    have h := rationalBound_add (l := (3483301284816798168580661341761251854638573677/100000000000000000000000000000000000)) (u := (1741650642408399084290330670880625965640192909/50000000000000000000000000000000000)) hs38 ht38 (by norm_num) (by norm_num)
    rw [show (39:ℕ)=38+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht39 : RationalBound (-6230454837170209726922960569364719419149036229/100000000000000000000000000000000000) (-389403427323138107932685035585294963598265033/6250000000000000000000000000000000) ((-(32:ℝ))^39/(Nat.factorial 39 : ℝ)/(a+39)) := by
    have h := rationalBound_div_shift_neg ha (k := 39) (c := (-1461501637330902918203684832716283019655932542976/593656501767616816756789390344140625)) (l := (-6230454837170209726922960569364719419149036229/100000000000000000000000000000000000)) (u := (-389403427323138107932685035585294963598265033/6250000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs40 : RationalBound (-343394194044176444792787403450433445563807819/12500000000000000000000000000000000) (-274715355235341155834229922760346748629185471/10000000000000000000000000000000000) (gammaPartial a 40) := by
    have h := rationalBound_add (l := (-343394194044176444792787403450433445563807819/12500000000000000000000000000000000)) (u := (-274715355235341155834229922760346748629185471/10000000000000000000000000000000000)) hs39 ht39 (by norm_num) (by norm_num)
    rw [show (40:ℕ)=39+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht40 : RationalBound (2430666921125289947147696725150937672367708551/50000000000000000000000000000000000) (972266768450115978859078690060375069187069927/20000000000000000000000000000000000) ((-(32:ℝ))^40/(Nat.factorial 40 : ℝ)/(a+40)) := by
    have h := rationalBound_div_shift_pos ha (k := 40) (c := (5846006549323611672814739330865132078623730171904/2968282508838084083783946951720703125)) (l := (2430666921125289947147696725150937672367708551/50000000000000000000000000000000000)) (u := (972266768450115978859078690060375069187069927/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs41 : RationalBound (42283605797943366719061884453968155604499091/2000000000000000000000000000000000) (84567211595886733438123768907936314385739797/4000000000000000000000000000000000) (gammaPartial a 41) := by
    have h := rationalBound_add (l := (42283605797943366719061884453968155604499091/2000000000000000000000000000000000)) (u := (84567211595886733438123768907936314385739797/4000000000000000000000000000000000)) hs40 ht40 (by norm_num) (by norm_num)
    rw [show (41:ℕ)=40+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht41 : RationalBound (-3702814485729204625284849241710350821983360779/100000000000000000000000000000000000) (-3702814485729204625284849241710350821091404181/100000000000000000000000000000000000) ((-(32:ℝ))^41/(Nat.factorial 41 : ℝ)/(a+41)) := by
    have h := rationalBound_div_shift_neg ha (k := 41) (c := (-187072209578355573530071658587684226515959365500928/121699582862361447435141825020548828125)) (l := (-3702814485729204625284849241710350821983360779/100000000000000000000000000000000000)) (u := (-3702814485729204625284849241710350821091404181/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs42 : RationalBound (-1588634195832036289331755019011943041758406229/100000000000000000000000000000000000) (-198579274479004536166469377376492870180988657/12500000000000000000000000000000000) (gammaPartial a 42) := by
    have h := rationalBound_add (l := (-1588634195832036289331755019011943041758406229/100000000000000000000000000000000000)) (u := (-198579274479004536166469377376492870180988657/12500000000000000000000000000000000)) hs41 ht41 (by norm_num) (by norm_num)
    rw [show (42:ℕ)=41+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht42 : RationalBound (1377415956677396032117980507498519247066424349/50000000000000000000000000000000000) (34435398916934900802949512687462981184760503/1250000000000000000000000000000000) ((-(32:ℝ))^42/(Nat.factorial 42 : ℝ)/(a+42)) := by
    have h := rationalBound_div_shift_pos ha (k := 42) (c := (2993155353253689176481146537402947624255349848014848/2555691240109590396137978325431525390625)) (l := (1377415956677396032117980507498519247066424349/50000000000000000000000000000000000)) (u := (34435398916934900802949512687462981184760503/1250000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs43 : RationalBound (1166197717522755774904205995985095452374442469/100000000000000000000000000000000000) (145774714690344471863025749498136941666616373/12500000000000000000000000000000000) (gammaPartial a 43) := by
    have h := rationalBound_add (l := (1166197717522755774904205995985095452374442469/100000000000000000000000000000000000)) (u := (145774714690344471863025749498136941666616373/12500000000000000000000000000000000)) hs42 ht42 (by norm_num) (by norm_num)
    rw [show (43:ℕ)=42+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht43 : RationalBound (-500748267248457341632519029063401841714853639/25000000000000000000000000000000000) (-400598613798765873306015223250721473279819621/20000000000000000000000000000000000) ((-(32:ℝ))^43/(Nat.factorial 43 : ℝ)/(a+43)) := by
    have h := rationalBound_div_shift_neg ha (k := 43) (c := (-95780971304118053647396689196894323976171195136475136/109894723324712387033933067993555591796875)) (l := (-500748267248457341632519029063401841714853639/25000000000000000000000000000000000)) (u := (-400598613798765873306015223250721473279819621/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs44 : RationalBound (-836795351471073591625870120268511914484972087/100000000000000000000000000000000000) (-836795351471073591625870120268511833066167121/100000000000000000000000000000000000) (gammaPartial a 44) := by
    have h := rationalBound_add (l := (-836795351471073591625870120268511914484972087/100000000000000000000000000000000000)) (u := (-836795351471073591625870120268511833066167121/100000000000000000000000000000000000)) hs43 ht43 (by norm_num) (by norm_num)
    rw [show (44:ℕ)=43+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht44 : RationalBound (1423996750298440741721101880922901050172271549/100000000000000000000000000000000000) (711998375149220370860550940461450525246087269/50000000000000000000000000000000000) ((-(32:ℝ))^44/(Nat.factorial 44 : ℝ)/(a+44)) := by
    have h := rationalBound_div_shift_pos ha (k := 44) (c := (766247770432944429179173513575154591809369561091801088/1208841956571836257373263747929111509765625)) (l := (1423996750298440741721101880922901050172271549/100000000000000000000000000000000000)) (u := (711998375149220370860550940461450525246087269/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs45 : RationalBound (293600699413683575047615880327194567843649731/50000000000000000000000000000000000) (587201398827367150095231760654389217426007417/100000000000000000000000000000000000) (gammaPartial a 45) := by
    have h := rationalBound_add (l := (293600699413683575047615880327194567843649731/50000000000000000000000000000000000)) (u := (587201398827367150095231760654389217426007417/100000000000000000000000000000000000)) hs44 ht44 (by norm_num) (by norm_num)
    rw [show (45:ℕ)=44+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht45 : RationalBound (-15474548089046784662063551904244179471869931/1562500000000000000000000000000000) (-990371077698994218372067321871627485982075661/100000000000000000000000000000000000) ((-(32:ℝ))^45/(Nat.factorial 45 : ℝ)/(a+45)) := by
    have h := rationalBound_div_shift_neg ha (k := 45) (c := (-24519928653854221733733552434404946937899825954937634816/54397888045732631581796868656810017939453125)) (l := (-15474548089046784662063551904244179471869931/1562500000000000000000000000000000)) (u := (-990371077698994218372067321871627485982075661/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs46 : RationalBound (-201584839435813534138417780608619175256188061/50000000000000000000000000000000000) (-100792419717906767069208890304309567139017061/25000000000000000000000000000000000) (gammaPartial a 46) := by
    have h := rationalBound_add (l := (-201584839435813534138417780608619175256188061/50000000000000000000000000000000000)) (u := (-100792419717906767069208890304309567139017061/25000000000000000000000000000000000)) hs45 ht45 (by norm_num) (by norm_num)
    rw [show (46:ℕ)=45+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht46 : RationalBound (674141848774274769642365186094143605039412117/100000000000000000000000000000000000) (134828369754854953928473037218828721036869423/20000000000000000000000000000000000) ((-(32:ℝ))^46/(Nat.factorial 46 : ℝ)/(a+46)) := by
    have h := rationalBound_div_shift_pos ha (k := 46) (c := (392318858461667547739736838950479151006397215279002157056/1251151425051850526381327979106630412607421875)) (l := (674141848774274769642365186094143605039412117/100000000000000000000000000000000000)) (u := (134828369754854953928473037218828721036869423/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs47 : RationalBound (54194433980529540273105924975381050905407199/20000000000000000000000000000000000) (270972169902647701365529624876905336628278871/100000000000000000000000000000000000) (gammaPartial a 47) := by
    have h := rationalBound_add (l := (54194433980529540273105924975381050905407199/20000000000000000000000000000000000)) (u := (270972169902647701365529624876905336628278871/100000000000000000000000000000000000)) hs46 ht46 (by norm_num) (by norm_num)
    rw [show (47:ℕ)=46+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht47 : RationalBound (-449329967241284384288906038101072862762582643/100000000000000000000000000000000000) (-112332491810321096072226509525268215667003381/25000000000000000000000000000000000) ((-(32:ℝ))^47/(Nat.factorial 47 : ℝ)/(a+47)) := by
    have h := rationalBound_div_shift_neg ha (k := 47) (c := (-12554203470773361527671578846415332832204710888928069025792/58804116977436974739922415018011629392548828125)) (l := (-449329967241284384288906038101072862762582643/100000000000000000000000000000000000)) (u := (-112332491810321096072226509525268215667003381/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs48 : RationalBound (-22294724667329585365422051653020951029443331/12500000000000000000000000000000000) (-178357797338636682923376413224167526039734653/100000000000000000000000000000000000) (gammaPartial a 48) := by
    have h := rationalBound_add (l := (-22294724667329585365422051653020951029443331/12500000000000000000000000000000000)) (u := (-178357797338636682923376413224167526039734653/100000000000000000000000000000000000)) hs47 ht47 (by norm_num) (by norm_num)
    rw [show (48:ℕ)=47+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht48 : RationalBound (293378659667204361309156100508821315284733353/100000000000000000000000000000000000) (293378659667204361309156100508821315345207099/100000000000000000000000000000000000) ((-(32:ℝ))^48/(Nat.factorial 48 : ℝ)/(a+48)) := by
    have h := rationalBound_div_shift_pos ha (k := 48) (c := (25108406941546723055343157692830665664409421777856138051584/176412350932310924219767245054034888177646484375)) (l := (293378659667204361309156100508821315284733353/100000000000000000000000000000000000)) (u := (293378659667204361309156100508821315345207099/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs49 : RationalBound (23004172465713535677155937456930741409837341/20000000000000000000000000000000000) (57510431164283839192889843642326894652736223/50000000000000000000000000000000000) (gammaPartial a 49) := by
    have h := rationalBound_add (l := (23004172465713535677155937456930741409837341/20000000000000000000000000000000000)) (u := (57510431164283839192889843642326894652736223/50000000000000000000000000000000000)) hs48 ht48 (by norm_num) (by norm_num)
    rw [show (49:ℕ)=48+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht49 : RationalBound (-187724683257982957452615618259947620488195581/100000000000000000000000000000000000) (-187724683257982957452615618259947620450281659/100000000000000000000000000000000000) ((-(32:ℝ))^49/(Nat.factorial 49 : ℝ)/(a+49)) := by
    have h := rationalBound_div_shift_neg ha (k := 49) (c := (-803469022129495137770981046170581301261101496891396417650688/8644205195683235286768595007647709520704677734375)) (l := (-187724683257982957452615618259947620488195581/100000000000000000000000000000000000)) (u := (-187724683257982957452615618259947620450281659/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs50 : RationalBound (-18175955232353819766708982743823478359752219/25000000000000000000000000000000000) (-72703820929415279066835930975293831144809213/100000000000000000000000000000000000) (gammaPartial a 50) := by
    have h := rationalBound_add (l := (-18175955232353819766708982743823478359752219/25000000000000000000000000000000000)) (u := (-72703820929415279066835930975293831144809213/100000000000000000000000000000000000)) hs49 ht49 (by norm_num) (by norm_num)
    rw [show (50:ℕ)=49+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht50 : RationalBound (5888267149058749753137906556756645817962873/5000000000000000000000000000000000) (29441335745293748765689532783783229095642787/25000000000000000000000000000000000) ((-(32:ℝ))^50/(Nat.factorial 50 : ℝ)/(a+50)) := by
    have h := rationalBound_div_shift_pos ha (k := 50) (c := (12855504354071922204335696738729300820177623950262342682411008/216105129892080882169214875191192738017616943359375)) (l := (5888267149058749753137906556756645817962873/5000000000000000000000000000000000)) (u := (29441335745293748765689532783783229095642787/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs51 : RationalBound (5632690256469964499490275019979875365031073/12500000000000000000000000000000000) (9012304410351943199184440031967817047552387/20000000000000000000000000000000000) (gammaPartial a 51) := by
    have h := rationalBound_add (l := (5632690256469964499490275019979875365031073/12500000000000000000000000000000000)) (u := (9012304410351943199184440031967817047552387/20000000000000000000000000000000000)) hs50 ht50 (by norm_num) (by norm_num)
    rw [show (51:ℕ)=50+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht51 : RationalBound (-9057194652537594110816773497641026875414899/12500000000000000000000000000000000) (-3622877861015037644326709399056410749462671/5000000000000000000000000000000000) ((-(32:ℝ))^51/(Nat.factorial 51 : ℝ)/(a+51)) := by
    have h := rationalBound_div_shift_neg ha (k := 51) (c := (-411376139330301510538742295639337626245683966408394965837152256/11021361624496124990629958634750829638898464111328125)) (l := (-9057194652537594110816773497641026875414899/12500000000000000000000000000000000)) (u := (-3622877861015037644326709399056410749462671/5000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs52 : RationalBound (-1712252198033814805663249238830575755191913/6250000000000000000000000000000000) (-5479207033708207378122397564257825950298297/20000000000000000000000000000000000) (gammaPartial a 52) := by
    have h := rationalBound_add (l := (-1712252198033814805663249238830575755191913/6250000000000000000000000000000000)) (u := (-5479207033708207378122397564257825950298297/20000000000000000000000000000000000)) hs51 ht51 (by norm_num) (by norm_num)
    rw [show (52:ℕ)=51+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht52 : RationalBound (43740163241869004246919422410324971087286109/100000000000000000000000000000000000) (10935040810467251061729855602581242773903861/25000000000000000000000000000000000) ((-(32:ℝ))^52/(Nat.factorial 52 : ℝ)/(a+52)) := by
    have h := rationalBound_div_shift_pos ha (k := 52) (c := (3291009114642412084309938365114701009965471731267159726697218048/143277701118449624878189462251760785305680033447265625)) (l := (43740163241869004246919422410324971087286109/100000000000000000000000000000000000)) (u := (10935040810467251061729855602581242773903861/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs53 : RationalBound (16344128073327967356307434589035759004215501/100000000000000000000000000000000000) (16344128073327967356307434589035841344123959/100000000000000000000000000000000000) (gammaPartial a 53) := by
    have h := rationalBound_add (l := (16344128073327967356307434589035759004215501/100000000000000000000000000000000000)) (u := (16344128073327967356307434589035841344123959/100000000000000000000000000000000000)) hs52 ht52 (by norm_num) (by norm_num)
    rw [show (53:ℕ)=52+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht53 : RationalBound (-25915649639975195978079115363633030551085561/100000000000000000000000000000000000) (-12957824819987597989039557681816515273121363/50000000000000000000000000000000000) ((-(32:ℝ))^53/(Nat.factorial 53 : ℝ)/(a+53)) := by
    have h := rationalBound_div_shift_neg ha (k := 53) (c := (-105312291668557186697918027683670432318895095400549111254310977536/7593718159277830118544041499343321621201041772705078125)) (l := (-25915649639975195978079115363633030551085561/100000000000000000000000000000000000)) (u := (-12957824819987597989039557681816515273121363/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs54 : RationalBound (-478576078332361431088584038729863577343503/5000000000000000000000000000000000) (-9571521566647228621771680774597189202118767/100000000000000000000000000000000000) (gammaPartial a 54) := by
    have h := rationalBound_add (l := (-478576078332361431088584038729863577343503/5000000000000000000000000000000000)) (u := (-9571521566647228621771680774597189202118767/100000000000000000000000000000000000)) hs53 ht53 (by norm_num) (by norm_num)
    rw [show (54:ℕ)=53+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht54 : RationalBound (15075703680066738130547240530339712991962921/100000000000000000000000000000000000) (15075703680066738130547240530339712994728427/100000000000000000000000000000000000) ((-(32:ℝ))^54/(Nat.factorial 54 : ℝ)/(a+54)) := by
    have h := rationalBound_div_shift_pos ha (k := 54) (c := (1684996666696914987166688442938726917102321526408785780068975640576/205030390300501413200689120482269683772428127863037109375)) (l := (15075703680066738130547240530339712991962921/100000000000000000000000000000000000)) (u := (15075703680066738130547240530339712994728427/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs55 : RationalBound (5504182113419509508775559755742441445092861/100000000000000000000000000000000000) (275209105670975475438777987787126189630483/5000000000000000000000000000000000) (gammaPartial a 55) := by
    have h := rationalBound_add (l := (5504182113419509508775559755742441445092861/100000000000000000000000000000000000)) (u := (275209105670975475438777987787126189630483/5000000000000000000000000000000000)) hs54 ht54 (by norm_num) (by norm_num)
    rw [show (55:ℕ)=54+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht55 : RationalBound (-1722662971792337484424589921934708577885789/20000000000000000000000000000000000) (-8613314858961687422122949609673542887877369/100000000000000000000000000000000000) ((-(32:ℝ))^55/(Nat.factorial 55 : ℝ)/(a+55)) := by
    have h := rationalBound_div_shift_neg ha (k := 55) (c := (-53919893334301279589334030174039261347274288845081144962207220498432/11276671466527577726037901626524832607483547032467041015625)) (l := (-1722662971792337484424589921934708577885789/20000000000000000000000000000000000)) (u := (-8613314858961687422122949609673542887877369/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs56 : RationalBound (-777283186385544478336847463482775361084021/25000000000000000000000000000000000) (-3109132745542177913347389853931019095267709/100000000000000000000000000000000000) (gammaPartial a 56) := by
    have h := rationalBound_add (l := (-777283186385544478336847463482775361084021/25000000000000000000000000000000000)) (u := (-3109132745542177913347389853931019095267709/100000000000000000000000000000000000)) hs55 ht55 (by norm_num) (by norm_num)
    rw [show (56:ℕ)=55+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht56 : RationalBound (2417400839162255043896672534264496616935673/50000000000000000000000000000000000) (4834801678324510087793345068528993234726861/100000000000000000000000000000000000) ((-(32:ℝ))^56/(Nat.factorial 56 : ℝ)/(a+56)) := by
    have h := rationalBound_div_shift_pos ha (k := 56) (c := (215679573337205118357336120696157045389097155380324579848828881993728/78936700265693044082265311385673828252384829227269287109375)) (l := (2417400839162255043896672534264496616935673/50000000000000000000000000000000000)) (u := (4834801678324510087793345068528993234726861/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs57 : RationalBound (862834466391166087222977607298945894767631/50000000000000000000000000000000000) (107854308298895760902872200912373383716197/6250000000000000000000000000000000) (gammaPartial a 57) := by
    have h := rationalBound_add (l := (862834466391166087222977607298945894767631/50000000000000000000000000000000000)) (u := (107854308298895760902872200912373383716197/6250000000000000000000000000000000)) hs56 ht56 (by norm_num) (by norm_num)
    rw [show (57:ℕ)=56+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht57 : RationalBound (-1333540421438481734437084919338764171143661/50000000000000000000000000000000000) (-2667080842876963468874169838677528341823589/100000000000000000000000000000000000) ((-(32:ℝ))^57/(Nat.factorial 57 : ℝ)/(a+57)) := by
    have h := rationalBound_div_shift_neg ha (k := 57) (c := (-6901746346790563787434755862277025452451108972170386555162524223799296/4499391915144503512689122748983408210385935265954349365234375)) (l := (-1333540421438481734437084919338764171143661/50000000000000000000000000000000000)) (u := (-2667080842876963468874169838677528341823589/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs58 : RationalBound (-47070595504731564721410731203981827637603/5000000000000000000000000000000000) (-941411910094631294428214624079554202364437/100000000000000000000000000000000000) (gammaPartial a 58) := by
    have h := rationalBound_add (l := (-47070595504731564721410731203981827637603/5000000000000000000000000000000000)) (u := (-941411910094631294428214624079554202364437/100000000000000000000000000000000000)) hs57 ht57 (by norm_num) (by norm_num)
    rw [show (58:ℕ)=57+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht58 : RationalBound (180793113979744961789885942681902918019073/12500000000000000000000000000000000) (1446344911837959694319087541455223344399767/100000000000000000000000000000000000) ((-(32:ℝ))^58/(Nat.factorial 58 : ℝ)/(a+58)) := by
    have h := rationalBound_div_shift_pos ha (k := 58) (c := (110427941548649020598956093796432407239217743554726184882600387580788736/130482365539190601867984559720518838101192122712676131591796875)) (l := (180793113979744961789885942681902918019073/12500000000000000000000000000000000)) (u := (1446344911837959694319087541455223344399767/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs59 : RationalBound (126233250435832099972718229343896697850131/25000000000000000000000000000000000) (50493300174332839989087291737566914203533/10000000000000000000000000000000000) (gammaPartial a 59) := by
    have h := rationalBound_add (l := (126233250435832099972718229343896697850131/25000000000000000000000000000000000)) (u := (50493300174332839989087291737566914203533/10000000000000000000000000000000000)) hs58 ht58 (by norm_num) (by norm_num)
    rw [show (59:ℕ)=58+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht59 : RationalBound (-385638525947188588240377019687979264856807/50000000000000000000000000000000000) (-48204815743398573530047127460997408099001/6250000000000000000000000000000000) ((-(32:ℝ))^59/(Nat.factorial 59 : ℝ)/(a+59)) := by
    have h := rationalBound_div_shift_neg ha (k := 59) (c := (-3533694129556768659166595001485837031654967793751237916243212402585239552/7698459566812245510211089023510611447970335240047891763916015625)) (l := (-385638525947188588240377019687979264856807/50000000000000000000000000000000000)) (u := (-48204815743398573530047127460997408099001/6250000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs60 : RationalBound (-26634405015104877658988112200037173831309/10000000000000000000000000000000000) (-133172025075524388294940561000144693774343/50000000000000000000000000000000000) (gammaPartial a 60) := by
    have h := rationalBound_add (l := (-26634405015104877658988112200037173831309/10000000000000000000000000000000000)) (u := (-133172025075524388294940561000144693774343/50000000000000000000000000000000000)) hs59 ht59 (by norm_num) (by norm_num)
    rw [show (60:ℕ)=59+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht60 : RationalBound (202275064641720226770771542753243294896967/50000000000000000000000000000000000) (101137532320860113385385771376621647465197/25000000000000000000000000000000000) ((-(32:ℝ))^60/(Nat.factorial 60 : ℝ)/(a+60)) := by
    have h := rationalBound_div_shift_pos ha (k := 60) (c := (28269553036454149273332760011886696253239742350009903329945699220681916416/115476893502183682653166335352659171719555028600718376458740234375)) (l := (202275064641720226770771542753243294896967/50000000000000000000000000000000000)) (u := (101137532320860113385385771376621647465197/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs61 : RationalBound (34551519783097919237915490876528712870211/25000000000000000000000000000000000) (69103039566195838475830981753098601156051/50000000000000000000000000000000000) (gammaPartial a 61) := by
    have h := rationalBound_add (l := (34551519783097919237915490876528712870211/25000000000000000000000000000000000)) (u := (69103039566195838475830981753098601156051/50000000000000000000000000000000000)) hs60 ht60 (by norm_num) (by norm_num)
    rw [show (61:ℕ)=60+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht61 : RationalBound (-208772989177668654545055737733012153435627/100000000000000000000000000000000000) (-104386494588834327272527868866506076700843/50000000000000000000000000000000000) ((-(32:ℝ))^61/(Nat.factorial 61 : ℝ)/(a+61)) := by
    have h := rationalBound_div_shift_neg ha (k := 61) (c := (-904625697166532776746648320380374280103671755200316906558262375061821325312/7044090503633204641843146456512209474892856744643820963983154296875)) (l := (-208772989177668654545055737733012153435627/100000000000000000000000000000000000)) (u := (-104386494588834327272527868866506076700843/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs62 : RationalBound (-70566910045276977593393774226897301954783/100000000000000000000000000000000000) (-4410431877829811099587110889175934443099/6250000000000000000000000000000000) (gammaPartial a 62) := by
    have h := rationalBound_add (l := (-70566910045276977593393774226897301954783/100000000000000000000000000000000000)) (u := (-4410431877829811099587110889175934443099/6250000000000000000000000000000000)) hs61 ht61 (by norm_num) (by norm_num)
    rw [show (62:ℕ)=61+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht62 : RationalBound (26507527355471533695688166290249005922431/25000000000000000000000000000000000) (53015054710943067391376332580498011853343/50000000000000000000000000000000000) ((-(32:ℝ))^62/(Nat.factorial 62 : ℝ)/(a+62)) := by
    have h := rationalBound_div_shift_pos ha (k := 62) (c := (14474011154664524427946373126085988481658748083205070504932198000989141204992/218366805612629343897137540151878493721678559083958449883477783203125)) (l := (26507527355471533695688166290249005922431/25000000000000000000000000000000000)) (u := (53015054710943067391376332580498011853343/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs63 : RationalBound (35463199376609157189358890934098721734941/100000000000000000000000000000000000) (17731599688304578594679445467090536308551/50000000000000000000000000000000000) (gammaPartial a 63) := by
    have h := rationalBound_add (l := (35463199376609157189358890934098721734941/100000000000000000000000000000000000)) (u := (17731599688304578594679445467090536308551/50000000000000000000000000000000000)) hs62 ht62 (by norm_num) (by norm_num)
    rw [show (63:ℕ)=62+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht63 : RationalBound (-26504303752153557759558793174362812659533/50000000000000000000000000000000000) (-53008607504307115519117586348725625310719/100000000000000000000000000000000000) ((-(32:ℝ))^63/(Nat.factorial 63 : ℝ)/(a+63)) := by
    have h := rationalBound_div_shift_neg ha (k := 63) (c := (-463168356949264781694283940034751631413079938662562256157830336031652518559744/13757108753595648665519665029568345104465749222289382342659100341796875)) (l := (-26504303752153557759558793174362812659533/50000000000000000000000000000000000)) (u := (-53008607504307115519117586348725625310719/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs64 : RationalBound (-140363265021583666638069563317015228673/800000000000000000000000000000000) (-17545408127697958329758695414544552693617/100000000000000000000000000000000000) (gammaPartial a 64) := by
    have h := rationalBound_add (l := (-140363265021583666638069563317015228673/800000000000000000000000000000000)) (u := (-17545408127697958329758695414544552693617/100000000000000000000000000000000000)) hs63 ht63 (by norm_num) (by norm_num)
    rw [show (64:ℕ)=63+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  exact hs64

set_option maxHeartbeats 1800000 in
theorem qsiGammaPartialTwoMinusNu96 : RationalBound (14574032124710661397119347528528029/50000000000000000000000000000000000) (29148064249421322794238777407954251/100000000000000000000000000000000000)
    (gammaPartial (2-qsiHankelOrder (1/5)) 96) := by
  let a : ℝ := 2-qsiHankelOrder (1/5)
  have ha : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) a := by
    have h := qsiHankelBenchmark_constants.1
    constructor <;> linarith only [h.1,h.2]
  have hs64 := qsiGammaPartialTwoMinusNu64
  have ht64 : RationalBound (407710462842713513561070388693009996997/1562500000000000000000000000000000) (26093469621933664867908504876352639811853/100000000000000000000000000000000000) ((-(32:ℝ))^64/(Nat.factorial 64 : ℝ)/(a+64)) := by
    have h := rationalBound_div_shift_pos ha (k := 64) (c := (231584178474632390847141970017375815706539969331281128078915168015826259279872/13757108753595648665519665029568345104465749222289382342659100341796875)) (l := (407710462842713513561070388693009996997/1562500000000000000000000000000000)) (u := (26093469621933664867908504876352639811853/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs65 : RationalBound (8548061494235706538149809461725736223683/100000000000000000000000000000000000) (2137015373558926634537452365452021779559/25000000000000000000000000000000000) (gammaPartial a 65) := by
    have h := rationalBound_add (l := (8548061494235706538149809461725736223683/100000000000000000000000000000000000)) (u := (2137015373558926634537452365452021779559/25000000000000000000000000000000000)) hs64 ht64 (by norm_num) (by norm_num)
    rw [show (65:ℕ)=64+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht65 : RationalBound (-2529986705800134185010798232280039635309/20000000000000000000000000000000000) (-12649933529000670925053991161400198174613/100000000000000000000000000000000000) ((-(32:ℝ))^65/(Nat.factorial 65 : ℝ)/(a+65)) := by
    have h := rationalBound_div_shift_neg ha (k := 65) (c := (-7410693711188236507108543040556026102609279018600996098525285376506440296955904/894212068983717163258778226921942431790273699448809852272841522216796875)) (l := (-2529986705800134185010798232280039635309/20000000000000000000000000000000000)) (u := (-12649933529000670925053991161400198174613/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs66 : RationalBound (-2050936017382482193452090849837230976431/50000000000000000000000000000000000) (-4101872034764964386904181699592111056377/100000000000000000000000000000000000) (gammaPartial a 66) := by
    have h := rationalBound_add (l := (-2050936017382482193452090849837230976431/50000000000000000000000000000000000)) (u := (-4101872034764964386904181699592111056377/100000000000000000000000000000000000)) hs65 ht65 (by norm_num) (by norm_num)
    rw [show (66:ℕ)=65+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht66 : RationalBound (1208217916920240374719610878020438408607/20000000000000000000000000000000000) (755136198075150234199756798762774005493/12500000000000000000000000000000000) ((-(32:ℝ))^66/(Nat.factorial 66 : ℝ)/(a+66)) := by
    have h := rationalBound_div_shift_pos ha (k := 66) (c := (118571099379011784113736688648896417641748464297615937576404566024103044751294464/29508998276462666387539681488424100249079032081810725125003770233154296875)) (l := (1208217916920240374719610878020438408607/20000000000000000000000000000000000)) (u := (755136198075150234199756798762774005493/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs67 : RationalBound (1939217549836237486693872690427730090173/100000000000000000000000000000000000) (1939217549836237486693872690510080987567/100000000000000000000000000000000000) (gammaPartial a 67) := by
    have h := rationalBound_add (l := (1939217549836237486693872690427730090173/100000000000000000000000000000000000)) (u := (1939217549836237486693872690510080987567/100000000000000000000000000000000000)) hs66 ht66 (by norm_num) (by norm_num)
    rw [show (67:ℕ)=66+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht67 : RationalBound (-2842559864082798813435106401696715656079/100000000000000000000000000000000000) (-2842559864082798813435106401696715655657/100000000000000000000000000000000000) ((-(32:ℝ))^67/(Nat.factorial 67 : ℝ)/(a+67)) := by
    have h := rationalBound_div_shift_neg ha (k := 67) (c := (-3794275180128377091639574036764685364535950857523710002444946112771297432041422848/1977102884522998647965158659724414716688295149481318583375252605621337890625)) (l := (-2842559864082798813435106401696715656079/100000000000000000000000000000000000)) (u := (-2842559864082798813435106401696715655657/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs68 : RationalBound (-451671157123280663370616855634492782953/50000000000000000000000000000000000) (-90334231424656132674123371118663466809/10000000000000000000000000000000000) (gammaPartial a 68) := by
    have h := rationalBound_add (l := (-451671157123280663370616855634492782953/50000000000000000000000000000000000)) (u := (-90334231424656132674123371118663466809/10000000000000000000000000000000000)) hs67 ht67 (by norm_num) (by norm_num)
    rw [show (68:ℕ)=67+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht68 : RationalBound (329537735499300535910044809935550238117/25000000000000000000000000000000000) (1318150941997202143640179239742200952661/100000000000000000000000000000000000) ((-(32:ℝ))^68/(Nat.factorial 68 : ℝ)/(a+68)) := by
    have h := rationalBound_div_shift_pos ha (k := 68) (c := (30354201441027016733116592294117482916287606860189680019559568902170379456331382784/33610749036890977015407697215315050183701017541182415917379294295562744140625)) (l := (329537735499300535910044809935550238117/25000000000000000000000000000000000)) (u := (1318150941997202143640179239742200952661/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs69 : RationalBound (207404313875320408449472764236607693281/50000000000000000000000000000000000) (414808627750640816898945528555566284571/100000000000000000000000000000000000) (gammaPartial a 69) := by
    have h := rationalBound_add (l := (207404313875320408449472764236607693281/50000000000000000000000000000000000)) (u := (414808627750640816898945528555566284571/100000000000000000000000000000000000)) hs68 ht68 (by norm_num) (by norm_num)
    rw [show (69:ℕ)=68+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht69 : RationalBound (-301261077241806115997373706958964454043/50000000000000000000000000000000000) (-301261077241806115997373706958964453999/50000000000000000000000000000000000) ((-(32:ℝ))^69/(Nat.factorial 69 : ℝ)/(a+69)) := by
    have h := rationalBound_div_shift_neg ha (k := 69) (c := (-971334446112864535459730953411759453321203419526069760625906204869452142602604249088/2319141683545477414063131107856738462675370210341586698299171306393829345703125)) (l := (-301261077241806115997373706958964454043/50000000000000000000000000000000000)) (u := (-301261077241806115997373706958964453999/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs70 : RationalBound (-46928381683242853773950471361178380381/25000000000000000000000000000000000) (-187713526732971415095801885362362623427/100000000000000000000000000000000000) (gammaPartial a 70) := by
    have h := rationalBound_add (l := (-46928381683242853773950471361178380381/25000000000000000000000000000000000)) (u := (-187713526732971415095801885362362623427/100000000000000000000000000000000000)) hs69 ht69 (by norm_num) (by norm_num)
    rw [show (70:ℕ)=69+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht70 : RationalBound (271532509361263379236110462546300186659/100000000000000000000000000000000000) (271532509361263379236110462546300186699/100000000000000000000000000000000000) ((-(32:ℝ))^70/(Nat.factorial 70 : ℝ)/(a+70)) := by
    have h := rationalBound_div_shift_pos ha (k := 70) (c := (15541351137805832567355695254588151253139254712417116170014499277911234281641667985408/81169958924091709492209588774985846193637957361955534440470995723784027099609375)) (l := (271532509361263379236110462546300186659/100000000000000000000000000000000000)) (u := (271532509361263379236110462546300186699/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs71 : RationalBound (16763796525658392828061715420317333027/20000000000000000000000000000000000) (10477372828536495517538572147992195409/12500000000000000000000000000000000) (gammaPartial a 71) := by
    have h := rationalBound_add (l := (16763796525658392828061715420317333027/20000000000000000000000000000000000)) (u := (10477372828536495517538572147992195409/12500000000000000000000000000000000)) hs70 ht70 (by norm_num) (by norm_num)
    rw [show (71:ℕ)=70+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht71 : RationalBound (-60334774787182473137197311883812820741/50000000000000000000000000000000000) (-15083693696795618284299327970953205183/12500000000000000000000000000000000) ((-(32:ℝ))^71/(Nat.factorial 71 : ℝ)/(a+71)) := by
    have h := rationalBound_div_shift_neg ha (k := 71) (c := (-497323236409786642155382248146820840100456150797347717440463976893159497012533375533056/5763067083610511373946880803023995079748294972698842945273440696388665924072265625)) (l := (-60334774787182473137197311883812820741/50000000000000000000000000000000000)) (u := (-15083693696795618284299327970953205183/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs72 : RationalBound (-36850566946072982134086046666038976347/100000000000000000000000000000000000) (-2303160434129561383380377911480504887/6250000000000000000000000000000000) (gammaPartial a 72) := by
    have h := rationalBound_add (l := (-36850566946072982134086046666038976347/100000000000000000000000000000000000)) (u := (-2303160434129561383380377911480504887/6250000000000000000000000000000000)) hs71 ht71 (by norm_num) (by norm_num)
    rw [show (72:ℕ)=71+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht72 : RationalBound (6611413855991634137541509228522136461/12500000000000000000000000000000000) (52891310847933073100332073828177091697/100000000000000000000000000000000000) ((-(32:ℝ))^72/(Nat.factorial 72 : ℝ)/(a+72)) := by
    have h := rationalBound_div_shift_pos ha (k := 72) (c := (1989292945639146568621528992587283360401824603189390869761855907572637988050133502132224/51867603752494602365521927227215955717734654754289586507460966267497993316650390625)) (l := (6611413855991634137541509228522136461/12500000000000000000000000000000000)) (u := (52891310847933073100332073828177091697/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs73 : RationalBound (16040743901860090966246027162138115341/100000000000000000000000000000000000) (3208148780372018193249205448897802701/20000000000000000000000000000000000) (gammaPartial a 73) := by
    have h := rationalBound_add (l := (16040743901860090966246027162138115341/100000000000000000000000000000000000)) (u := (3208148780372018193249205448897802701/20000000000000000000000000000000000)) hs72 ht72 (by norm_num) (by norm_num)
    rw [show (73:ℕ)=72+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht73 : RationalBound (-22869844286895120886490110000654927213/100000000000000000000000000000000000) (-22869844286895120886490110000654927209/100000000000000000000000000000000000) ((-(32:ℝ))^73/(Nat.factorial 73 : ℝ)/(a+73)) := by
    have h := rationalBound_div_shift_neg ha (k := 73) (c := (-63657374260452690195888927762793067532858387302060507832379389042324415617604272068231168/3786335073932105972683100687586764767394629797063139815044650537527353512115478515625)) (l := (-22869844286895120886490110000654927213/100000000000000000000000000000000000)) (u := (-22869844286895120886490110000654927209/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs74 : RationalBound (-213409387032344685007627588703650371/3125000000000000000000000000000000) (-853637548129378740030510344520739213/12500000000000000000000000000000000) (gammaPartial a 74) := by
    have h := rationalBound_add (l := (-213409387032344685007627588703650371/3125000000000000000000000000000000)) (u := (-853637548129378740030510344520739213/12500000000000000000000000000000000)) hs73 ht73 (by norm_num) (by norm_num)
    rw [show (74:ℕ)=73+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht74 : RationalBound (1951387821645836630710342068373703751/20000000000000000000000000000000000) (4878469554114591576775855170934259379/50000000000000000000000000000000000) ((-(32:ℝ))^74/(Nat.factorial 74 : ℝ)/(a+74)) := by
    have h := rationalBound_div_shift_pos ha (k := 74) (c := (1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698688/140094397735487920989274725440710296393601302491336173156652069888512079948272705078125)) (l := (1951387821645836630710342068373703751/20000000000000000000000000000000000)) (u := (4878469554114591576775855170934259379/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs75 : RationalBound (2927838723194153233307627503351706883/100000000000000000000000000000000000) (1463919361597076616653813792851302527/50000000000000000000000000000000000) (gammaPartial a 75) := by
    have h := rationalBound_add (l := (2927838723194153233307627503351706883/100000000000000000000000000000000000)) (u := (1463919361597076616653813792851302527/50000000000000000000000000000000000)) hs74 ht74 (by norm_num) (by norm_num)
    rw [show (75:ℕ)=74+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht75 : RationalBound (-1026957978366899852183450368867825819/25000000000000000000000000000000000) (-2053915956733799704366900737735651637/50000000000000000000000000000000000) ((-(32:ℝ))^75/(Nat.factorial 75 : ℝ)/(a+75)) := by
    have h := rationalBound_div_shift_neg ha (k := 75) (c := (-32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016/10507079830161594074195604408053272229520097686850212986748905241638405996120452880859375)) (l := (-1026957978366899852183450368867825819/25000000000000000000000000000000000)) (u := (-2053915956733799704366900737735651637/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs76 : RationalBound (-1179993190273446175426173972119596393/100000000000000000000000000000000000) (-58999659513672308771308694488434911/5000000000000000000000000000000000) (gammaPartial a 76) := by
    have h := rationalBound_add (l := (-1179993190273446175426173972119596393/100000000000000000000000000000000000)) (u := (-58999659513672308771308694488434911/5000000000000000000000000000000000)) hs75 ht75 (by norm_num) (by norm_num)
    rw [show (76:ℕ)=75+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht76 : RationalBound (853504034437051031933903133524450757/50000000000000000000000000000000000) (341401613774820412773561253409780303/20000000000000000000000000000000000) ((-(32:ℝ))^76/(Nat.factorial 76 : ℝ)/(a+76)) := by
    have h := rationalBound_div_shift_pos ha (k := 76) (c := (260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128/199634516773070287409716483753012172360881856050154046748229199591129713926288604736328125)) (l := (853504034437051031933903133524450757/50000000000000000000000000000000000)) (u := (341401613774820412773561253409780303/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs77 : RationalBound (527014878600655888441632294929305121/100000000000000000000000000000000000) (105402975720131177688326475456040659/20000000000000000000000000000000000) (gammaPartial a 77) := by
    have h := rationalBound_add (l := (527014878600655888441632294929305121/100000000000000000000000000000000000)) (u := (105402975720131177688326475456040659/20000000000000000000000000000000000)) hs76 ht76 (by norm_num) (by norm_num)
    rw [show (77:ℕ)=76+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht77 : RationalBound (-87531738392075354535640629951138313/12500000000000000000000000000000000) (-700253907136602836285125039609106503/100000000000000000000000000000000000) ((-(32:ℝ))^77/(Nat.factorial 77 : ℝ)/(a+77)) := by
    have h := rationalBound_div_shift_neg ha (k := 77) (c := (-8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096/15371857791526412130548169248981937271787902915861861599613648368516987972324222564697265625)) (l := (-87531738392075354535640629951138313/12500000000000000000000000000000000)) (u := (-700253907136602836285125039609106503/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs78 : RationalBound (-173239028535946947843492744679801383/100000000000000000000000000000000000) (-21654878566993368480436582791112901/12500000000000000000000000000000000) (gammaPartial a 78) := by
    have h := rationalBound_add (l := (-173239028535946947843492744679801383/100000000000000000000000000000000000)) (u := (-21654878566993368480436582791112901/12500000000000000000000000000000000)) hs77 ht77 (by norm_num) (by norm_num)
    rw [show (78:ℕ)=77+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht78 : RationalBound (141812307052540327781030148962522489/50000000000000000000000000000000000) (283624614105080655562060297925044979/100000000000000000000000000000000000) ((-(32:ℝ))^78/(Nat.factorial 78 : ℝ)/(a+78)) := by
    have h := rationalBound_div_shift_pos ha (k := 78) (c := (133499189745056880149688856635597007162669032647290798121690100488888732861290034376435130433536/599502453869530073091378600710295553599728213718612602384932286372162530920644680023193359375)) (l := (141812307052540327781030148962522489/50000000000000000000000000000000000)) (u := (283624614105080655562060297925044979/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs79 : RationalBound (22077117113826741543713510649048719/20000000000000000000000000000000000) (110385585569133707718567635596141771/100000000000000000000000000000000000) (gammaPartial a 79) := by
    have h := rationalBound_add (l := (22077117113826741543713510649048719/20000000000000000000000000000000000)) (u := (110385585569133707718567635596141771/100000000000000000000000000000000000)) hs78 ht78 (by norm_num) (by norm_num)
    rw [show (79:ℕ)=78+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht79 : RationalBound (-113441057141738760509766482676282781/100000000000000000000000000000000000) (-5672052857086938025488324133814139/5000000000000000000000000000000000) ((-(32:ℝ))^79/(Nat.factorial 79 : ℝ)/(a+79)) := by
    have h := rationalBound_div_shift_neg ha (k := 79) (c := (-4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924173873152/47360693855692875774218909456113348734378528883770395588409650623400839942730929721832275390625)) (l := (-113441057141738760509766482676282781/100000000000000000000000000000000000)) (u := (-5672052857086938025488324133814139/5000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs80 : RationalBound (-1527735786302526395599464715519593/50000000000000000000000000000000000) (-3055471572605052791198847080141009/100000000000000000000000000000000000) (gammaPartial a 80) := by
    have h := rationalBound_add (l := (-1527735786302526395599464715519593/50000000000000000000000000000000000)) (u := (-3055471572605052791198847080141009/100000000000000000000000000000000000)) hs79 ht79 (by norm_num) (by norm_num)
    rw [show (80:ℕ)=79+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht80 : RationalBound (1120320858794639295650619938231409/2500000000000000000000000000000000) (44812834351785571826024797529256361/100000000000000000000000000000000000) ((-(32:ℝ))^80/(Nat.factorial 80 : ℝ)/(a+80)) := by
    have h := rationalBound_div_shift_pos ha (k := 80) (c := (8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304/236803469278464378871094547280566743671892644418851977942048253117004199713654648609161376953125)) (l := (1120320858794639295650619938231409/2500000000000000000000000000000000)) (u := (44812834351785571826024797529256361/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs81 : RationalBound (20878681389590259517412934049108587/50000000000000000000000000000000000) (5219670347397564879353243806139419/12500000000000000000000000000000000) (gammaPartial a 81) := by
    have h := rationalBound_add (l := (20878681389590259517412934049108587/50000000000000000000000000000000000)) (u := (5219670347397564879353243806139419/12500000000000000000000000000000000)) hs80 ht80 (by norm_num) (by norm_num)
    rw [show (81:ℕ)=80+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht81 : RationalBound (-1092915406598026655653167460585651/6250000000000000000000000000000000) (-3497329301113685298090135873874083/20000000000000000000000000000000000) ((-(32:ℝ))^81/(Nat.factorial 81 : ℝ)/(a+81)) := by
    have h := rationalBound_div_shift_neg ha (k := 81) (c := (-273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881728/19181081011555614688558658329725906237423304197927010213305908502477340176806026537342071533203125)) (l := (-1092915406598026655653167460585651/6250000000000000000000000000000000)) (u := (-3497329301113685298090135873874083/20000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs82 : RationalBound (12135358136806046272187594364423379/50000000000000000000000000000000000) (24270716273612092544375271079744937/100000000000000000000000000000000000) (gammaPartial a 82) := by
    have h := rationalBound_add (l := (12135358136806046272187594364423379/50000000000000000000000000000000000)) (u := (24270716273612092544375271079744937/100000000000000000000000000000000000)) hs81 ht81 (by norm_num) (by norm_num)
    rw [show (82:ℕ)=81+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht82 : RationalBound (1685338688592692958521663461889203/25000000000000000000000000000000000) (6741354754370771834086653847556813/100000000000000000000000000000000000) ((-(32:ℝ))^82/(Nat.factorial 82 : ℝ)/(a+82)) := by
    have h := rationalBound_div_shift_pos ha (k := 82) (c := (4374501449566023848745004454235242730706338861786424872851541212819905998398751846447026354046107648/786424321473780202230904991518762155734355472115007418745542248601570947249047088031024932861328125)) (l := (1685338688592692958521663461889203/25000000000000000000000000000000000)) (u := (6741354754370771834086653847556813/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs83 : RationalBound (3101207102798286437846184257640357/10000000000000000000000000000000000) (124048284111931457513847699709207/400000000000000000000000000000000) (gammaPartial a 83) := by
    have h := rationalBound_add (l := (3101207102798286437846184257640357/10000000000000000000000000000000000)) (u := (124048284111931457513847699709207/400000000000000000000000000000000)) hs82 ht82 (by norm_num) (by norm_num)
    rw [show (83:ℕ)=82+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht83 : RationalBound (-2567954858568025443532273896068431/100000000000000000000000000000000000) (-256795485856802544353227389606843/10000000000000000000000000000000000) ((-(32:ℝ))^83/(Nat.factorial 83 : ℝ)/(a+83)) := by
    have h := rationalBound_div_shift_neg ha (k := 83) (c := (-139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736/65273218682323756785165114296057258925951504185545615755880006633930388621670908306575069427490234375)) (l := (-2567954858568025443532273896068431/100000000000000000000000000000000000)) (u := (-256795485856802544353227389606843/10000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs84 : RationalBound (28444116169414838934929568680335139/100000000000000000000000000000000000) (711102904235370973373241275780833/2500000000000000000000000000000000) (gammaPartial a 84) := by
    have h := rationalBound_add (l := (28444116169414838934929568680335139/100000000000000000000000000000000000)) (u := (711102904235370973373241275780833/2500000000000000000000000000000000)) hs83 ht83 (by norm_num) (by norm_num)
    rw [show (84:ℕ)=83+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht84 : RationalBound (966693209999360847021664913752469/100000000000000000000000000000000000) (96669320999936084702166491375247/10000000000000000000000000000000000) ((-(32:ℝ))^84/(Nat.factorial 84 : ℝ)/(a+84)) := by
    have h := rationalBound_div_shift_pos ha (k := 84) (c := (1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557888/1370737592328798892488467400217202437444981587896457930873480139312538161055089074438076457977294921875)) (l := (966693209999360847021664913752469/100000000000000000000000000000000000)) (u := (96669320999936084702166491375247/10000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs85 : RationalBound (3676351172426774972743904199260951/12500000000000000000000000000000000) (2941080937941419978195131594498579/10000000000000000000000000000000000) (gammaPartial a 85) := by
    have h := rationalBound_add (l := (3676351172426774972743904199260951/12500000000000000000000000000000000)) (u := (2941080937941419978195131594498579/10000000000000000000000000000000000)) hs84 ht84 (by norm_num) (by norm_num)
    rw [show (85:ℕ)=84+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht85 : RationalBound (-71935143715345013058265866073461/20000000000000000000000000000000000) (-44959464822090633161416166295913/12500000000000000000000000000000000) ((-(32:ℝ))^85/(Nat.factorial 85 : ℝ)/(a+85)) := by
    have h := rationalBound_div_shift_neg ha (k := 85) (c := (-35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852416/116512695347947905861519729018462207182823434971198924124245811841565743689682571327236498928070068359375)) (l := (-71935143715345013058265866073461/20000000000000000000000000000000000)) (u := (-44959464822090633161416166295913/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs86 : RationalBound (29051133660837474716659904263720303/100000000000000000000000000000000000) (14525566830418737358329993307309243/50000000000000000000000000000000000) (gammaPartial a 86) := by
    have h := rationalBound_add (l := (29051133660837474716659904263720303/100000000000000000000000000000000000)) (u := (14525566830418737358329993307309243/50000000000000000000000000000000000)) hs85 ht85 (by norm_num) (by norm_num)
    rw [show (86:ℕ)=85+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht86 : RationalBound (132285864743770651183728251103773/100000000000000000000000000000000000) (66142932371885325591864125551887/50000000000000000000000000000000000) ((-(32:ℝ))^86/(Nat.factorial 86 : ℝ)/(a+86)) := by
    have h := rationalBound_div_shift_pos ha (k := 86) (c := (573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638656/5010045899961759952045348347793874908861407703761553737342569909187326978656350567071169453907012939453125)) (l := (132285864743770651183728251103773/100000000000000000000000000000000000)) (u := (66142932371885325591864125551887/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs87 : RationalBound (7295854881395311341960908128706019/25000000000000000000000000000000000) (1459170976279062268392185743286113/5000000000000000000000000000000000) (gammaPartial a 87) := by
    have h := rationalBound_add (l := (7295854881395311341960908128706019/25000000000000000000000000000000000)) (u := (1459170976279062268392185743286113/5000000000000000000000000000000000)) hs86 ht86 (by norm_num) (by norm_num)
    rw [show (87:ℕ)=86+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht87 : RationalBound (-1924035055266117429266383562323/4000000000000000000000000000000000) (-24050438190826467865829794529037/50000000000000000000000000000000000) ((-(32:ℝ))^87/(Nat.factorial 87 : ℝ)/(a+87)) := by
    have h := rationalBound_div_shift_neg ha (k := 87) (c := (-18347988927920572092886567162416695526372519913346248989900710715095383008707878464560148424881005492436992/435873993296673115827945306258067117070942470227255175148803582099297447143102499335191742489910125732421875)) (l := (-1924035055266117429266383562323/4000000000000000000000000000000000)) (u := (-24050438190826467865829794529037/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs88 : RationalBound (29135318649199592432111972925766001/100000000000000000000000000000000000) (14567659324599796216056027638332093/50000000000000000000000000000000000) (gammaPartial a 88) := by
    have h := rationalBound_add (l := (29135318649199592432111972925766001/100000000000000000000000000000000000)) (u := (14567659324599796216056027638332093/50000000000000000000000000000000000)) hs87 ht87 (by norm_num) (by norm_num)
    rw [show (88:ℕ)=87+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht88 : RationalBound (4323404172190268411818546843103/25000000000000000000000000000000000) (17293616688761073647274187372413/100000000000000000000000000000000000) ((-(32:ℝ))^88/(Nat.factorial 88 : ℝ)/(a+88)) := by
    have h := rationalBound_div_shift_pos ha (k := 88) (c := (73391955711682288371546268649666782105490079653384995959602842860381532034831513858240593699524021969747968/4794613926263404274107398368838738287780367172499806926636839403092271918574127492687109167389011383056640625)) (l := (4323404172190268411818546843103/25000000000000000000000000000000000)) (u := (17293616688761073647274187372413/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs89 : RationalBound (29152612265888353505759247113138413/100000000000000000000000000000000000) (29152612265888353505759329464036599/100000000000000000000000000000000000) (gammaPartial a 89) := by
    have h := rationalBound_add (l := (29152612265888353505759247113138413/100000000000000000000000000000000000)) (u := (29152612265888353505759329464036599/100000000000000000000000000000000000)) hs88 ht88 (by norm_num) (by norm_num)
    rw [show (89:ℕ)=88+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht89 : RationalBound (-6148465917074052859941526102107/100000000000000000000000000000000000) (-3074232958537026429970763051053/50000000000000000000000000000000000) ((-(32:ℝ))^89/(Nat.factorial 89 : ℝ)/(a+89)) := by
    have h := rationalBound_div_shift_neg ha (k := 89) (c := (-2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934976/426720639437442980395558454826647707612452678352482816470678706875212200753097346849152715897622013092041015625)) (l := (-6148465917074052859941526102107/100000000000000000000000000000000000)) (u := (-3074232958537026429970763051053/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs90 : RationalBound (14573231899985639726449652793518153/50000000000000000000000000000000000) (29146463799971279452899387937934493/100000000000000000000000000000000000) (gammaPartial a 90) := by
    have h := rationalBound_add (l := (14573231899985639726449652793518153/50000000000000000000000000000000000)) (u := (29146463799971279452899387937934493/100000000000000000000000000000000000)) hs89 ht89 (by norm_num) (by norm_num)
    rw [show (90:ℕ)=89+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht90 : RationalBound (2161968753766057016409452111187/100000000000000000000000000000000000) (540492188441514254102363027797/25000000000000000000000000000000000) ((-(32:ℝ))^90/(Nat.factorial 90 : ℝ)/(a+90)) := by
    have h := rationalBound_div_shift_pos ha (k := 90) (c := (37576681324381331646231689548629392438010920782533117931316655544515344401833735095419183974156299248510959616/19202428774684934117800130467199146842560370525861726741180541809384549033889380608211872215392990589141845703125)) (l := (2161968753766057016409452111187/100000000000000000000000000000000000)) (u := (540492188441514254102363027797/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs91 : RationalBound (29148625768725045509915715039147493/100000000000000000000000000000000000) (29148625768725045509915797390045681/100000000000000000000000000000000000) (gammaPartial a 91) := by
    have h := rationalBound_add (l := (29148625768725045509915715039147493/100000000000000000000000000000000000)) (u := (29148625768725045509915797390045681/100000000000000000000000000000000000)) hs90 ht90 (by norm_num) (by norm_num)
    rw [show (91:ℕ)=90+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht91 : RationalBound (-150389038274053836274750934783/20000000000000000000000000000000000) (-375972595685134590686877336957/50000000000000000000000000000000000) ((-(32:ℝ))^91/(Nat.factorial 91 : ℝ)/(a+91)) := by
    have h := rationalBound_div_shift_neg ha (k := 91) (c := (-1202453802380202612679414065556140558016349465041059773802132977424491020858679523053413887173001575952350707712/1747421018496329004719811872515122362672993717853417133447429304653993962083933635347280371600762143611907958984375)) (l := (-150389038274053836274750934783/20000000000000000000000000000000000)) (u := (-375972595685134590686877336957/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs92 : RationalBound (14573936911766837620367170642236789/50000000000000000000000000000000000) (29147873823533675240734423635371767/100000000000000000000000000000000000) (gammaPartial a 92) := by
    have h := rationalBound_add (l := (14573936911766837620367170642236789/50000000000000000000000000000000000)) (u := (29147873823533675240734423635371767/100000000000000000000000000000000000)) hs91 ht91 (by norm_num) (by norm_num)
    rw [show (92:ℕ)=91+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht92 : RationalBound (258719036875847903168675586897/100000000000000000000000000000000000) (129359518437923951584337793449/50000000000000000000000000000000000) ((-(32:ℝ))^92/(Nat.factorial 92 : ℝ)/(a+92)) := by
    have h := rationalBound_div_shift_pos ha (k := 92) (c := (9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661696/40190683425415567108555673067847814341478855510628594069290874007041861127930473612987448546817529303073883056640625)) (l := (258719036875847903168675586897/100000000000000000000000000000000000)) (u := (129359518437923951584337793449/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs93 : RationalBound (1165925301702822043545500398402419/4000000000000000000000000000000000) (5829626508514110217727518462191733/20000000000000000000000000000000000) (gammaPartial a 93) := by
    have h := rationalBound_add (l := (1165925301702822043545500398402419/4000000000000000000000000000000000)) (u := (5829626508514110217727518462191733/20000000000000000000000000000000000)) hs92 ht92 (by norm_num) (by norm_num)
    rw [show (93:ℕ)=92+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht93 : RationalBound (-17613927546071941438577355213/20000000000000000000000000000000000) (-344022022384217606222213969/390625000000000000000000000000000) ((-(32:ℝ))^93/(Nat.factorial 93 : ℝ)/(a+93)) := by
    have h := rationalBound_div_shift_neg ha (k := 93) (c := (-307828173409331868845930000782371982852185463050511302093346042220669701339821957901673955116288403443801781174272/3737733558563647741095677595309846733757533562488459248444051282654893084897534046007832714854030225185871124267578125)) (l := (-17613927546071941438577355213/20000000000000000000000000000000000)) (u := (-344022022384217606222213969/390625000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs94 : RationalBound (2914804447293282072893031707328441/10000000000000000000000000000000000) (29148044472932820728930399424182601/100000000000000000000000000000000000) (gammaPartial a 94) := by
    have h := rationalBound_add (l := (2914804447293282072893031707328441/10000000000000000000000000000000000)) (u := (29148044472932820728930399424182601/100000000000000000000000000000000000)) hs93 ht93 (by norm_num) (by norm_num)
    rw [show (94:ℕ)=93+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht94 : RationalBound (14831968673275949042135619199/50000000000000000000000000000000000) (29663937346551898084271238399/100000000000000000000000000000000000) ((-(32:ℝ))^94/(Nat.factorial 94 : ℝ)/(a+94)) := by
    have h := rationalBound_div_shift_pos ha (k := 94) (c := (4925250774549309901534880012517951725634967408808180833493536675530715221437151326426783281860614455100828498788352/175673477252491443831496846979562796486604077436957584676870410284779974990184100162368137598139420583735942840576171875)) (l := (14831968673275949042135619199/50000000000000000000000000000000000)) (u := (29663937346551898084271238399/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs95 : RationalBound (3643509267108770910103550168065351/12500000000000000000000000000000000) (29148074136870167280828483695421/100000000000000000000000000000000) (gammaPartial a 95) := by
    have h := rationalBound_add (l := (3643509267108770910103550168065351/12500000000000000000000000000000000)) (u := (29148074136870167280828483695421/100000000000000000000000000000000)) hs94 ht94 (by norm_num) (by norm_num)
    rw [show (95:ℕ)=94+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht95 : RationalBound (-39549795377946358825149867/400000000000000000000000000000000) (-9887448844486589706287466749/100000000000000000000000000000000000) ((-(32:ℝ))^95/(Nat.factorial 95 : ℝ)/(a+95)) := by
    have h := rationalBound_div_shift_neg ha (k := 95) (c := (-157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227264/16688980338986687163992200463058465666227387356510970544302688977054097624067489515424973071823244955454914569854736328125)) (l := (-39549795377946358825149867/400000000000000000000000000000000)) (u := (-9887448844486589706287466749/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs96 : RationalBound (14574032124710661397119347528528029/50000000000000000000000000000000000) (29148064249421322794238777407954251/100000000000000000000000000000000000) (gammaPartial a 96) := by
    have h := rationalBound_add (l := (14574032124710661397119347528528029/50000000000000000000000000000000000)) (u := (29148064249421322794238777407954251/100000000000000000000000000000000000)) hs95 ht95 (by norm_num) (by norm_num)
    rw [show (96:ℕ)=95+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  exact hs96

set_option maxHeartbeats 1800000 in
theorem qsiGammaPartialTwoMinusNu128 : RationalBound (1821754169170692518653314041743239/6250000000000000000000000000000000) (29148066706731080298453107018790049/100000000000000000000000000000000000)
    (gammaPartial (2-qsiHankelOrder (1/5)) 128) := by
  let a : ℝ := 2-qsiHankelOrder (1/5)
  have ha : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) a := by
    have h := qsiHankelBenchmark_constants.1
    constructor <;> linarith only [h.1,h.2]
  have hs96 := qsiGammaPartialTwoMinusNu96
  have ht96 : RationalBound (3261667484372442816341615717/100000000000000000000000000000000000) (1630833742186221408170807859/50000000000000000000000000000000000) ((-(32:ℝ))^96/(Nat.factorial 96 : ℝ)/(a+96)) := by
    have h := rationalBound_div_shift_pos ha (k := 96) (c := (157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227264/50066941016960061491976601389175396998682162069532911632908066931162292872202468546274919215469734866364743709564208984375)) (l := (3261667484372442816341615717/100000000000000000000000000000000000)) (u := (1630833742186221408170807859/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs97 : RationalBound (1165922700443552286667260455946871/4000000000000000000000000000000000) (29148067511088807166681593749569969/100000000000000000000000000000000000) (gammaPartial a 97) := by
    have h := rationalBound_add (l := (1165922700443552286667260455946871/4000000000000000000000000000000000)) (u := (29148067511088807166681593749569969/100000000000000000000000000000000000)) hs96 ht96 (by norm_num) (by norm_num)
    rw [show (97:ℕ)=96+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht97 : RationalBound (-532489745020348152033971457/50000000000000000000000000000000000) (-1064979490040696304067942913/100000000000000000000000000000000000) ((-(32:ℝ))^97/(Nat.factorial 97 : ℝ)/(a+97)) := by
    have h := rationalBound_div_shift_neg ha (k := 97) (c := (-5043456793138493339171717132818382567050206626619577173497381555743452386751642958261026080625269202023248382759272448/4856493278645125964721730334750013508872169720744692428392082492322742408603639448988667163900564282037380139827728271484375)) (l := (-532489745020348152033971457/50000000000000000000000000000000000)) (u := (-1064979490040696304067942913/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs98 : RationalBound (29148066446109317125985207330728861/100000000000000000000000000000000000) (1821754152881832320374080605101691/6250000000000000000000000000000000) (gammaPartial a 98) := by
    have h := rationalBound_add (l := (29148066446109317125985207330728861/100000000000000000000000000000000000)) (u := (1821754152881832320374080605101691/6250000000000000000000000000000000)) hs97 ht97 (by norm_num) (by norm_num)
    rw [show (98:ℕ)=97+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht98 : RationalBound (21513652763992598592752953/6250000000000000000000000000000000) (344218444223881577484047249/100000000000000000000000000000000000) ((-(32:ℝ))^98/(Nat.factorial 98 : ℝ)/(a+98)) := by
    have h := rationalBound_div_shift_pos ha (k := 98) (c := (80695308690215893426747474125094121072803306025913234775958104891895238188026287332176417290004307232371974124148359168/237968170653611172271364786402750661934736316316489928991212042123814378021578333000444691031127649819831626851558685302734375)) (l := (21513652763992598592752953/6250000000000000000000000000000000)) (u := (344218444223881577484047249/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs99 : RationalBound (29148066790327761349866784814776109/100000000000000000000000000000000000) (5829613358065552269973373433134861/20000000000000000000000000000000000) (gammaPartial a 99) := by
    have h := rationalBound_add (l := (29148066790327761349866784814776109/100000000000000000000000000000000000)) (u := (5829613358065552269973373433134861/20000000000000000000000000000000000)) hs98 ht98 (by norm_num) (by norm_num)
    rw [show (99:ℕ)=98+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht99 : RationalBound (-110144461566305281705654791/100000000000000000000000000000000000) (-11014446156630528170565479/10000000000000000000000000000000000) ((-(32:ℝ))^99/(Nat.factorial 99 : ℝ)/(a+99)) := by
    have h := rationalBound_div_shift_neg ha (k := 99) (c := (-2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493376/23558848894707506054865113853872315531538895315332502970129992170257623424136254967044024412081637332163331058304309844970703125)) (l := (-110144461566305281705654791/100000000000000000000000000000000000)) (u := (-11014446156630528170565479/10000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs100 : RationalBound (14574033340091649891780751554560659/50000000000000000000000000000000000) (5829613336036659956712317092003903/20000000000000000000000000000000000) (gammaPartial a 100) := by
    have h := rationalBound_add (l := (14574033340091649891780751554560659/50000000000000000000000000000000000)) (u := (5829613336036659956712317092003903/20000000000000000000000000000000000)) hs99 ht99 (by norm_num) (by norm_num)
    rw [show (100:ℕ)=99+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht100 : RationalBound (1090486428088086156263003/3125000000000000000000000000000000) (34895565698818757000416097/100000000000000000000000000000000000) ((-(32:ℝ))^100/(Nat.factorial 100 : ℝ)/(a+100)) := by
    have h := rationalBound_div_shift_pos ha (k := 100) (c := (20657999024695268717247353376024094994637646342633788102645274852325180976134729557037162826241102651487225375781979947008/588971222367687651371627846346807888288472382883312574253249804256440585603406374176100610302040933304083276457607746124267578125)) (l := (1090486428088086156263003/3125000000000000000000000000000000)) (u := (34895565698818757000416097/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs101 : RationalBound (14574033357539432741190130054768707/50000000000000000000000000000000000) (7287016678769716370595085615108903/25000000000000000000000000000000000) (gammaPartial a 101) := by
    have h := rationalBound_add (l := (14574033357539432741190130054768707/50000000000000000000000000000000000)) (u := (7287016678769716370595085615108903/25000000000000000000000000000000000)) hs100 ht100 (by norm_num) (by norm_num)
    rw [show (101:ℕ)=100+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht101 : RationalBound (-68419430457250805254597/625000000000000000000000000000000) (-10947108873160128840735519/100000000000000000000000000000000000) ((-(32:ℝ))^101/(Nat.factorial 101 : ℝ)/(a+101)) := by
    have h := rationalBound_div_shift_neg ha (k := 101) (c := (-661055968790248598951915308032771039828404682964281219284648795274405791236311345825189210439715284847591212025023358304256/59486093459136452788534412481027596717135710671214569999578230229900499145944043791786161640506134263712410922218382358551025390625)) (l := (-68419430457250805254597/625000000000000000000000000000000)) (u := (-10947108873160128840735519/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs102 : RationalBound (14574033352065878304610065634400947/50000000000000000000000000000000000) (29148066704131756609220213619700093/100000000000000000000000000000000000) (gammaPartial a 102) := by
    have h := rationalBound_add (l := (14574033352065878304610065634400947/50000000000000000000000000000000000)) (u := (29148066704131756609220213619700093/100000000000000000000000000000000000)) hs101 ht101 (by norm_num) (by norm_num)
    rw [show (102:ℕ)=101+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht102 : RationalBound (68017705187650192037351/2000000000000000000000000000000000) (3400885259382509601867551/100000000000000000000000000000000000) ((-(32:ℝ))^102/(Nat.factorial 102 : ℝ)/(a+102)) := by
    have h := rationalBound_div_shift_pos ha (k := 102) (c := (10576895500643977583230644928524336637254474927428499508554380724390492659780981533203027367035444557561459392400373732868096/3033790766415959092215255036532407432573921244231943069978489741724925456443146233381094243665812847449332957033137500286102294921875)) (l := (68017705187650192037351/2000000000000000000000000000000000)) (u := (3400885259382509601867551/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs103 : RationalBound (7287016676883160467150660217667361/25000000000000000000000000000000000) (7287016676883160467150680805391911/25000000000000000000000000000000000) (gammaPartial a 103) := by
    have h := rationalBound_add (l := (7287016676883160467150660217667361/25000000000000000000000000000000000)) (u := (7287016676883160467150680805391911/25000000000000000000000000000000000)) hs102 ht102 (by norm_num) (by norm_num)
    rw [show (103:ℕ)=102+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht103 : RationalBound (-104637847489096126778253/10000000000000000000000000000000000) (-1046378474890961267782529/100000000000000000000000000000000000) ((-(32:ℝ))^103/(Nat.factorial 103 : ℝ)/(a+103)) := by
    have h := rationalBound_div_shift_neg ha (k := 103) (c := (-338460656020607282663380637712778772392143197677711984273740183180495765112991409062496875745134225841966700556811959451779072/312480448940843786498171268762837965555113888155890136207784443397667322013644062038252707097578723287281294574413162529468536376953125)) (l := (-104637847489096126778253/10000000000000000000000000000000000)) (u := (-1046378474890961267782529/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs104 : RationalBound (14574033353243131696855839801443457/50000000000000000000000000000000000) (5829613341297252678742352390757023/20000000000000000000000000000000000) (gammaPartial a 104) := by
    have h := rationalBound_add (l := (14574033353243131696855839801443457/50000000000000000000000000000000000)) (u := (5829613341297252678742352390757023/20000000000000000000000000000000000)) hs103 ht103 (by norm_num) (by norm_num)
    rw [show (104:ℕ)=103+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht104 : RationalBound (318882020587272055083043/100000000000000000000000000000000000) (79720505146818013770761/25000000000000000000000000000000000) ((-(32:ℝ))^104/(Nat.factorial 104 : ℝ)/(a+104)) := by
    have h := rationalBound_div_shift_pos ha (k := 104) (c := (1353842624082429130653522550851115089568572790710847937094960732721983060451965636249987502980536903367866802227247837807116288/4062245836230969224476226493916893552216480546026571770701197764169675186177372806497285192268523402734656829467371112883090972900390625)) (l := (318882020587272055083043/100000000000000000000000000000000000)) (u := (79720505146818013770761/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs105 : RationalBound (29148066706805145414298951657969957/100000000000000000000000000000000000) (29148066706805145414299034008868159/100000000000000000000000000000000000) (gammaPartial a 105) := by
    have h := rationalBound_add (l := (29148066706805145414298951657969957/100000000000000000000000000000000000)) (u := (29148066706805145414299034008868159/100000000000000000000000000000000000)) hs104 ht104 (by norm_num) (by norm_num)
    rw [show (105:ℕ)=104+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht105 : RationalBound (-3850481686648001167537/4000000000000000000000000000000000) (-12032755270775003648553/12500000000000000000000000000000000) ((-(32:ℝ))^105/(Nat.factorial 105 : ℝ)/(a+105)) := by
    have h := rationalBound_div_shift_neg ha (k := 105) (c := (-43322963970637732180912721627235682866194329302747133987038743447103457934462900359999600095377180907771737671271930809827721216/426535812804251768570003781861273822982730457332790035923625765237815894548624144682214945188194957287138967094073966852724552154541015625)) (l := (-3850481686648001167537/4000000000000000000000000000000000)) (u := (-12032755270775003648553/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs106 : RationalBound (7287016676677220843033187907195383/25000000000000000000000000000000000) (5829613341341776674426566795935947/20000000000000000000000000000000000) (gammaPartial a 106) := by
    have h := rationalBound_add (l := (7287016676677220843033187907195383/25000000000000000000000000000000000)) (u := (5829613341341776674426566795935947/20000000000000000000000000000000000)) hs105 ht105 (by norm_num) (by norm_num)
    rw [show (106:ℕ)=105+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht106 : RationalBound (5757481471955707812521/20000000000000000000000000000000000) (14393703679889269531303/50000000000000000000000000000000000) ((-(32:ℝ))^106/(Nat.factorial 106 : ℝ)/(a+106)) := by
    have h := rationalBound_div_shift_pos ha (k := 106) (c := (693167423530203714894603546035770925859109268843954143792619895153655326951406405759993601526034894524347802740350892957243539456/22606398078625343734210200438647512618084714238637871903952165557604242411077079668157392094974332736218365255985920243194401264190673828125)) (l := (5757481471955707812521/20000000000000000000000000000000000)) (u := (14393703679889269531303/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs107 : RationalBound (29148066706737670779492530167844137/100000000000000000000000000000000000) (29148066706737670779492612518742341/100000000000000000000000000000000000) (gammaPartial a 107) := by
    have h := rationalBound_add (l := (29148066706737670779492530167844137/100000000000000000000000000000000000)) (u := (29148066706737670779492612518742341/100000000000000000000000000000000000)) hs106 ht106 (by norm_num) (by norm_num)
    rw [show (107:ℕ)=106+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht107 : RationalBound (-341169655421685430113/4000000000000000000000000000000000) (-1066155173192766969103/12500000000000000000000000000000000) ((-(32:ℝ))^107/(Nat.factorial 107 : ℝ)/(a+107)) := by
    have h := rationalBound_div_shift_neg ha (k := 107) (c := (-22181357552966518876627313473144669627491496603006532601363836644916970462445004984319795248833116624779129687691228574631793262592/2418884594412911779560491446935283850135064423534252293722881714663653937985247524492840954162253602775365082390493466021800935268402099609375)) (l := (-341169655421685430113/4000000000000000000000000000000000)) (u := (-1066155173192766969103/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs108 : RationalBound (1821754169170571346131686752005707/6250000000000000000000000000000000) (29148066706729141538107070382989517/100000000000000000000000000000000000) (gammaPartial a 108) := by
    have h := rationalBound_add (l := (1821754169170571346131686752005707/6250000000000000000000000000000000)) (u := (29148066706729141538107070382989517/100000000000000000000000000000000000)) hs107 ht107 (by norm_num) (by norm_num)
    rw [show (108:ℕ)=107+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht108 : RationalBound (625973375426777000887/25000000000000000000000000000000000) (2503893501707108003549/100000000000000000000000000000000000) ((-(32:ℝ))^108/(Nat.factorial 108 : ℝ)/(a+108)) := by
    have h := rationalBound_div_shift_pos ha (k := 108) (c := (177450860423732151013018507785157357019931972824052260810910693159335763699560039874558361990664932998233037501529828597054346100736/65309884049148618048133269067252663953646739435424811930517806295918656325601683161306705762380847274934857224543323582588625252246856689453125)) (l := (625973375426777000887/25000000000000000000000000000000000)) (u := (2503893501707108003549/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs109 : RationalBound (1457403335336582271580434757004743/5000000000000000000000000000000000) (14574033353365822715804388745496533/50000000000000000000000000000000000) (gammaPartial a 109) := by
    have h := rationalBound_add (l := (1457403335336582271580434757004743/5000000000000000000000000000000000)) (u := (14574033353365822715804388745496533/50000000000000000000000000000000000)) hs108 ht108 (by norm_num) (by norm_num)
    rw [show (109:ℕ)=108+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht109 : RationalBound (-728375689070362585193/100000000000000000000000000000000000) (-91046961133795323149/12500000000000000000000000000000000) ((-(32:ℝ))^109/(Nat.factorial 109 : ℝ)/(a+109)) := by
    have h := rationalBound_div_shift_neg ha (k := 109) (c := (-5678427533559428832416592249125035424637823130369672345949142181098744438385921275985867583701277855943457200048954515105739075223552/7118777361357199367246526328330540370947494598461304500426440886255133539490583464582430928099512352967899437475222270502160152494907379150390625)) (l := (-728375689070362585193/100000000000000000000000000000000000)) (u := (-91046961133795323149/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs110 : RationalBound (29148066706730917055919624777509667/100000000000000000000000000000000000) (14574033353365458527959853564203937/50000000000000000000000000000000000) (gammaPartial a 110) := by
    have h := rationalBound_add (l := (29148066706730917055919624777509667/100000000000000000000000000000000000)) (u := (14574033353365458527959853564203937/50000000000000000000000000000000000)) hs109 ht109 (by norm_num) (by norm_num)
    rw [show (110:ℕ)=109+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht110 : RationalBound (104986887667760257889/50000000000000000000000000000000000) (209973775335520515779/100000000000000000000000000000000000) ((-(32:ℝ))^110/(Nat.factorial 110 : ℝ)/(a+110)) := by
    have h := rationalBound_div_shift_pos ha (k := 110) (c := (90854840536950861318665475986000566794205170085914757535186274897579911014174740415773881339220445695095315200783272241691825203576832/391532754874645965198558948058179720402112202915371747523454248744032344671982090552033701045473179413234469061137224877618808387219905853271484375)) (l := (104986887667760257889/50000000000000000000000000000000000)) (u := (209973775335520515779/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs111 : RationalBound (5829613341346225405938992059605089/20000000000000000000000000000000000) (29148066706731127029695042648923653/100000000000000000000000000000000000) (gammaPartial a 111) := by
    have h := rationalBound_add (l := (5829613341346225405938992059605089/20000000000000000000000000000000000)) (u := (29148066706731127029695042648923653/100000000000000000000000000000000000)) hs110 ht110 (by norm_num) (by norm_num)
    rw [show (111:ℕ)=110+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht111 : RationalBound (-14997537199121569203/25000000000000000000000000000000000) (-59990148796486276811/100000000000000000000000000000000000) ((-(32:ℝ))^111/(Nat.factorial 111 : ℝ)/(a+111)) := by
    have h := rationalBound_div_shift_neg ha (k := 111) (c := (-2907354897182427562197295231552018137414565442749272241125960796722557152453591693304764202855054262243050086425064711734138406514458624/43460135791085702137040043234457948964634454523606263975103421610587590258590012051275740816047522914869026065786231961415687730981409549713134765625)) (l := (-14997537199121569203/25000000000000000000000000000000000)) (u := (-59990148796486276811/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs112 : RationalBound (29148066706731067039546163811748633/100000000000000000000000000000000000) (14574033353365533519773123081323421/50000000000000000000000000000000000) (gammaPartial a 112) := by
    have h := rationalBound_add (l := (29148066706731067039546163811748633/100000000000000000000000000000000000)) (u := (14574033353365533519773123081323421/50000000000000000000000000000000000)) hs111 ht111 (by norm_num) (by norm_num)
    rw [show (112:ℕ)=111+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht112 : RationalBound (16987704715645571353/100000000000000000000000000000000000) (8493852357822785677/50000000000000000000000000000000000) ((-(32:ℝ))^112/(Nat.factorial 112 : ℝ)/(a+112)) := by
    have h := rationalBound_div_shift_pos ha (k := 112) (c := (5814709794364855124394590463104036274829130885498544482251921593445114304907183386609528405710108524486100172850129423468276813028917248/304220950537599914959280302641205642752441181665243847825723951274113131810130084358930185712332660404083182460503623729909814116869866847991943359375)) (l := (16987704715645571353/100000000000000000000000000000000000)) (u := (8493852357822785677/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs113 : RationalBound (14574033353365542013625439728659993/50000000000000000000000000000000000) (7287016676682771006812740452054549/25000000000000000000000000000000000) (gammaPartial a 113) := by
    have h := rationalBound_add (l := (14574033353365542013625439728659993/50000000000000000000000000000000000)) (u := (7287016676682771006812740452054549/25000000000000000000000000000000000)) hs112 ht112 (by norm_num) (by norm_num)
    rw [show (113:ℕ)=112+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht113 : RationalBound (-1192074404797641553/25000000000000000000000000000000000) (-4768297619190566211/100000000000000000000000000000000000) ((-(32:ℝ))^113/(Nat.factorial 113 : ℝ)/(a+113)) := by
    have h := rationalBound_div_shift_neg ha (k := 113) (c := (-186070713419675363980626894819329160794532188335953423432061490990243657757029868371504908982723472783555205531204141550984858016925351936/34376967410748790390398674198456237631025853528172554804306806493974783894544699532559110985493590625661399618036909481479808995206294953823089599609375)) (l := (-1192074404797641553/25000000000000000000000000000000000)) (u := (-4768297619190566211/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs114 : RationalBound (14574033353365539629476630133376887/50000000000000000000000000000000000) (5829613341346215851790668523530397/20000000000000000000000000000000000) (gammaPartial a 114) := by
    have h := rationalBound_add (l := (14574033353365539629476630133376887/50000000000000000000000000000000000)) (u := (5829613341346215851790668523530397/20000000000000000000000000000000000)) hs113 ht113 (by norm_num) (by norm_num)
    rw [show (114:ℕ)=113+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht114 : RationalBound (663390592155892323/50000000000000000000000000000000000) (1326781184311784647/100000000000000000000000000000000000) ((-(32:ℝ))^114/(Nat.factorial 114 : ℝ)/(a+114)) := by
    have h := rationalBound_div_shift_pos ha (k := 114) (c := (2977131414714805823690030317109266572712515013375254774912983855843898524112477893944078543723575564536883288499266264815757728270805630976/1959487142412681052252724429312005544968473651105835623845487970156562681989047873355869326173134665662699778228103840444349112726758812367916107177734375)) (l := (663390592155892323/50000000000000000000000000000000000)) (u := (1326781184311784647/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs115 : RationalBound (1457403335336554029286722228926921/5000000000000000000000000000000000) (3643508338341385073216815866179579/12500000000000000000000000000000000) (gammaPartial a 115) := by
    have h := rationalBound_add (l := (1457403335336554029286722228926921/5000000000000000000000000000000000)) (u := (3643508338341385073216815866179579/12500000000000000000000000000000000)) hs114 ht114 (by norm_num) (by norm_num)
    rw [show (115:ℕ)=114+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht115 : RationalBound (-182997597664874761/50000000000000000000000000000000000) (-365995195329749521/100000000000000000000000000000000000) ((-(32:ℝ))^115/(Nat.factorial 115 : ℝ)/(a+115)) := by
    have h := rationalBound_div_shift_neg ha (k := 115) (c := (-95268205270873786358080970147496530326800480428008152797215483387004752771599292606210513399154418065180265231976520474104247304665780191232/225341021377458321009063309370880637671374469877171096742231116568004708428740505435924972509910486551210474496231941651100147963577263422310352325439453125)) (l := (-182997597664874761/50000000000000000000000000000000000)) (u := (-365995195329749521/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs116 : RationalBound (14574033353365540109869624624394449/50000000000000000000000000000000000) (29148066706731080219739331599687111/100000000000000000000000000000000000) (gammaPartial a 116) := by
    have h := rationalBound_add (l := (14574033353365540109869624624394449/50000000000000000000000000000000000)) (u := (29148066706731080219739331599687111/100000000000000000000000000000000000)) hs115 ht115 (by norm_num) (by norm_num)
    rw [show (116:ℕ)=115+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht116 : RationalBound (1000976460120251/1000000000000000000000000000000000) (100097646012025101/100000000000000000000000000000000000) ((-(32:ℝ))^116/(Nat.factorial 116 : ℝ)/(a+116)) := by
    have h := rationalBound_div_shift_pos ha (k := 116) (c := (762145642166990290864647761179972242614403843424065222377723867096038022172794340849684107193235344521442121855812163792833978437326241529856/6534889619946291309262835971755538492469859626437961805524702380472136544433474657641824202787404109985103760390726307881904290943740639247000217437744140625)) (l := (1000976460120251/1000000000000000000000000000000000)) (u := (100097646012025101/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs117 : RationalBound (14574033353365540159918447630406999/50000000000000000000000000000000000) (7287016676682770079959244402928053/25000000000000000000000000000000000) (gammaPartial a 117) := by
    have h := rationalBound_add (l := (14574033353365540159918447630406999/50000000000000000000000000000000000)) (u := (7287016676682770079959244402928053/25000000000000000000000000000000000)) hs116 ht116 (by norm_num) (by norm_num)
    rw [show (117:ℕ)=116+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht117 : RationalBound (-6786040905552363/25000000000000000000000000000000000) (-27144163622209451/100000000000000000000000000000000000) ((-(32:ℝ))^117/(Nat.factorial 117 : ℝ)/(a+117)) := by
    have h := rationalBound_div_shift_neg ha (k := 117) (c := (-24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392/764582085533716083183751808695398003618973576293241531246390178515239975698716534944093431726126280868257139965714978022182802040417654791899025440216064453125)) (l := (-6786040905552363/25000000000000000000000000000000000)) (u := (-27144163622209451/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs118 : RationalBound (14574033353365540146346365819302273/50000000000000000000000000000000000) (29148066706731080292692813989502761/100000000000000000000000000000000000) (gammaPartial a 118) := by
    have h := rationalBound_add (l := (14574033353365540146346365819302273/50000000000000000000000000000000000)) (u := (29148066706731080292692813989502761/100000000000000000000000000000000000)) hs117 ht117 (by norm_num) (by norm_num)
    rw [show (118:ℕ)=117+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht118 : RationalBound (3649508452440541/50000000000000000000000000000000000) (7299016904881083/100000000000000000000000000000000000) ((-(32:ℝ))^118/(Nat.factorial 118 : ℝ)/(a+118)) := by
    have h := rationalBound_div_shift_pos ha (k := 118) (c := (390218568789499028922699653724145788218574767833121393857394619953171467352470702515038262882936496394978366390175827861930996959911035663286272/45110343046489248907841356713028482213519441001301250343537020532399158566224275561701512471841450571227171257977183703308785320384641632722042500972747802734375)) (l := (3649508452440541/50000000000000000000000000000000000)) (u := (7299016904881083/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs119 : RationalBound (7287016676682770074997937135871407/25000000000000000000000000000000000) (7287016676682770074997957723595961/25000000000000000000000000000000000) (gammaPartial a 119) := by
    have h := rationalBound_add (l := (7287016676682770074997937135871407/25000000000000000000000000000000000)) (u := (7287016676682770074997957723595961/25000000000000000000000000000000000)) hs118 ht118 (by norm_num) (by norm_num)
    rw [show (119:ℕ)=118+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht119 : RationalBound (-973168956010263/50000000000000000000000000000000000) (-77853516480821/4000000000000000000000000000000000) ((-(32:ℝ))^119/(Nat.factorial 119 : ℝ)/(a+119)) := by
    have h := rationalBound_div_shift_neg ha (k := 119) (c := (-12486994201263968925526388919172665222994392570659884603436627838501486955279062480481224412253967884639307724485626491581791902717153141225160704/5368130822532220620033121448850389383408813479154848790880905443355499869380688791842479984149132617976033379699284860693745453125772354293923057615756988525390625)) (l := (-973168956010263/50000000000000000000000000000000000)) (u := (-77853516480821/4000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs120 : RationalBound (14574033353365540149022705315732551/50000000000000000000000000000000000) (29148066706731080298045492982363319/100000000000000000000000000000000000) (gammaPartial a 120) := by
    have h := rationalBound_add (l := (14574033353365540149022705315732551/50000000000000000000000000000000000)) (u := (29148066706731080298045492982363319/100000000000000000000000000000000000)) hs119 ht119 (by norm_num) (by norm_num)
    rw [show (120:ℕ)=119+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht120 : RationalBound (128679168348883/25000000000000000000000000000000000) (514716673395533/100000000000000000000000000000000000) ((-(32:ℝ))^120/(Nat.factorial 120 : ℝ)/(a+120)) := by
    have h := rationalBound_div_shift_pos ha (k := 120) (c := (49947976805055875702105555676690660891977570282639538413746511354005947821116249921924897649015871538557230897942505966327167610868612564900642816/80521962337983309300496821732755840751132202187322731863213581650332498040710331877637199762236989269640500695489272910406181796886585314408845864236354827880859375)) (l := (128679168348883/25000000000000000000000000000000000)) (u := (514716673395533/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs121 : RationalBound (14574033353365540149280063652430317/50000000000000000000000000000000000) (7287016676682770074640052413939713/25000000000000000000000000000000000) (gammaPartial a 121) := by
    have h := rationalBound_add (l := (14574033353365540149280063652430317/50000000000000000000000000000000000)) (u := (7287016676682770074640052413939713/25000000000000000000000000000000000)) hs120 ht120 (by norm_num) (by norm_num)
    rw [show (121:ℕ)=120+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht121 : RationalBound (-135003183894739/100000000000000000000000000000000000) (-67501591947369/50000000000000000000000000000000000) ((-(32:ℝ))^121/(Nat.factorial 121 : ℝ)/(a+121)) := by
    have h := rationalBound_div_shift_neg ha (k := 121) (c := (-1598335257761788022467377781654101148543282249044465229239888363328190330275719997501596724768507889233831388734160190922469363547795602076820570112/9743157442895980425360115429663456730886996464666050555448843379690232262925950157194101171230675701626500584154202022159147997423276823043470349572598934173583984375)) (l := (-135003183894739/100000000000000000000000000000000000)) (u := (-67501591947369/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs122 : RationalBound (5829613341346216059685024824193179/20000000000000000000000000000000000) (14574033353365540149212603235932057/50000000000000000000000000000000000) (gammaPartial a 122) := by
    have h := rationalBound_add (l := (5829613341346216059685024824193179/20000000000000000000000000000000000)) (u := (14574033353365540149212603235932057/50000000000000000000000000000000000)) hs121 ht121 (by norm_num) (by norm_num)
    rw [show (122:ℕ)=121+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht122 : RationalBound (3512163608263/10000000000000000000000000000000000) (35121636082631/100000000000000000000000000000000000) ((-(32:ℝ))^122/(Nat.factorial 122 : ℝ)/(a+122)) := by
    have h := rationalBound_div_shift_pos ha (k := 122) (c := (25573364124188608359478044506465618376692515984711443667838213813251045284411519960025547596296126227741302219746563054759509816764729633229129121792/594332604016654805946967041209470860584106784344629083882379446161104168038482959588840171445071217799216535633406323351708027842819886205651691323928534984588623046875)) (l := (3512163608263/10000000000000000000000000000000000)) (u := (35121636082631/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs123 : RationalBound (1165922668269243211938409830281941/4000000000000000000000000000000000) (5829613341346216059692065621589349/20000000000000000000000000000000000) (gammaPartial a 123) := by
    have h := rationalBound_add (l := (1165922668269243211938409830281941/4000000000000000000000000000000000)) (u := (5829613341346216059692065621589349/20000000000000000000000000000000000)) hs122 ht122 (by norm_num) (by norm_num)
    rw [show (123:ℕ)=122+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht123 : RationalBound (-7250686169/80000000000000000000000000000000) (-9063357711249/100000000000000000000000000000000000) ((-(32:ℝ))^123/(Nat.factorial 123 : ℝ)/(a+123)) := by
    have h := rationalBound_div_shift_neg ha (k := 123) (c := (-818347651974035467503297424206899788054160511510766197370822842024033449101168638720817523081476039287721671031890017752304314136471348263332131897344/73102910294048541131476946068764915851845134474389377317532671877815812668733404029427341087743759789303633882908977772260087424666846003295158032843209803104400634765625)) (l := (-7250686169/80000000000000000000000000000000)) (u := (-9063357711249/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs124 : RationalBound (1165922668269243211938047295973491/4000000000000000000000000000000000) (3643508338341385037306408093779437/12500000000000000000000000000000000) (gammaPartial a 124) := by
    have h := rationalBound_add (l := (1165922668269243211938047295973491/4000000000000000000000000000000000)) (u := (3643508338341385037306408093779437/12500000000000000000000000000000000)) hs123 ht123 (by norm_num) (by norm_num)
    rw [show (124:ℕ)=123+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht124 : RationalBound (2320146448457/100000000000000000000000000000000000) (1160073224229/50000000000000000000000000000000000) ((-(32:ℝ))^124/(Nat.factorial 124 : ℝ)/(a+124)) := by
    have h := rationalBound_div_shift_pos ha (k := 124) (c := (6546781215792283740026379393655198304433284092086129578966582736192267592809349109766540184651808314301773368255120142018434513091770786106657055178752/2266190219115504775075785328131712391407199168706070696843512828212290192730735524912247573720056553468412650370178310940062710164672226102149899018139503896236419677734375)) (l := (2320146448457/100000000000000000000000000000000000)) (u := (1160073224229/50000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs125 : RationalBound (7287016676682770074613375636446433/25000000000000000000000000000000000) (14574033353365540149226792448341977/50000000000000000000000000000000000) (gammaPartial a 125) := by
    have h := rationalBound_add (l := (7287016676682770074613375636446433/25000000000000000000000000000000000)) (u := (14574033353365540149226792448341977/50000000000000000000000000000000000)) hs124 ht124 (by norm_num) (by norm_num)
    rw [show (125:ℕ)=124+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht125 : RationalBound (-589225266809/100000000000000000000000000000000000) (-73653158351/12500000000000000000000000000000000) ((-(32:ℝ))^125/(Nat.factorial 125 : ℝ)/(a+125)) := by
    have h := rationalBound_div_shift_neg ha (k := 125) (c := (-209496998905353079680844140596966345741865090946756146526930647558152562969899171512529285908857866057656747784163844544589904418936665155413025765720064/283273777389438096884473166016464048925899896088258837105439103526536274091341940614030946715007069183551581296272288867507838770584028262768737377267437987029552459716796875)) (l := (-589225266809/100000000000000000000000000000000000)) (u := (-73653158351/12500000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs126 : RationalBound (29148066706731080298452913320518923/100000000000000000000000000000000000) (14574033353365540149226497835708573/50000000000000000000000000000000000) (gammaPartial a 126) := by
    have h := rationalBound_add (l := (29148066706731080298452913320518923/100000000000000000000000000000000000)) (u := (14574033353365540149226497835708573/50000000000000000000000000000000000)) hs125 ht125 (by norm_num) (by norm_num)
    rw [show (126:ℕ)=125+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht126 : RationalBound (74230838433/50000000000000000000000000000000000) (148461676867/100000000000000000000000000000000000) ((-(32:ℝ))^126/(Nat.factorial 126 : ℝ)/(a+126)) := by
    have h := rationalBound_div_shift_pos ha (k := 126) (c := (3351951982485649274893506249551461531869841455148098344430890360930441007518386744200468574541725856922507964546621512713438470702986642486608412251521024/17846247975534600103721809459037235082331693453560306737642663522171785267754542258683949643045445358563749621665154198652993842546793780554430454767848593182861804962158203125)) (l := (74230838433/50000000000000000000000000000000000)) (u := (148461676867/100000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs127 : RationalBound (29148066706731080298453061782195789/100000000000000000000000000000000000) (29148066706731080298453144133094013/100000000000000000000000000000000000) (gammaPartial a 127) := by
    have h := rationalBound_add (l := (29148066706731080298453061782195789/100000000000000000000000000000000000)) (u := (29148066706731080298453144133094013/100000000000000000000000000000000000)) hs126 ht126 (by norm_num) (by norm_num)
    rw [show (127:ℕ)=126+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have ht127 : RationalBound (-7422860793/20000000000000000000000000000000000) (-9278575991/25000000000000000000000000000000000) ((-(32:ℝ))^127/(Nat.factorial 127 : ℝ)/(a+127)) := by
    have h := rationalBound_div_shift_neg ha (k := 127) (c := (-107262463439540776796592199985646769019834926564739147021788491549774112240588375814414994385335227421520254865491888406830031062495572559571469192048672768/2266473492892894213172669801297728855456125068602158955680618267315816729004826866852861604666771560537596201951474583228930218003442810130412667755516771334223449230194091796875)) (l := (-7422860793/20000000000000000000000000000000000)) (u := (-9278575991/25000000000000000000000000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num [Nat.factorial,a]
  have hs128 : RationalBound (1821754169170692518653314041743239/6250000000000000000000000000000000) (29148066706731080298453107018790049/100000000000000000000000000000000000) (gammaPartial a 128) := by
    have h := rationalBound_add (l := (1821754169170692518653314041743239/6250000000000000000000000000000000)) (u := (29148066706731080298453107018790049/100000000000000000000000000000000000)) hs127 ht127 (by norm_num) (by norm_num)
    rw [show (128:ℕ)=127+1 by norm_num,gammaPartial_succ]
    convert h using 1 <;> norm_num [Nat.factorial,a]
  exact hs128

set_option maxHeartbeats 1800000 in
theorem qsiGammaTwoMinusNu_bound : RationalBound (5397509654182534774581853988460359/3125000000000000000000000000000000) (86360154467920559244499000166605779/50000000000000000000000000000000000)
    (Real.Gamma (2-qsiHankelOrder (1/5))) := by
  let z0 : ℝ := 2-qsiHankelOrder (1/5)
  have hz0 : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) z0 := by
    dsimp only [z0]
    have h := qsiHankelBenchmark_constants.1
    constructor <;> linarith only [h.1,h.2]
  let z1 : ℝ := Real.log 32
  have hz1 : RationalBound (34657359027997265470861605053464723/10000000000000000000000000000000000) (69314718055994530941723314578597129/20000000000000000000000000000000000) z1 := by
    dsimp only [z1]
    exact qsiHankelBenchmark_constants.2.2.1
  let z2 : ℝ := z0*z1
  have hz2 : RationalBound (22241062331154787868728735621256519/12500000000000000000000000000000000) (88964249324619151474915076572616013/50000000000000000000000000000000000) z2 := by
    dsimp only [z2]
    exact rationalBound_mul hz0 hz1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z3 : ℝ := z2/2
  have hz3 : RationalBound (22241062331154787868728735621256519/25000000000000000000000000000000000) (88964249324619151474915076572616013/100000000000000000000000000000000000) z3 := by
    dsimp only [z3]
    constructor <;> linarith only [hz2.1,hz2.2]
  let z4 : ℝ := Real.exp z3
  have hz4 : RationalBound (121712961579643499595282805668004861/50000000000000000000000000000000000) (121712961579643501604465574011595811/50000000000000000000000000000000000) z4 := by
    dsimp only [z4]
    exact rationalBound_exp hz3 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z5 : ℝ := z4*z4
  have hz5 : RationalBound (592561800659510986250997217741901091/100000000000000000000000000000000000) (592561800659511005814484024932721339/100000000000000000000000000000000000) z5 := by
    dsimp only [z5]
    exact rationalBound_mul hz4 hz4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z6 : ℝ := Real.exp z2
  have hz6 : RationalBound (592561800659510986250997217741901091/100000000000000000000000000000000000) (592561800659511005814484024932721339/100000000000000000000000000000000000) z6 := by
    dsimp only [z6]
    rw [exp_eq_half_square]
    exact hz5
  let z7 : ℝ := (32:ℝ)^z0
  have hz7 : RationalBound (592561800659510986250997217741901091/100000000000000000000000000000000000) (592561800659511005814484024932721339/100000000000000000000000000000000000) z7 := by
    dsimp only [z7]
    rw [positive_rpow_exp 32 _ (by norm_num)]
    exact hz6
  let z8 : ℝ := gammaPartial z0 128
  have hz8 : RationalBound (1821754169170692518653314041743239/6250000000000000000000000000000000) (29148066706731080298453107018790049/100000000000000000000000000000000000) z8 := by
    dsimp only [z8]
    exact qsiGammaPartialTwoMinusNu128
  let z9 : ℝ := z7*z8
  have hz9 : RationalBound (5397509654213784774581853988460359/3125000000000000000000000000000000) (86360154467420559244499000166605779/50000000000000000000000000000000000) z9 := by
    dsimp only [z9]
    exact rationalBound_mul hz7 hz8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z10 : ℝ := gammaFiniteApprox 32 128 z0
  have hz10 : RationalBound (5397509654213784774581853988460359/3125000000000000000000000000000000) (86360154467420559244499000166605779/50000000000000000000000000000000000) z10 := by
    dsimp only [z10]
    rw [gammaFiniteApprox_partial]
    exact hz9
  let z11 : ℝ := Real.Gamma z0
  have hz11 : RationalBound (5397509654182534774581853988460359/3125000000000000000000000000000000) (86360154467920559244499000166605779/50000000000000000000000000000000000) z11 := by
    dsimp only [z11]
    exact rationalBound_of_error (e := (1/100000000000)) hz10 (by apply gamma_benchmark_truncation <;> linarith only [hz0.1,hz0.2]) (by norm_num) (by norm_num)
  exact hz11

end Mukanov


namespace Mukanov

set_option maxHeartbeats 2400000 in
theorem qsiBesselNu_bound : RationalBound (27588481779745027993965253992081/3125000000000000000000000000000000) (882831416971812447275302379265297/100000000000000000000000000000000000)
    (qsiBesselJ (qsiHankelOrder (1/5)) (1/10)) := by
  let z0 : ℝ := qsiHankelOrder (1/5)
  have hz0 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z0 := by
    dsimp only [z0]
    exact qsiHankelBenchmark_constants.1
  let z1 : ℝ := Real.Gamma z0
  have hz1 : RationalBound (88586848318476645280464715688839533/100000000000000000000000000000000000) (88586848320476645325061050149653251/100000000000000000000000000000000000) z1 := by
    dsimp only [z1]
    exact qsiGammaNu_bound
  let z2 : ℝ := Real.Gamma (2-z0)
  have hz2 : RationalBound (5397509654182534774581853988460359/3125000000000000000000000000000000) (86360154467920559244499000166605779/50000000000000000000000000000000000) z2 := by
    dsimp only [z2]
    exact qsiGammaTwoMinusNu_bound
  let z3 : ℝ := Real.log 20
  have hz3 : RationalBound (299573227355399099343522349457219929/100000000000000000000000000000000000) (149786613677699549671761383693441559/50000000000000000000000000000000000) z3 := by
    dsimp only [z3]
    exact qsiHankelBenchmark_constants.2.2.2
  let z4 : ℝ := 1/z1
  have hz4 : RationalBound (14110446682536118489537950807827911/12500000000000000000000000000000000) (2822089336570937205115545266711043/2500000000000000000000000000000000) z4 := by
    dsimp only [z4]
    exact rationalBound_inv_pos hz1 (by norm_num) (by norm_num) (by norm_num)
  let z5 : ℝ := 1/z2
  have hz5 : RationalBound (57897071060211056720528123358293733/100000000000000000000000000000000000) (1447426776522036819987095934172517/2500000000000000000000000000000000) z5 := by
    dsimp only [z5]
    exact rationalBound_inv_pos hz2 (by norm_num) (by norm_num) (by norm_num)
  let z6 : ℝ := 1
  have hz6 : RationalBound 1 1 z6 := by
    dsimp only [z6]
    constructor <;> norm_num
  let z7 : ℝ := z0+z6
  have hz7 : RationalBound (124330343736592527613060041069656983/50000000000000000000000000000000000) (248660687473185055226120082139313967/100000000000000000000000000000000000) z7 := by
    dsimp only [z7]
    exact rationalBound_add hz0 hz6 (by norm_num) (by norm_num)
  let z8 : ℝ := z0*z1
  have hz8 : RationalBound (32923454430268763986838716612629091/25000000000000000000000000000000000) (514428975484563553762171034970021/390625000000000000000000000000000) z8 := by
    dsimp only [z8]
    exact rationalBound_mul hz0 hz1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z9 : ℝ := 1/z8
  have hz9 : RationalBound (18983427188955138187413486058822731/25000000000000000000000000000000000) (1186464199336482601031392474895107/1562500000000000000000000000000000) z9 := by
    dsimp only [z9]
    exact rationalBound_inv_pos hz8 (by norm_num) (by norm_num) (by norm_num)
  let z10 : ℝ := (-1/400)
  have hz10 : RationalBound (-1/400) (-1/400) z10 := by
    dsimp only [z10]
    constructor <;> norm_num
  let z11 : ℝ := real0F1Term z7 z10 0
  have hz11 : RationalBound (18983427188955138187413486058822731/25000000000000000000000000000000000) (1186464199336482601031392474895107/1562500000000000000000000000000000) z11 := by
    dsimp only [z11]
    rw [real0F1Term_zero]
    rw [Real.Gamma_add_one (show z0 ≠ 0 by linarith only [hz0.1])]
    convert hz9 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10]) <;> ring_nf
  let z12 : ℝ := besselPartial z7 z10 0
  have hz12 : RationalBound 0 0 z12 := by
    dsimp only [z12]
    simp [RationalBound]
  let z13 : ℝ := z12+z11
  have hz13 : RationalBound (18983427188955138187413486058822731/25000000000000000000000000000000000) (1186464199336482601031392474895107/1562500000000000000000000000000000) z13 := by
    dsimp only [z13]
    exact rationalBound_add hz12 hz11 (by norm_num) (by norm_num)
  let z14 : ℝ := besselPartial z7 z10 1
  have hz14 : RationalBound (18983427188955138187413486058822731/25000000000000000000000000000000000) (1186464199336482601031392474895107/1562500000000000000000000000000000) z14 := by
    dsimp only [z14]
    rw [show (1:ℕ)=0+1 by norm_num,besselPartial_succ]
    convert hz13 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]) <;> ring_nf
  let z15 : ℝ := 0
  have hz15 : RationalBound 0 0 z15 := by
    dsimp only [z15]
    constructor <;> norm_num
  let z16 : ℝ := z7+z15
  have hz16 : RationalBound (124330343736592527613060041069656983/50000000000000000000000000000000000) (248660687473185055226120082139313967/100000000000000000000000000000000000) z16 := by
    dsimp only [z16]
    exact rationalBound_add hz7 hz15 (by norm_num) (by norm_num)
  let z17 : ℝ := z6*z16
  have hz17 : RationalBound (124330343736592527613060041069656983/50000000000000000000000000000000000) (248660687473185055226120082139313967/100000000000000000000000000000000000) z17 := by
    dsimp only [z17]
    exact rationalBound_mul hz6 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z18 : ℝ := z11*z10
  have hz18 : RationalBound (-94917135946918608082511397991609/50000000000000000000000000000000000) (-189834271889551381874134860588227/100000000000000000000000000000000000) z18 := by
    dsimp only [z18]
    exact rationalBound_mul hz11 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z19 : ℝ := 1/z17
  have hz19 : RationalBound (40215444192714921674479406726705757/100000000000000000000000000000000000) (20107722096357460837239703363352879/50000000000000000000000000000000000) z19 := by
    dsimp only [z19]
    exact rationalBound_inv_pos hz17 (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := z18*z19
  have hz20 : RationalBound (-76342695672112813509530355940403/100000000000000000000000000000000000) (-76342695670389246212086078982091/100000000000000000000000000000000000) z20 := by
    dsimp only [z20]
    exact rationalBound_mul hz18 hz19
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z21 : ℝ := real0F1Term z7 z10 1
  have hz21 : RationalBound (-76342695672112813509530355940403/100000000000000000000000000000000000) (-76342695670389246212086078982091/100000000000000000000000000000000000) z21 := by
    dsimp only [z21]
    rw [show (1:ℕ)=0+1 by norm_num,real0F1Term_succ z7 z10 0 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz20 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20]) <;> ring_nf
  let z22 : ℝ := z14+z21
  have hz22 : RationalBound (75857366060148439936144413879350521/100000000000000000000000000000000000) (75857366061864497219797032314304757/100000000000000000000000000000000000) z22 := by
    dsimp only [z22]
    exact rationalBound_add hz14 hz21 (by norm_num) (by norm_num)
  let z23 : ℝ := besselPartial z7 z10 2
  have hz23 : RationalBound (75857366060148439936144413879350521/100000000000000000000000000000000000) (75857366061864497219797032314304757/100000000000000000000000000000000000) z23 := by
    dsimp only [z23]
    rw [show (2:ℕ)=1+1 by norm_num,besselPartial_succ]
    convert hz22 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22]) <;> ring_nf
  let z24 : ℝ := 2
  have hz24 : RationalBound 2 2 z24 := by
    dsimp only [z24]
    constructor <;> norm_num
  let z25 : ℝ := z7+z6
  have hz25 : RationalBound (174330343736592527613060041069656983/50000000000000000000000000000000000) (348660687473185055226120082139313967/100000000000000000000000000000000000) z25 := by
    dsimp only [z25]
    exact rationalBound_add hz7 hz6 (by norm_num) (by norm_num)
  let z26 : ℝ := z24*z25
  have hz26 : RationalBound (174330343736592527613060041069656983/25000000000000000000000000000000000) (348660687473185055226120082139313967/50000000000000000000000000000000000) z26 := by
    dsimp only [z26]
    exact rationalBound_mul hz24 hz25
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z27 : ℝ := z21*z10
  have hz27 : RationalBound (38171347835194623106043039491/20000000000000000000000000000000000) (47714184795070508443456472463/25000000000000000000000000000000000) z27 := by
    dsimp only [z27]
    exact rationalBound_mul hz21 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z28 : ℝ := 1/z26
  have hz28 : RationalBound (7170295045644545359480435455403077/50000000000000000000000000000000000) (2868118018257818143792174182161231/20000000000000000000000000000000000) z28 := by
    dsimp only [z28]
    exact rationalBound_inv_pos hz26 (by norm_num) (by norm_num) (by norm_num)
  let z29 : ℝ := z27*z28
  have hz29 : RationalBound (53456997318021610894568589/195312500000000000000000000000000) (13684991313722494540352050223/50000000000000000000000000000000000) z29 := by
    dsimp only [z29]
    exact rationalBound_mul hz27 hz28
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z30 : ℝ := real0F1Term z7 z10 2
  have hz30 : RationalBound (53456997318021610894568589/195312500000000000000000000000000) (13684991313722494540352050223/50000000000000000000000000000000000) z30 := by
    dsimp only [z30]
    rw [show (2:ℕ)=1+1 by norm_num,real0F1Term_succ z7 z10 1 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz29 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29]) <;> ring_nf
  let z31 : ℝ := z23+z30
  have hz31 : RationalBound (75857393430131066763209191898468089/100000000000000000000000000000000000) (75857393431847124664786113018405203/100000000000000000000000000000000000) z31 := by
    dsimp only [z31]
    exact rationalBound_add hz23 hz30 (by norm_num) (by norm_num)
  let z32 : ℝ := besselPartial z7 z10 3
  have hz32 : RationalBound (75857393430131066763209191898468089/100000000000000000000000000000000000) (75857393431847124664786113018405203/100000000000000000000000000000000000) z32 := by
    dsimp only [z32]
    rw [show (3:ℕ)=2+1 by norm_num,besselPartial_succ]
    convert hz31 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31]) <;> ring_nf
  let z33 : ℝ := 3
  have hz33 : RationalBound 3 3 z33 := by
    dsimp only [z33]
    constructor <;> norm_num
  let z34 : ℝ := z7+z24
  have hz34 : RationalBound (224330343736592527613060041069656983/50000000000000000000000000000000000) (448660687473185055226120082139313967/100000000000000000000000000000000000) z34 := by
    dsimp only [z34]
    exact rationalBound_add hz7 hz24 (by norm_num) (by norm_num)
  let z35 : ℝ := z33*z34
  have hz35 : RationalBound (672991031209777582839180123208970949/50000000000000000000000000000000000) (1345982062419555165678360246417941901/100000000000000000000000000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_mul hz33 hz34
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z36 : ℝ := z30*z10
  have hz36 : RationalBound (-17106239142153118175440063/25000000000000000000000000000000000) (-68424956567067661945047793/100000000000000000000000000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_mul hz30 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z37 : ℝ := 1/z35
  have hz37 : RationalBound (1857379878826889356576827661520447/25000000000000000000000000000000000) (7429519515307557426307310646081789/100000000000000000000000000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_inv_pos hz35 (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := z36*z37
  have hz38 : RationalBound (-2541822750802892029737823/50000000000000000000000000000000000) (-2541822750745506021415561/50000000000000000000000000000000000) z38 := by
    dsimp only [z38]
    exact rationalBound_mul hz36 hz37
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z39 : ℝ := real0F1Term z7 z10 3
  have hz39 : RationalBound (-2541822750802892029737823/50000000000000000000000000000000000) (-2541822750745506021415561/50000000000000000000000000000000000) z39 := by
    dsimp only [z39]
    rw [show (3:ℕ)=2+1 by norm_num,real0F1Term_succ z7 z10 2 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz38 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38]) <;> ring_nf
  let z40 : ℝ := z32+z39
  have hz40 : RationalBound (75857393425047421261603407838992443/100000000000000000000000000000000000) (75857393426763479163295100975574081/100000000000000000000000000000000000) z40 := by
    dsimp only [z40]
    exact rationalBound_add hz32 hz39 (by norm_num) (by norm_num)
  let z41 : ℝ := besselPartial z7 z10 4
  have hz41 : RationalBound (75857393425047421261603407838992443/100000000000000000000000000000000000) (75857393426763479163295100975574081/100000000000000000000000000000000000) z41 := by
    dsimp only [z41]
    rw [show (4:ℕ)=3+1 by norm_num,besselPartial_succ]
    convert hz40 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40]) <;> ring_nf
  let z42 : ℝ := 4
  have hz42 : RationalBound 4 4 z42 := by
    dsimp only [z42]
    constructor <;> norm_num
  let z43 : ℝ := z7+z33
  have hz43 : RationalBound (274330343736592527613060041069656983/50000000000000000000000000000000000) (548660687473185055226120082139313967/100000000000000000000000000000000000) z43 := by
    dsimp only [z43]
    exact rationalBound_add hz7 hz33 (by norm_num) (by norm_num)
  let z44 : ℝ := z42*z43
  have hz44 : RationalBound (274330343736592527613060041069656983/12500000000000000000000000000000000) (548660687473185055226120082139313967/25000000000000000000000000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_mul hz42 hz43
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z45 : ℝ := z39*z10
  have hz45 : RationalBound (12709113753727530107077/100000000000000000000000000000000000) (1270911375401446014869/10000000000000000000000000000000000) z45 := by
    dsimp only [z45]
    exact rationalBound_mul hz39 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z46 : ℝ := 1/z44
  have hz46 : RationalBound (4556550263357776373710658409367041/100000000000000000000000000000000000) (2278275131678888186855329204683521/50000000000000000000000000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_inv_pos hz44 (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := z45*z46
  have hz47 : RationalBound (144774289053977787929/25000000000000000000000000000000000) (144774289057246315821/25000000000000000000000000000000000) z47 := by
    dsimp only [z47]
    exact rationalBound_mul hz45 hz46
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z48 : ℝ := real0F1Term z7 z10 4
  have hz48 : RationalBound (144774289053977787929/25000000000000000000000000000000000) (144774289057246315821/25000000000000000000000000000000000) z48 := by
    dsimp only [z48]
    rw [show (4:ℕ)=3+1 by norm_num,real0F1Term_succ z7 z10 3 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz47 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47]) <;> ring_nf
  let z49 : ℝ := z41+z48
  have hz49 : RationalBound (75857393425048000358759623750144159/100000000000000000000000000000000000) (15171478685352811652090265992167473/20000000000000000000000000000000000) z49 := by
    dsimp only [z49]
    exact rationalBound_add hz41 hz48 (by norm_num) (by norm_num)
  let z50 : ℝ := besselPartial z7 z10 5
  have hz50 : RationalBound (75857393425048000358759623750144159/100000000000000000000000000000000000) (15171478685352811652090265992167473/20000000000000000000000000000000000) z50 := by
    dsimp only [z50]
    rw [show (5:ℕ)=4+1 by norm_num,besselPartial_succ]
    convert hz49 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49]) <;> ring_nf
  let z51 : ℝ := 5
  have hz51 : RationalBound 5 5 z51 := by
    dsimp only [z51]
    constructor <;> norm_num
  let z52 : ℝ := z7+z42
  have hz52 : RationalBound (324330343736592527613060041069656983/50000000000000000000000000000000000) (648660687473185055226120082139313967/100000000000000000000000000000000000) z52 := by
    dsimp only [z52]
    exact rationalBound_add hz7 hz42 (by norm_num) (by norm_num)
  let z53 : ℝ := z51*z52
  have hz53 : RationalBound (324330343736592527613060041069656983/10000000000000000000000000000000000) (648660687473185055226120082139313967/20000000000000000000000000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_mul hz51 hz52
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z54 : ℝ := z48*z10
  have hz54 : RationalBound (-1447742890572463159/100000000000000000000000000000000000) (-1447742890539777879/100000000000000000000000000000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_mul hz48 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := 1/z53
  have hz55 : RationalBound (96352378380543808900252281115809/3125000000000000000000000000000000) (3083276108177401884808072995705889/100000000000000000000000000000000000) z55 := by
    dsimp only [z55]
    exact rationalBound_inv_pos hz53 (by norm_num) (by norm_num) (by norm_num)
  let z56 : ℝ := z54*z55
  have hz56 : RationalBound (-8927582130571533/20000000000000000000000000000000000) (-22318955325924943/50000000000000000000000000000000000) z56 := by
    dsimp only [z56]
    exact rationalBound_mul hz54 hz55
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z57 : ℝ := real0F1Term z7 z10 5
  have hz57 : RationalBound (-8927582130571533/20000000000000000000000000000000000) (-22318955325924943/50000000000000000000000000000000000) z57 := by
    dsimp only [z57]
    rw [show (5:ℕ)=4+1 by norm_num,real0F1Term_succ z7 z10 4 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz56 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56]) <;> ring_nf
  let z58 : ℝ := z50+z57
  have hz58 : RationalBound (37928696712524000157060856548643247/50000000000000000000000000000000000) (75857393426764058215813419308987479/100000000000000000000000000000000000) z58 := by
    dsimp only [z58]
    exact rationalBound_add hz50 hz57 (by norm_num) (by norm_num)
  let z59 : ℝ := besselPartial z7 z10 6
  have hz59 : RationalBound (37928696712524000157060856548643247/50000000000000000000000000000000000) (75857393426764058215813419308987479/100000000000000000000000000000000000) z59 := by
    dsimp only [z59]
    rw [show (6:ℕ)=5+1 by norm_num,besselPartial_succ]
    convert hz58 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58]) <;> ring_nf
  let z60 : ℝ := 6
  have hz60 : RationalBound 6 6 z60 := by
    dsimp only [z60]
    constructor <;> norm_num
  let z61 : ℝ := z7+z51
  have hz61 : RationalBound (374330343736592527613060041069656983/50000000000000000000000000000000000) (748660687473185055226120082139313967/100000000000000000000000000000000000) z61 := by
    dsimp only [z61]
    exact rationalBound_add hz7 hz51 (by norm_num) (by norm_num)
  let z62 : ℝ := z60*z61
  have hz62 : RationalBound (1122991031209777582839180123208970949/25000000000000000000000000000000000) (2245982062419555165678360246417941901/50000000000000000000000000000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_mul hz60 hz61
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z63 : ℝ := z57*z10
  have hz63 : RationalBound (13949347078703/12500000000000000000000000000000000) (22318955326429/20000000000000000000000000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_mul hz57 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z64 : ℝ := 1/z62
  have hz64 : RationalBound (69568676711369078742151264837459/3125000000000000000000000000000000) (2226197654763810519748840474798689/100000000000000000000000000000000000) z64 := by
    dsimp only [z64]
    exact rationalBound_inv_pos hz62 (by norm_num) (by norm_num) (by norm_num)
  let z65 : ℝ := z63*z64
  have hz65 : RationalBound (2484320300167/100000000000000000000000000000000000) (38817504691/1562500000000000000000000000000000) z65 := by
    dsimp only [z65]
    exact rationalBound_mul hz63 hz64
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z66 : ℝ := real0F1Term z7 z10 6
  have hz66 : RationalBound (2484320300167/100000000000000000000000000000000000) (38817504691/1562500000000000000000000000000000) z66 := by
    dsimp only [z66]
    rw [show (6:ℕ)=5+1 by norm_num,real0F1Term_succ z7 z10 5 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz65 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65]) <;> ring_nf
  let z67 : ℝ := z59+z66
  have hz67 : RationalBound (75857393425048000314124197417586661/100000000000000000000000000000000000) (75857393426764058215815903629287703/100000000000000000000000000000000000) z67 := by
    dsimp only [z67]
    exact rationalBound_add hz59 hz66 (by norm_num) (by norm_num)
  let z68 : ℝ := besselPartial z7 z10 7
  have hz68 : RationalBound (75857393425048000314124197417586661/100000000000000000000000000000000000) (75857393426764058215815903629287703/100000000000000000000000000000000000) z68 := by
    dsimp only [z68]
    rw [show (7:ℕ)=6+1 by norm_num,besselPartial_succ]
    convert hz67 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67]) <;> ring_nf
  let z69 : ℝ := 7
  have hz69 : RationalBound 7 7 z69 := by
    dsimp only [z69]
    constructor <;> norm_num
  let z70 : ℝ := z7+z60
  have hz70 : RationalBound (424330343736592527613060041069656983/50000000000000000000000000000000000) (848660687473185055226120082139313967/100000000000000000000000000000000000) z70 := by
    dsimp only [z70]
    exact rationalBound_add hz7 hz60 (by norm_num) (by norm_num)
  let z71 : ℝ := z69*z70
  have hz71 : RationalBound (2970312406156147693291420287487598881/50000000000000000000000000000000000) (5940624812312295386582840574975197769/100000000000000000000000000000000000) z71 := by
    dsimp only [z71]
    exact rationalBound_mul hz69 hz70
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z72 : ℝ := z66*z10
  have hz72 : RationalBound (-6210800751/100000000000000000000000000000000000) (-24843203/400000000000000000000000000000000) z72 := by
    dsimp only [z72]
    exact rationalBound_mul hz66 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z73 : ℝ := 1/z71
  have hz73 : RationalBound (1683324619200729535535309491834903/100000000000000000000000000000000000) (210415577400091191941913686479363/12500000000000000000000000000000000) z73 := by
    dsimp only [z73]
    exact rationalBound_inv_pos hz71 (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := z72*z73
  have hz74 : RationalBound (-104547939/100000000000000000000000000000000000) (-52273969/50000000000000000000000000000000000) z74 := by
    dsimp only [z74]
    exact rationalBound_mul hz72 hz73
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z75 : ℝ := real0F1Term z7 z10 7
  have hz75 : RationalBound (-104547939/100000000000000000000000000000000000) (-52273969/50000000000000000000000000000000000) z75 := by
    dsimp only [z75]
    rw [show (7:ℕ)=6+1 by norm_num,real0F1Term_succ z7 z10 6 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz74 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74]) <;> ring_nf
  let z76 : ℝ := z68+z75
  have hz76 : RationalBound (37928696712524000157062098656519361/50000000000000000000000000000000000) (15171478685352811643163180704947953/20000000000000000000000000000000000) z76 := by
    dsimp only [z76]
    exact rationalBound_add hz68 hz75 (by norm_num) (by norm_num)
  let z77 : ℝ := besselPartial z7 z10 8
  have hz77 : RationalBound (37928696712524000157062098656519361/50000000000000000000000000000000000) (15171478685352811643163180704947953/20000000000000000000000000000000000) z77 := by
    dsimp only [z77]
    rw [show (8:ℕ)=7+1 by norm_num,besselPartial_succ]
    convert hz76 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76]) <;> ring_nf
  let z78 : ℝ := 8
  have hz78 : RationalBound 8 8 z78 := by
    dsimp only [z78]
    constructor <;> norm_num
  let z79 : ℝ := z7+z69
  have hz79 : RationalBound (474330343736592527613060041069656983/50000000000000000000000000000000000) (948660687473185055226120082139313967/100000000000000000000000000000000000) z79 := by
    dsimp only [z79]
    exact rationalBound_add hz7 hz69 (by norm_num) (by norm_num)
  let z80 : ℝ := z78*z79
  have hz80 : RationalBound (474330343736592527613060041069656983/6250000000000000000000000000000000) (948660687473185055226120082139313967/12500000000000000000000000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_mul hz78 hz79
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z81 : ℝ := z75*z10
  have hz81 : RationalBound (261369/100000000000000000000000000000000000) (26137/10000000000000000000000000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_mul hz75 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z82 : ℝ := 1/z80
  have hz82 : RationalBound (1317647096064927465556481465165653/100000000000000000000000000000000000) (658823548032463732778240732582827/50000000000000000000000000000000000) z82 := by
    dsimp only [z82]
    exact rationalBound_inv_pos hz80 (by norm_num) (by norm_num) (by norm_num)
  let z83 : ℝ := z81*z82
  have hz83 : RationalBound (3443/100000000000000000000000000000000000) (861/25000000000000000000000000000000000) z83 := by
    dsimp only [z83]
    exact rationalBound_mul hz81 hz82
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z84 : ℝ := real0F1Term z7 z10 8
  have hz84 : RationalBound (3443/100000000000000000000000000000000000) (861/25000000000000000000000000000000000) z84 := by
    dsimp only [z84]
    rw [show (8:ℕ)=7+1 by norm_num,real0F1Term_succ z7 z10 7 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz7.1,hz7.2])]
    convert hz83 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83]) <;> ring_nf
  let z85 : ℝ := real0F1 z7 z10
  have hz85 : RationalBound (37928696712524000157062098656515917/50000000000000000000000000000000000) (75857393426764058215815903524746653/100000000000000000000000000000000000) z85 := by
    dsimp only [z85]
    exact rationalBound_of_error (e := (861/12500000000000000000000000000000000)) hz77 (by
      have h := real0F1_truncation (a := z7) (x := z10)
        (by linarith only [hz7.1]) (by norm_num [z10]) (N := 8) (by norm_num)
      have ht : |z84| ≤ (861/25000000000000000000000000000000000) := by
        apply abs_le.mpr
        constructor <;> linarith only [hz84.1,hz84.2]
      change |real0F1 z7 z10-z77| ≤ 2*|z84| at h
      exact h.trans (by linarith only [ht])) (by norm_num) (by norm_num)
  let z86 : ℝ := -z0
  have hz86 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z86 := by
    dsimp only [z86]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z87 : ℝ := z86*z3
  have hz87 : RationalBound (-445347619272143973980208937460327459/100000000000000000000000000000000000) (-111336904818035993495052079040804251/25000000000000000000000000000000000) z87 := by
    dsimp only [z87]
    exact rationalBound_mul hz86 hz3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z88 : ℝ := z87/2
  have hz88 : RationalBound (-22267380963607198699010446873016373/10000000000000000000000000000000000) (-111336904818035993495052079040804251/50000000000000000000000000000000000) z88 := by
    dsimp only [z88]
    constructor <;> linarith only [hz87.1,hz87.2]
  let z89 : ℝ := z88/2
  have hz89 : RationalBound (-22267380963607198699010446873016373/20000000000000000000000000000000000) (-111336904818035993495052079040804251/100000000000000000000000000000000000) z89 := by
    dsimp only [z89]
    constructor <;> linarith only [hz88.1,hz88.2]
  let z90 : ℝ := z89/2
  have hz90 : RationalBound (-55668452409017996747526117182540933/100000000000000000000000000000000000) (-445347619272143973980208316163217/800000000000000000000000000000000) z90 := by
    dsimp only [z90]
    constructor <;> linarith only [hz89.1,hz89.2]
  let z91 : ℝ := Real.exp z90
  have hz91 : RationalBound (28655301834283030262994484559630631/50000000000000000000000000000000000) (28655301834283030263429121842842581/50000000000000000000000000000000000) z91 := by
    dsimp only [z91]
    exact rationalBound_exp hz90 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z92 : ℝ := z91*z91
  have hz92 : RationalBound (32845052928554575951384272703868293/100000000000000000000000000000000000) (32845052928554575952380645706977989/100000000000000000000000000000000000) z92 := by
    dsimp only [z92]
    exact rationalBound_mul hz91 hz91
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z93 : ℝ := Real.exp z89
  have hz93 : RationalBound (32845052928554575951384272703868293/100000000000000000000000000000000000) (32845052928554575952380645706977989/100000000000000000000000000000000000) z93 := by
    dsimp only [z93]
    rw [exp_eq_half_square]
    exact hz92
  let z94 : ℝ := z93*z93
  have hz94 : RationalBound (2696993754698878815339830845341333/25000000000000000000000000000000000) (43151900075182061048055367447359/400000000000000000000000000000000) z94 := by
    dsimp only [z94]
    exact rationalBound_mul hz93 hz93
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z95 : ℝ := Real.exp z88
  have hz95 : RationalBound (2696993754698878815339830845341333/25000000000000000000000000000000000) (43151900075182061048055367447359/400000000000000000000000000000000) z95 := by
    dsimp only [z95]
    rw [exp_eq_half_square]
    exact hz94
  let z96 : ℝ := z95*z95
  have hz96 : RationalBound (232760810012312195713194174500321/20000000000000000000000000000000000) (1163804050061560978707189452835567/100000000000000000000000000000000000) z96 := by
    dsimp only [z96]
    exact rationalBound_mul hz95 hz95
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z97 : ℝ := Real.exp z87
  have hz97 : RationalBound (232760810012312195713194174500321/20000000000000000000000000000000000) (1163804050061560978707189452835567/100000000000000000000000000000000000) z97 := by
    dsimp only [z97]
    rw [exp_eq_half_square]
    exact hz96
  let z98 : ℝ := (1/20 : ℝ)^z0
  have hz98 : RationalBound (232760810012312195713194174500321/20000000000000000000000000000000000) (1163804050061560978707189452835567/100000000000000000000000000000000000) z98 := by
    dsimp only [z98]
    rw [one_twentieth_rpow]
    convert hz97 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97]) <;> ring_nf
  let z99 : ℝ := z98*z85
  have hz99 : RationalBound (27588481779745027993965253992081/3125000000000000000000000000000000) (882831416971812447275302379265297/100000000000000000000000000000000000) z99 := by
    dsimp only [z99]
    exact rationalBound_mul hz98 hz85
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z100 : ℝ := qsiBesselJ z0 (1/10)
  have hz100 : RationalBound (27588481779745027993965253992081/3125000000000000000000000000000000) (882831416971812447275302379265297/100000000000000000000000000000000000) z100 := by
    dsimp only [z100]
    unfold qsiBesselJ
    norm_num only
    convert hz99 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99]) <;> ring_nf
  exact hz100

end Mukanov


namespace Mukanov

set_option maxHeartbeats 2400000 in
theorem qsiBesselNuMinusOne_bound : RationalBound (26230708223483555987212698904202297/100000000000000000000000000000000000) (1639419264004859655361496825023333/6250000000000000000000000000000000)
    (qsiBesselJ (qsiHankelOrder (1/5)-1) (1/10)) := by
  let z0 : ℝ := qsiHankelOrder (1/5)
  have hz0 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z0 := by
    dsimp only [z0]
    exact qsiHankelBenchmark_constants.1
  let z1 : ℝ := Real.Gamma z0
  have hz1 : RationalBound (88586848318476645280464715688839533/100000000000000000000000000000000000) (88586848320476645325061050149653251/100000000000000000000000000000000000) z1 := by
    dsimp only [z1]
    exact qsiGammaNu_bound
  let z2 : ℝ := Real.Gamma (2-z0)
  have hz2 : RationalBound (5397509654182534774581853988460359/3125000000000000000000000000000000) (86360154467920559244499000166605779/50000000000000000000000000000000000) z2 := by
    dsimp only [z2]
    exact qsiGammaTwoMinusNu_bound
  let z3 : ℝ := Real.log 20
  have hz3 : RationalBound (299573227355399099343522349457219929/100000000000000000000000000000000000) (149786613677699549671761383693441559/50000000000000000000000000000000000) z3 := by
    dsimp only [z3]
    exact qsiHankelBenchmark_constants.2.2.2
  let z4 : ℝ := 1/z1
  have hz4 : RationalBound (14110446682536118489537950807827911/12500000000000000000000000000000000) (2822089336570937205115545266711043/2500000000000000000000000000000000) z4 := by
    dsimp only [z4]
    exact rationalBound_inv_pos hz1 (by norm_num) (by norm_num) (by norm_num)
  let z5 : ℝ := 1/z2
  have hz5 : RationalBound (57897071060211056720528123358293733/100000000000000000000000000000000000) (1447426776522036819987095934172517/2500000000000000000000000000000000) z5 := by
    dsimp only [z5]
    exact rationalBound_inv_pos hz2 (by norm_num) (by norm_num) (by norm_num)
  let z6 : ℝ := 1
  have hz6 : RationalBound 1 1 z6 := by
    dsimp only [z6]
    constructor <;> norm_num
  let z7 : ℝ := -z6
  have hz7 : RationalBound (-1) (-1) z7 := by
    dsimp only [z7]
    exact rationalBound_neg hz6 (by norm_num) (by norm_num)
  let z8 : ℝ := z0+z7
  have hz8 : RationalBound (24330343736592527613060041069656983/50000000000000000000000000000000000) (48660687473185055226120082139313967/100000000000000000000000000000000000) z8 := by
    dsimp only [z8]
    exact rationalBound_add hz0 hz7 (by norm_num) (by norm_num)
  let z9 : ℝ := (-1/400)
  have hz9 : RationalBound (-1/400) (-1/400) z9 := by
    dsimp only [z9]
    constructor <;> norm_num
  let z10 : ℝ := real0F1Term z0 z9 0
  have hz10 : RationalBound (14110446682536118489537950807827911/12500000000000000000000000000000000) (2822089336570937205115545266711043/2500000000000000000000000000000000) z10 := by
    dsimp only [z10]
    rw [real0F1Term_zero]
    convert hz4 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]) <;> ring_nf
  let z11 : ℝ := besselPartial z0 z9 0
  have hz11 : RationalBound 0 0 z11 := by
    dsimp only [z11]
    simp [RationalBound]
  let z12 : ℝ := z11+z10
  have hz12 : RationalBound (14110446682536118489537950807827911/12500000000000000000000000000000000) (2822089336570937205115545266711043/2500000000000000000000000000000000) z12 := by
    dsimp only [z12]
    exact rationalBound_add hz11 hz10 (by norm_num) (by norm_num)
  let z13 : ℝ := besselPartial z0 z9 1
  have hz13 : RationalBound (14110446682536118489537950807827911/12500000000000000000000000000000000) (2822089336570937205115545266711043/2500000000000000000000000000000000) z13 := by
    dsimp only [z13]
    rw [show (1:ℕ)=0+1 by norm_num,besselPartial_succ]
    convert hz12 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12]) <;> ring_nf
  let z14 : ℝ := 0
  have hz14 : RationalBound 0 0 z14 := by
    dsimp only [z14]
    constructor <;> norm_num
  let z15 : ℝ := z0+z14
  have hz15 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z15 := by
    dsimp only [z15]
    exact rationalBound_add hz0 hz14 (by norm_num) (by norm_num)
  let z16 : ℝ := z6*z15
  have hz16 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z16 := by
    dsimp only [z16]
    exact rationalBound_mul hz6 hz15
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z17 : ℝ := z10*z9
  have hz17 : RationalBound (-56441786731418744102310905334221/20000000000000000000000000000000000) (-141104466825361184895379508078279/50000000000000000000000000000000000) z17 := by
    dsimp only [z17]
    exact rationalBound_mul hz10 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z18 : ℝ := 1/z16
  have hz18 : RationalBound (67267279399631246708651620877517631/100000000000000000000000000000000000) (67267279399631246708651620877517633/100000000000000000000000000000000000) z18 := by
    dsimp only [z18]
    exact rationalBound_inv_pos hz16 (by norm_num) (by norm_num) (by norm_num)
  let z19 : ℝ := z17*z18
  have hz19 : RationalBound (-94917135946918608082511397991609/50000000000000000000000000000000000) (-189834271889551381874134860588227/100000000000000000000000000000000000) z19 := by
    dsimp only [z19]
    exact rationalBound_mul hz17 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := real0F1Term z0 z9 1
  have hz20 : RationalBound (-94917135946918608082511397991609/50000000000000000000000000000000000) (-189834271889551381874134860588227/100000000000000000000000000000000000) z20 := by
    dsimp only [z20]
    rw [show (1:ℕ)=0+1 by norm_num,real0F1Term_succ z0 z9 0 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz19 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19]) <;> ring_nf
  let z21 : ℝ := z13+z20
  have hz21 : RationalBound (11269373918839511070013858366664007/10000000000000000000000000000000000) (112693739190947936822747675807853493/100000000000000000000000000000000000) z21 := by
    dsimp only [z21]
    exact rationalBound_add hz13 hz20 (by norm_num) (by norm_num)
  let z22 : ℝ := besselPartial z0 z9 2
  have hz22 : RationalBound (11269373918839511070013858366664007/10000000000000000000000000000000000) (112693739190947936822747675807853493/100000000000000000000000000000000000) z22 := by
    dsimp only [z22]
    rw [show (2:ℕ)=1+1 by norm_num,besselPartial_succ]
    convert hz21 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21]) <;> ring_nf
  let z23 : ℝ := 2
  have hz23 : RationalBound 2 2 z23 := by
    dsimp only [z23]
    constructor <;> norm_num
  let z24 : ℝ := z0+z6
  have hz24 : RationalBound (124330343736592527613060041069656983/50000000000000000000000000000000000) (248660687473185055226120082139313967/100000000000000000000000000000000000) z24 := by
    dsimp only [z24]
    exact rationalBound_add hz0 hz6 (by norm_num) (by norm_num)
  let z25 : ℝ := z23*z24
  have hz25 : RationalBound (124330343736592527613060041069656983/25000000000000000000000000000000000) (248660687473185055226120082139313967/50000000000000000000000000000000000) z25 := by
    dsimp only [z25]
    exact rationalBound_mul hz23 hz24
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z26 : ℝ := z20*z9
  have hz26 : RationalBound (47458567972387845468533715147/10000000000000000000000000000000000) (474585679734593040412556989959/100000000000000000000000000000000000) z26 := by
    dsimp only [z26]
    exact rationalBound_mul hz20 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z27 : ℝ := 1/z25
  have hz27 : RationalBound (10053861048178730418619851681676439/50000000000000000000000000000000000) (20107722096357460837239703363352879/100000000000000000000000000000000000) z27 := by
    dsimp only [z27]
    exact rationalBound_inv_pos hz25 (by norm_num) (by norm_num) (by norm_num)
  let z28 : ℝ := z26*z27
  have hz28 : RationalBound (95428369587986557765107598727/100000000000000000000000000000000000) (47714184795070508443456472463/50000000000000000000000000000000000) z28 := by
    dsimp only [z28]
    exact rationalBound_mul hz26 hz27
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z29 : ℝ := real0F1Term z0 z9 2
  have hz29 : RationalBound (95428369587986557765107598727/100000000000000000000000000000000000) (47714184795070508443456472463/50000000000000000000000000000000000) z29 := by
    dsimp only [z29]
    rw [show (2:ℕ)=1+1 by norm_num,real0F1Term_succ z0 z9 1 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz28 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28]) <;> ring_nf
  let z30 : ℝ := z22+z29
  have hz30 : RationalBound (112693834616764698686696348774238797/100000000000000000000000000000000000) (112693834619317526963764562720798419/100000000000000000000000000000000000) z30 := by
    dsimp only [z30]
    exact rationalBound_add hz22 hz29 (by norm_num) (by norm_num)
  let z31 : ℝ := besselPartial z0 z9 3
  have hz31 : RationalBound (112693834616764698686696348774238797/100000000000000000000000000000000000) (112693834619317526963764562720798419/100000000000000000000000000000000000) z31 := by
    dsimp only [z31]
    rw [show (3:ℕ)=2+1 by norm_num,besselPartial_succ]
    convert hz30 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30]) <;> ring_nf
  let z32 : ℝ := 3
  have hz32 : RationalBound 3 3 z32 := by
    dsimp only [z32]
    constructor <;> norm_num
  let z33 : ℝ := z0+z23
  have hz33 : RationalBound (174330343736592527613060041069656983/50000000000000000000000000000000000) (348660687473185055226120082139313967/100000000000000000000000000000000000) z33 := by
    dsimp only [z33]
    exact rationalBound_add hz0 hz23 (by norm_num) (by norm_num)
  let z34 : ℝ := z32*z33
  have hz34 : RationalBound (522991031209777582839180123208970949/50000000000000000000000000000000000) (1045982062419555165678360246417941901/100000000000000000000000000000000000) z34 := by
    dsimp only [z34]
    exact rationalBound_mul hz32 hz33
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z35 : ℝ := z29*z9
  have hz35 : RationalBound (-238570923975352542217282363/100000000000000000000000000000000000) (-59642730992491598603192249/25000000000000000000000000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_mul hz29 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z36 : ℝ := 1/z34
  have hz36 : RationalBound (2390098348548181786493478485134359/25000000000000000000000000000000000) (9560393394192727145973913940537437/100000000000000000000000000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_inv_pos hz34 (by norm_num) (by norm_num) (by norm_num)
  let z37 : ℝ := z35*z36
  have hz37 : RationalBound (-11404159428102078783626709/50000000000000000000000000000000000) (-1425519928480576290521829/6250000000000000000000000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_mul hz35 hz36
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := real0F1Term z0 z9 3
  have hz38 : RationalBound (-11404159428102078783626709/50000000000000000000000000000000000) (-1425519928480576290521829/6250000000000000000000000000000000) z38 := by
    dsimp only [z38]
    rw [show (3:ℕ)=2+1 by norm_num,real0F1Term_succ z0 z9 2 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz37 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37]) <;> ring_nf
  let z39 : ℝ := z31+z38
  have hz39 : RationalBound (112693834593956379830492191206985379/100000000000000000000000000000000000) (22538766919301841621615068414489831/20000000000000000000000000000000000) z39 := by
    dsimp only [z39]
    exact rationalBound_add hz31 hz38 (by norm_num) (by norm_num)
  let z40 : ℝ := besselPartial z0 z9 4
  have hz40 : RationalBound (112693834593956379830492191206985379/100000000000000000000000000000000000) (22538766919301841621615068414489831/20000000000000000000000000000000000) z40 := by
    dsimp only [z40]
    rw [show (4:ℕ)=3+1 by norm_num,besselPartial_succ]
    convert hz39 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39]) <;> ring_nf
  let z41 : ℝ := 4
  have hz41 : RationalBound 4 4 z41 := by
    dsimp only [z41]
    constructor <;> norm_num
  let z42 : ℝ := z0+z32
  have hz42 : RationalBound (224330343736592527613060041069656983/50000000000000000000000000000000000) (448660687473185055226120082139313967/100000000000000000000000000000000000) z42 := by
    dsimp only [z42]
    exact rationalBound_add hz0 hz32 (by norm_num) (by norm_num)
  let z43 : ℝ := z41*z42
  have hz43 : RationalBound (224330343736592527613060041069656983/12500000000000000000000000000000000) (448660687473185055226120082139313967/25000000000000000000000000000000000) z43 := by
    dsimp only [z43]
    exact rationalBound_mul hz41 hz42
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z44 : ℝ := z38*z9
  have hz44 : RationalBound (57020797139223051620873/100000000000000000000000000000000000) (28510398570255196959067/50000000000000000000000000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_mul hz38 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z45 : ℝ := 1/z43
  have hz45 : RationalBound (5572139636480668069730482984561341/100000000000000000000000000000000000) (2786069818240334034865241492280671/50000000000000000000000000000000000) z45 := by
    dsimp only [z45]
    exact rationalBound_inv_pos hz43 (by norm_num) (by norm_num) (by norm_num)
  let z46 : ℝ := z44*z45
  have hz46 : RationalBound (3177278438431882526769/100000000000000000000000000000000000) (3177278438503615037173/100000000000000000000000000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_mul hz44 hz45
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := real0F1Term z0 z9 4
  have hz47 : RationalBound (3177278438431882526769/100000000000000000000000000000000000) (3177278438503615037173/100000000000000000000000000000000000) z47 := by
    dsimp only [z47]
    rw [show (4:ℕ)=3+1 by norm_num,real0F1Term_succ z0 z9 3 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz46 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46]) <;> ring_nf
  let z48 : ℝ := z40+z47
  have hz48 : RationalBound (28173458648489889277232655772378037/25000000000000000000000000000000000) (14086729324564048173314230710935791/12500000000000000000000000000000000) z48 := by
    dsimp only [z48]
    exact rationalBound_add hz40 hz47 (by norm_num) (by norm_num)
  let z49 : ℝ := besselPartial z0 z9 5
  have hz49 : RationalBound (28173458648489889277232655772378037/25000000000000000000000000000000000) (14086729324564048173314230710935791/12500000000000000000000000000000000) z49 := by
    dsimp only [z49]
    rw [show (5:ℕ)=4+1 by norm_num,besselPartial_succ]
    convert hz48 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48]) <;> ring_nf
  let z50 : ℝ := 5
  have hz50 : RationalBound 5 5 z50 := by
    dsimp only [z50]
    constructor <;> norm_num
  let z51 : ℝ := z0+z41
  have hz51 : RationalBound (274330343736592527613060041069656983/50000000000000000000000000000000000) (548660687473185055226120082139313967/100000000000000000000000000000000000) z51 := by
    dsimp only [z51]
    exact rationalBound_add hz0 hz41 (by norm_num) (by norm_num)
  let z52 : ℝ := z50*z51
  have hz52 : RationalBound (274330343736592527613060041069656983/10000000000000000000000000000000000) (548660687473185055226120082139313967/20000000000000000000000000000000000) z52 := by
    dsimp only [z52]
    exact rationalBound_mul hz50 hz51
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z53 : ℝ := z47*z9
  have hz53 : RationalBound (-7943196096259037593/100000000000000000000000000000000000) (-1985799024019926579/25000000000000000000000000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_mul hz47 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z54 : ℝ := 1/z52
  have hz54 : RationalBound (3645240210686221098968526727493633/100000000000000000000000000000000000) (1822620105343110549484263363746817/50000000000000000000000000000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_inv_pos hz52 (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := z53*z54
  have hz55 : RationalBound (-36193572264311579/12500000000000000000000000000000000) (-11581943124318223/4000000000000000000000000000000000) z55 := by
    dsimp only [z55]
    exact rationalBound_mul hz53 hz54
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z56 : ℝ := real0F1Term z0 z9 5
  have hz56 : RationalBound (-36193572264311579/12500000000000000000000000000000000) (-11581943124318223/4000000000000000000000000000000000) z56 := by
    dsimp only [z56]
    rw [show (5:ℕ)=4+1 by norm_num,real0F1Term_succ z0 z9 4 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz55 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55]) <;> ring_nf
  let z57 : ℝ := z49+z56
  have hz57 : RationalBound (28173458648489889204845511243754879/25000000000000000000000000000000000) (112693834596512385096965267579530753/100000000000000000000000000000000000) z57 := by
    dsimp only [z57]
    exact rationalBound_add hz49 hz56 (by norm_num) (by norm_num)
  let z58 : ℝ := besselPartial z0 z9 6
  have hz58 : RationalBound (28173458648489889204845511243754879/25000000000000000000000000000000000) (112693834596512385096965267579530753/100000000000000000000000000000000000) z58 := by
    dsimp only [z58]
    rw [show (6:ℕ)=5+1 by norm_num,besselPartial_succ]
    convert hz57 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57]) <;> ring_nf
  let z59 : ℝ := 6
  have hz59 : RationalBound 6 6 z59 := by
    dsimp only [z59]
    constructor <;> norm_num
  let z60 : ℝ := z0+z50
  have hz60 : RationalBound (324330343736592527613060041069656983/50000000000000000000000000000000000) (648660687473185055226120082139313967/100000000000000000000000000000000000) z60 := by
    dsimp only [z60]
    exact rationalBound_add hz0 hz50 (by norm_num) (by norm_num)
  let z61 : ℝ := z59*z60
  have hz61 : RationalBound (972991031209777582839180123208970949/25000000000000000000000000000000000) (1945982062419555165678360246417941901/50000000000000000000000000000000000) z61 := by
    dsimp only [z61]
    exact rationalBound_mul hz59 hz60
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z62 : ℝ := z56*z9
  have hz62 : RationalBound (5655245666171/781250000000000000000000000000000) (90483930660779/12500000000000000000000000000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_mul hz56 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z63 : ℝ := 1/z61
  have hz63 : RationalBound (32117459460181269633417427038603/1250000000000000000000000000000000) (2569396756814501570673394163088241/100000000000000000000000000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_inv_pos hz61 (by norm_num) (by norm_num) (by norm_num)
  let z64 : ℝ := z62*z63
  have hz64 : RationalBound (1859912943827/10000000000000000000000000000000000) (18599129438691/100000000000000000000000000000000000) z64 := by
    dsimp only [z64]
    exact rationalBound_mul hz62 hz63
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z65 : ℝ := real0F1Term z0 z9 6
  have hz65 : RationalBound (1859912943827/10000000000000000000000000000000000) (18599129438691/100000000000000000000000000000000000) z65 := by
    dsimp only [z65]
    rw [show (6:ℕ)=5+1 by norm_num,real0F1Term_succ z0 z9 5 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz64 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64]) <;> ring_nf
  let z66 : ℝ := z58+z65
  have hz66 : RationalBound (56346917296979778409700322052228893/50000000000000000000000000000000000) (28173458649128096274245966677242361/25000000000000000000000000000000000) z66 := by
    dsimp only [z66]
    exact rationalBound_add hz58 hz65 (by norm_num) (by norm_num)
  let z67 : ℝ := besselPartial z0 z9 7
  have hz67 : RationalBound (56346917296979778409700322052228893/50000000000000000000000000000000000) (28173458649128096274245966677242361/25000000000000000000000000000000000) z67 := by
    dsimp only [z67]
    rw [show (7:ℕ)=6+1 by norm_num,besselPartial_succ]
    convert hz66 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66]) <;> ring_nf
  let z68 : ℝ := 7
  have hz68 : RationalBound 7 7 z68 := by
    dsimp only [z68]
    constructor <;> norm_num
  let z69 : ℝ := z0+z59
  have hz69 : RationalBound (374330343736592527613060041069656983/50000000000000000000000000000000000) (748660687473185055226120082139313967/100000000000000000000000000000000000) z69 := by
    dsimp only [z69]
    exact rationalBound_add hz0 hz59 (by norm_num) (by norm_num)
  let z70 : ℝ := z68*z69
  have hz70 : RationalBound (2620312406156147693291420287487598881/50000000000000000000000000000000000) (5240624812312295386582840574975197769/100000000000000000000000000000000000) z70 := by
    dsimp only [z70]
    exact rationalBound_mul hz68 hz69
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z71 : ℝ := z65*z9
  have hz71 : RationalBound (-46497823597/100000000000000000000000000000000000) (-9299564719/20000000000000000000000000000000000) z71 := by
    dsimp only [z71]
    exact rationalBound_mul hz65 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z72 : ℝ := 1/z70
  have hz72 : RationalBound (954084709184490222749503060628009/50000000000000000000000000000000000) (1908169418368980445499006121256019/100000000000000000000000000000000000) z72 := by
    dsimp only [z72]
    exact rationalBound_inv_pos hz70 (by norm_num) (by norm_num) (by norm_num)
  let z73 : ℝ := z71*z72
  have hz73 : RationalBound (-887257251/100000000000000000000000000000000000) (-3549029/400000000000000000000000000000000) z73 := by
    dsimp only [z73]
    exact rationalBound_mul hz71 hz72
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := real0F1Term z0 z9 7
  have hz74 : RationalBound (-887257251/100000000000000000000000000000000000) (-3549029/400000000000000000000000000000000) z74 := by
    dsimp only [z74]
    rw [show (7:ℕ)=6+1 by norm_num,real0F1Term_succ z0 z9 6 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz73 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73]) <;> ring_nf
  let z75 : ℝ := z67+z74
  have hz75 : RationalBound (22538766918791911363880128643440107/20000000000000000000000000000000000) (56346917298256192548491932910856097/50000000000000000000000000000000000) z75 := by
    dsimp only [z75]
    exact rationalBound_add hz67 hz74 (by norm_num) (by norm_num)
  let z76 : ℝ := besselPartial z0 z9 8
  have hz76 : RationalBound (22538766918791911363880128643440107/20000000000000000000000000000000000) (56346917298256192548491932910856097/50000000000000000000000000000000000) z76 := by
    dsimp only [z76]
    rw [show (8:ℕ)=7+1 by norm_num,besselPartial_succ]
    convert hz75 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75]) <;> ring_nf
  let z77 : ℝ := 8
  have hz77 : RationalBound 8 8 z77 := by
    dsimp only [z77]
    constructor <;> norm_num
  let z78 : ℝ := z0+z68
  have hz78 : RationalBound (424330343736592527613060041069656983/50000000000000000000000000000000000) (848660687473185055226120082139313967/100000000000000000000000000000000000) z78 := by
    dsimp only [z78]
    exact rationalBound_add hz0 hz68 (by norm_num) (by norm_num)
  let z79 : ℝ := z77*z78
  have hz79 : RationalBound (424330343736592527613060041069656983/6250000000000000000000000000000000) (848660687473185055226120082139313967/12500000000000000000000000000000000) z79 := by
    dsimp only [z79]
    exact rationalBound_mul hz77 hz78
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z80 : ℝ := z74*z9
  have hz80 : RationalBound (2218143/100000000000000000000000000000000000) (69317/3125000000000000000000000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_mul hz74 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z81 : ℝ := 1/z79
  have hz81 : RationalBound (73645452090031917179669790267777/5000000000000000000000000000000000) (1472909041800638343593395805355541/100000000000000000000000000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_inv_pos hz79 (by norm_num) (by norm_num) (by norm_num)
  let z82 : ℝ := z80*z81
  have hz82 : RationalBound (32671/100000000000000000000000000000000000) (1021/3125000000000000000000000000000000) z82 := by
    dsimp only [z82]
    exact rationalBound_mul hz80 hz81
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z83 : ℝ := real0F1Term z0 z9 8
  have hz83 : RationalBound (32671/100000000000000000000000000000000000) (1021/3125000000000000000000000000000000) z83 := by
    dsimp only [z83]
    rw [show (8:ℕ)=7+1 by norm_num,real0F1Term_succ z0 z9 7 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz0.1,hz0.2])]
    convert hz82 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82]) <;> ring_nf
  let z84 : ℝ := real0F1 z0 z9
  have hz84 : RationalBound (112693834593959556819400643217135191/100000000000000000000000000000000000) (56346917298256192548491932910888769/50000000000000000000000000000000000) z84 := by
    dsimp only [z84]
    exact rationalBound_of_error (e := (1021/1562500000000000000000000000000000)) hz76 (by
      have h := real0F1_truncation (a := z0) (x := z9)
        (by linarith only [hz0.1]) (by norm_num [z9]) (N := 8) (by norm_num)
      have ht : |z83| ≤ (1021/3125000000000000000000000000000000) := by
        apply abs_le.mpr
        constructor <;> linarith only [hz83.1,hz83.2]
      change |real0F1 z0 z9-z76| ≤ 2*|z83| at h
      exact h.trans (by linarith only [ht])) (by norm_num) (by norm_num)
  let z85 : ℝ := -z8
  have hz85 : RationalBound (-48660687473185055226120082139313967/100000000000000000000000000000000000) (-24330343736592527613060041069656983/50000000000000000000000000000000000) z85 := by
    dsimp only [z85]
    exact rationalBound_neg hz8 (by norm_num) (by norm_num)
  let z86 : ℝ := z85*z3
  have hz86 : RationalBound (-145774391916744874636686170073444341/100000000000000000000000000000000000) (-5830975676669794985467438668239883/4000000000000000000000000000000000) z86 := by
    dsimp only [z86]
    exact rationalBound_mul hz85 hz3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z87 : ℝ := z86/2
  have hz87 : RationalBound (-72887195958372437318343085036722171/100000000000000000000000000000000000) (-72887195958372437318342983352998537/100000000000000000000000000000000000) z87 := by
    dsimp only [z87]
    constructor <;> linarith only [hz86.1,hz86.2]
  let z88 : ℝ := Real.exp z87
  have hz88 : RationalBound (12061322740798171747461532861497903/25000000000000000000000000000000000) (48245290963192687100991823321508591/100000000000000000000000000000000000) z88 := by
    dsimp only [z88]
    exact rationalBound_exp hz87 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z89 : ℝ := z88*z88
  have hz89 : RationalBound (2909510125153902433936074505874593/12500000000000000000000000000000000) (5819020250307804894683430230947577/25000000000000000000000000000000000) z89 := by
    dsimp only [z89]
    exact rationalBound_mul hz88 hz88
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z90 : ℝ := Real.exp z86
  have hz90 : RationalBound (2909510125153902433936074505874593/12500000000000000000000000000000000) (5819020250307804894683430230947577/25000000000000000000000000000000000) z90 := by
    dsimp only [z90]
    rw [exp_eq_half_square]
    exact hz89
  let z91 : ℝ := (1/20 : ℝ)^z8
  have hz91 : RationalBound (2909510125153902433936074505874593/12500000000000000000000000000000000) (5819020250307804894683430230947577/25000000000000000000000000000000000) z91 := by
    dsimp only [z91]
    rw [one_twentieth_rpow]
    convert hz90 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90]) <;> ring_nf
  let z92 : ℝ := z91*z84
  have hz92 : RationalBound (26230708223483555987212698904202297/100000000000000000000000000000000000) (1639419264004859655361496825023333/6250000000000000000000000000000000) z92 := by
    dsimp only [z92]
    exact rationalBound_mul hz91 hz84
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z93 : ℝ := qsiBesselJ z8 (1/10)
  have hz93 : RationalBound (26230708223483555987212698904202297/100000000000000000000000000000000000) (1639419264004859655361496825023333/6250000000000000000000000000000000) z93 := by
    dsimp only [z93]
    unfold qsiBesselJ
    norm_num only
    convert hz92 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92]) <;> ring_nf
  exact hz93

end Mukanov


namespace Mukanov

set_option maxHeartbeats 2400000 in
theorem qsiBesselNegNu_bound : RationalBound (-152074050064815834184109600630892133/6250000000000000000000000000000000) (-1216592400504438855283106355295736843/50000000000000000000000000000000000)
    (qsiBesselJ (-(qsiHankelOrder (1/5))) (1/10)) := by
  let z0 : ℝ := qsiHankelOrder (1/5)
  have hz0 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z0 := by
    dsimp only [z0]
    exact qsiHankelBenchmark_constants.1
  let z1 : ℝ := Real.Gamma z0
  have hz1 : RationalBound (88586848318476645280464715688839533/100000000000000000000000000000000000) (88586848320476645325061050149653251/100000000000000000000000000000000000) z1 := by
    dsimp only [z1]
    exact qsiGammaNu_bound
  let z2 : ℝ := Real.Gamma (2-z0)
  have hz2 : RationalBound (5397509654182534774581853988460359/3125000000000000000000000000000000) (86360154467920559244499000166605779/50000000000000000000000000000000000) z2 := by
    dsimp only [z2]
    exact qsiGammaTwoMinusNu_bound
  let z3 : ℝ := Real.log 20
  have hz3 : RationalBound (299573227355399099343522349457219929/100000000000000000000000000000000000) (149786613677699549671761383693441559/50000000000000000000000000000000000) z3 := by
    dsimp only [z3]
    exact qsiHankelBenchmark_constants.2.2.2
  let z4 : ℝ := 1/z1
  have hz4 : RationalBound (14110446682536118489537950807827911/12500000000000000000000000000000000) (2822089336570937205115545266711043/2500000000000000000000000000000000) z4 := by
    dsimp only [z4]
    exact rationalBound_inv_pos hz1 (by norm_num) (by norm_num) (by norm_num)
  let z5 : ℝ := 1/z2
  have hz5 : RationalBound (57897071060211056720528123358293733/100000000000000000000000000000000000) (1447426776522036819987095934172517/2500000000000000000000000000000000) z5 := by
    dsimp only [z5]
    exact rationalBound_inv_pos hz2 (by norm_num) (by norm_num) (by norm_num)
  let z6 : ℝ := -z0
  have hz6 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z6 := by
    dsimp only [z6]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z7 : ℝ := 1
  have hz7 : RationalBound 1 1 z7 := by
    dsimp only [z7]
    constructor <;> norm_num
  let z8 : ℝ := -z0
  have hz8 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z8 := by
    dsimp only [z8]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z9 : ℝ := z7+z8
  have hz9 : RationalBound (-48660687473185055226120082139313967/100000000000000000000000000000000000) (-24330343736592527613060041069656983/50000000000000000000000000000000000) z9 := by
    dsimp only [z9]
    exact rationalBound_add hz7 hz8 (by norm_num) (by norm_num)
  let z10 : ℝ := z9*z5
  have hz10 : RationalBound (-1408655640253170029684247645343319/5000000000000000000000000000000000) (-5634622560947434304146866270214323/20000000000000000000000000000000000) z10 := by
    dsimp only [z10]
    exact rationalBound_mul hz9 hz5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z11 : ℝ := (-1/400)
  have hz11 : RationalBound (-1/400) (-1/400) z11 := by
    dsimp only [z11]
    constructor <;> norm_num
  let z12 : ℝ := real0F1Term z9 z11 0
  have hz12 : RationalBound (-1408655640253170029684247645343319/5000000000000000000000000000000000) (-5634622560947434304146866270214323/20000000000000000000000000000000000) z12 := by
    dsimp only [z12]
    rw [real0F1Term_zero]
    rw [real_Gamma_reciprocal_recurrence z9]
    convert hz10 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11]) <;> ring_nf
  let z13 : ℝ := besselPartial z9 z11 0
  have hz13 : RationalBound 0 0 z13 := by
    dsimp only [z13]
    simp [RationalBound]
  let z14 : ℝ := z13+z12
  have hz14 : RationalBound (-1408655640253170029684247645343319/5000000000000000000000000000000000) (-5634622560947434304146866270214323/20000000000000000000000000000000000) z14 := by
    dsimp only [z14]
    exact rationalBound_add hz13 hz12 (by norm_num) (by norm_num)
  let z15 : ℝ := besselPartial z9 z11 1
  have hz15 : RationalBound (-1408655640253170029684247645343319/5000000000000000000000000000000000) (-5634622560947434304146866270214323/20000000000000000000000000000000000) z15 := by
    dsimp only [z15]
    rw [show (1:ℕ)=0+1 by norm_num,besselPartial_succ]
    convert hz14 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14]) <;> ring_nf
  let z16 : ℝ := 0
  have hz16 : RationalBound 0 0 z16 := by
    dsimp only [z16]
    constructor <;> norm_num
  let z17 : ℝ := z9+z16
  have hz17 : RationalBound (-48660687473185055226120082139313967/100000000000000000000000000000000000) (-24330343736592527613060041069656983/50000000000000000000000000000000000) z17 := by
    dsimp only [z17]
    exact rationalBound_add hz9 hz16 (by norm_num) (by norm_num)
  let z18 : ℝ := z7*z17
  have hz18 : RationalBound (-48660687473185055226120082139313967/100000000000000000000000000000000000) (-24330343736592527613060041069656983/50000000000000000000000000000000000) z18 := by
    dsimp only [z18]
    exact rationalBound_mul hz7 hz17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z19 : ℝ := z12*z11
  have hz19 : RationalBound (70432782011842928801835828377679/100000000000000000000000000000000000) (35216391006329250742106191133583/50000000000000000000000000000000000) z19 := by
    dsimp only [z19]
    exact rationalBound_mul hz12 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := 1/z18
  have hz20 : RationalBound (-41100940078212405822499187130465119/20000000000000000000000000000000000) (-20550470039106202911249593565232559/10000000000000000000000000000000000) z20 := by
    dsimp only [z20]
    exact rationalBound_inv_neg hz18 (by norm_num) (by norm_num) (by norm_num)
  let z21 : ℝ := z19*z20
  have hz21 : RationalBound (-36185669413050920499677398354313/25000000000000000000000000000000000) (-72371338825263820900660154197867/50000000000000000000000000000000000) z21 := by
    dsimp only [z21]
    exact rationalBound_mul hz19 hz20
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z22 : ℝ := real0F1Term z9 z11 1
  have hz22 : RationalBound (-36185669413050920499677398354313/25000000000000000000000000000000000) (-72371338825263820900660154197867/50000000000000000000000000000000000) z22 := by
    dsimp only [z22]
    rw [show (1:ℕ)=0+1 by norm_num,real0F1Term_succ z9 z11 0 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz21 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21]) <;> ring_nf
  let z23 : ℝ := z15+z22
  have hz23 : RationalBound (-1769865967669725267230228906267727/6250000000000000000000000000000000) (-28317855482387699162535651659467349/100000000000000000000000000000000000) z23 := by
    dsimp only [z23]
    exact rationalBound_add hz15 hz22 (by norm_num) (by norm_num)
  let z24 : ℝ := besselPartial z9 z11 2
  have hz24 : RationalBound (-1769865967669725267230228906267727/6250000000000000000000000000000000) (-28317855482387699162535651659467349/100000000000000000000000000000000000) z24 := by
    dsimp only [z24]
    rw [show (2:ℕ)=1+1 by norm_num,besselPartial_succ]
    convert hz23 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23]) <;> ring_nf
  let z25 : ℝ := 2
  have hz25 : RationalBound 2 2 z25 := by
    dsimp only [z25]
    constructor <;> norm_num
  let z26 : ℝ := z9+z7
  have hz26 : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) z26 := by
    dsimp only [z26]
    exact rationalBound_add hz9 hz7 (by norm_num) (by norm_num)
  let z27 : ℝ := z25*z26
  have hz27 : RationalBound (51339312526814944773879917860686033/50000000000000000000000000000000000) (25669656263407472386939958930343017/25000000000000000000000000000000000) z27 := by
    dsimp only [z27]
    exact rationalBound_mul hz25 hz26
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z28 : ℝ := z22*z11
  have hz28 : RationalBound (361856694126319104503300770989/100000000000000000000000000000000000) (45232086766313650624596747943/12500000000000000000000000000000000) z28 := by
    dsimp only [z28]
    exact rationalBound_mul hz22 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z29 : ℝ := 1/z27
  have hz29 : RationalBound (97391253484129903694446950318244123/100000000000000000000000000000000000) (48695626742064951847223475159122063/50000000000000000000000000000000000) z29 := by
    dsimp only [z29]
    exact rationalBound_inv_pos hz27 (by norm_num) (by norm_num) (by norm_num)
  let z30 : ℝ := z28*z29
  have hz30 : RationalBound (352416770225856043439802202209/100000000000000000000000000000000000) (352416770229936834832640476621/100000000000000000000000000000000000) z30 := by
    dsimp only [z30]
    exact rationalBound_mul hz28 hz29
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z31 : ℝ := real0F1Term z9 z11 2
  have hz31 : RationalBound (352416770225856043439802202209/100000000000000000000000000000000000) (352416770229936834832640476621/100000000000000000000000000000000000) z31 := by
    dsimp only [z31]
    rw [show (2:ℕ)=1+1 by norm_num,real0F1Term_succ z9 z11 1 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz30 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30]) <;> ring_nf
  let z32 : ℝ := z24+z31
  have hz32 : RationalBound (-28317503065945378419640222698081423/100000000000000000000000000000000000) (-3539687883202183653212602377373841/12500000000000000000000000000000000) z32 := by
    dsimp only [z32]
    exact rationalBound_add hz24 hz31 (by norm_num) (by norm_num)
  let z33 : ℝ := besselPartial z9 z11 3
  have hz33 : RationalBound (-28317503065945378419640222698081423/100000000000000000000000000000000000) (-3539687883202183653212602377373841/12500000000000000000000000000000000) z33 := by
    dsimp only [z33]
    rw [show (3:ℕ)=2+1 by norm_num,besselPartial_succ]
    convert hz32 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32]) <;> ring_nf
  let z34 : ℝ := 3
  have hz34 : RationalBound 3 3 z34 := by
    dsimp only [z34]
    constructor <;> norm_num
  let z35 : ℝ := z9+z25
  have hz35 : RationalBound (151339312526814944773879917860686033/100000000000000000000000000000000000) (75669656263407472386939958930343017/50000000000000000000000000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_add hz9 hz25 (by norm_num) (by norm_num)
  let z36 : ℝ := z34*z35
  have hz36 : RationalBound (454017937580444834321639753582058099/100000000000000000000000000000000000) (227008968790222417160819876791029051/50000000000000000000000000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_mul hz34 hz35
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z37 : ℝ := z31*z11
  have hz37 : RationalBound (-110130240696855260885200149/12500000000000000000000000000000000) (-176208385112928021719901101/20000000000000000000000000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_mul hz31 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := 1/z36
  have hz38 : RationalBound (22025561486165196623766327056421893/100000000000000000000000000000000000) (11012780743082598311883163528210947/50000000000000000000000000000000000) z38 := by
    dsimp only [z38]
    exact rationalBound_inv_pos hz36 (by norm_num) (by norm_num) (by norm_num)
  let z39 : ℝ := z37*z38
  have hz39 : RationalBound (-194054431036380654352579209/100000000000000000000000000000000000) (-4851360775853340282729997/2500000000000000000000000000000000) z39 := by
    dsimp only [z39]
    exact rationalBound_mul hz37 hz38
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z40 : ℝ := real0F1Term z9 z11 3
  have hz40 : RationalBound (-194054431036380654352579209/100000000000000000000000000000000000) (-4851360775853340282729997/2500000000000000000000000000000000) z40 := by
    dsimp only [z40]
    rw [show (3:ℕ)=2+1 by norm_num,real0F1Term_succ z9 z11 2 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz39 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39]) <;> ring_nf
  let z41 : ℝ := z33+z40
  have hz41 : RationalBound (-3539687907499976182002609631332579/12500000000000000000000000000000000) (-1769843953729493766239651895511913/6250000000000000000000000000000000) z41 := by
    dsimp only [z41]
    exact rationalBound_add hz33 hz40 (by norm_num) (by norm_num)
  let z42 : ℝ := besselPartial z9 z11 4
  have hz42 : RationalBound (-3539687907499976182002609631332579/12500000000000000000000000000000000) (-1769843953729493766239651895511913/6250000000000000000000000000000000) z42 := by
    dsimp only [z42]
    rw [show (4:ℕ)=3+1 by norm_num,besselPartial_succ]
    convert hz41 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41]) <;> ring_nf
  let z43 : ℝ := 4
  have hz43 : RationalBound 4 4 z43 := by
    dsimp only [z43]
    constructor <;> norm_num
  let z44 : ℝ := z9+z34
  have hz44 : RationalBound (251339312526814944773879917860686033/100000000000000000000000000000000000) (125669656263407472386939958930343017/50000000000000000000000000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_add hz9 hz34 (by norm_num) (by norm_num)
  let z45 : ℝ := z43*z44
  have hz45 : RationalBound (251339312526814944773879917860686033/25000000000000000000000000000000000) (125669656263407472386939958930343017/12500000000000000000000000000000000) z45 := by
    dsimp only [z45]
    exact rationalBound_mul hz43 hz44
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z46 : ℝ := z40*z11
  have hz46 : RationalBound (485136077585334028272999/100000000000000000000000000000000000) (485136077590951635881449/100000000000000000000000000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_mul hz40 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := 1/z45
  have hz47 : RationalBound (4973356485434962429533358249993781/50000000000000000000000000000000000) (9946712970869924859066716499987563/100000000000000000000000000000000000) z47 := by
    dsimp only [z47]
    exact rationalBound_inv_pos hz45 (by norm_num) (by norm_num) (by norm_num)
  let z48 : ℝ := z46*z47
  have hz48 : RationalBound (48255093155550001947269/100000000000000000000000000000000000) (48255093156108769251913/100000000000000000000000000000000000) z48 := by
    dsimp only [z48]
    exact rationalBound_mul hz46 hz47
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z49 : ℝ := real0F1Term z9 z11 4
  have hz49 : RationalBound (48255093155550001947269/100000000000000000000000000000000000) (48255093156108769251913/100000000000000000000000000000000000) z49 := by
    dsimp only [z49]
    rw [show (4:ℕ)=3+1 by norm_num,real0F1Term_succ z9 z11 3 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz48 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48]) <;> ring_nf
  let z50 : ℝ := z42+z49
  have hz50 : RationalBound (-28317503259951554362865327048713363/100000000000000000000000000000000000) (-5663500651924729033335664311787739/20000000000000000000000000000000000) z50 := by
    dsimp only [z50]
    exact rationalBound_add hz42 hz49 (by norm_num) (by norm_num)
  let z51 : ℝ := besselPartial z9 z11 5
  have hz51 : RationalBound (-28317503259951554362865327048713363/100000000000000000000000000000000000) (-5663500651924729033335664311787739/20000000000000000000000000000000000) z51 := by
    dsimp only [z51]
    rw [show (5:ℕ)=4+1 by norm_num,besselPartial_succ]
    convert hz50 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50]) <;> ring_nf
  let z52 : ℝ := 5
  have hz52 : RationalBound 5 5 z52 := by
    dsimp only [z52]
    constructor <;> norm_num
  let z53 : ℝ := z9+z43
  have hz53 : RationalBound (351339312526814944773879917860686033/100000000000000000000000000000000000) (175669656263407472386939958930343017/50000000000000000000000000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_add hz9 hz43 (by norm_num) (by norm_num)
  let z54 : ℝ := z52*z53
  have hz54 : RationalBound (351339312526814944773879917860686033/20000000000000000000000000000000000) (175669656263407472386939958930343017/10000000000000000000000000000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_mul hz52 hz53
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := z49*z11
  have hz55 : RationalBound (-12063773289027192313/10000000000000000000000000000000000) (-30159433222218751217/25000000000000000000000000000000000) z55 := by
    dsimp only [z55]
    exact rationalBound_mul hz49 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z56 : ℝ := 1/z54
  have hz56 : RationalBound (5692502742195568716332778254842597/100000000000000000000000000000000000) (2846251371097784358166389127421299/50000000000000000000000000000000000) z56 := by
    dsimp only [z56]
    exact rationalBound_inv_pos hz54 (by norm_num) (by norm_num) (by norm_num)
  let z57 : ℝ := z55*z56
  have hz57 : RationalBound (-3433653126450647371/50000000000000000000000000000000000) (-686730625282177513/10000000000000000000000000000000000) z57 := by
    dsimp only [z57]
    exact rationalBound_mul hz55 hz56
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z58 : ℝ := real0F1Term z9 z11 5
  have hz58 : RationalBound (-3433653126450647371/50000000000000000000000000000000000) (-686730625282177513/10000000000000000000000000000000000) z58 := by
    dsimp only [z58]
    rw [show (5:ℕ)=4+1 by norm_num,real0F1Term_succ z9 z11 4 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz57 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57]) <;> ring_nf
  let z59 : ℝ := z51+z58
  have hz59 : RationalBound (-5663500651990312246034315990001621/20000000000000000000000000000000000) (-1132700130384946081359382975228553/4000000000000000000000000000000000) z59 := by
    dsimp only [z59]
    exact rationalBound_add hz51 hz58 (by norm_num) (by norm_num)
  let z60 : ℝ := besselPartial z9 z11 6
  have hz60 : RationalBound (-5663500651990312246034315990001621/20000000000000000000000000000000000) (-1132700130384946081359382975228553/4000000000000000000000000000000000) z60 := by
    dsimp only [z60]
    rw [show (6:ℕ)=5+1 by norm_num,besselPartial_succ]
    convert hz59 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59]) <;> ring_nf
  let z61 : ℝ := 6
  have hz61 : RationalBound 6 6 z61 := by
    dsimp only [z61]
    constructor <;> norm_num
  let z62 : ℝ := z9+z52
  have hz62 : RationalBound (451339312526814944773879917860686033/100000000000000000000000000000000000) (225669656263407472386939958930343017/50000000000000000000000000000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_add hz9 hz52 (by norm_num) (by norm_num)
  let z63 : ℝ := z61*z62
  have hz63 : RationalBound (1354017937580444834321639753582058099/50000000000000000000000000000000000) (677008968790222417160819876791029051/25000000000000000000000000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_mul hz61 hz62
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z64 : ℝ := z58*z11
  have hz64 : RationalBound (17168265632054437/100000000000000000000000000000000000) (17168265632253237/100000000000000000000000000000000000) z64 := by
    dsimp only [z64]
    exact rationalBound_mul hz58 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z65 : ℝ := 1/z63
  have hz65 : RationalBound (3692713265626837600996942301170533/100000000000000000000000000000000000) (1846356632813418800498471150585267/50000000000000000000000000000000000) z65 := by
    dsimp only [z65]
    exact rationalBound_inv_pos hz63 (by norm_num) (by norm_num) (by norm_num)
  let z66 : ℝ := z64*z65
  have hz66 : RationalBound (633974822472927/100000000000000000000000000000000000) (633974822480269/100000000000000000000000000000000000) z66 := by
    dsimp only [z66]
    exact rationalBound_mul hz64 hz65
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z67 : ℝ := real0F1Term z9 z11 6
  have hz67 : RationalBound (633974822472927/100000000000000000000000000000000000) (633974822480269/100000000000000000000000000000000000) z67 := by
    dsimp only [z67]
    rw [show (6:ℕ)=5+1 by norm_num,real0F1Term_succ z9 z11 5 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz66 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66]) <;> ring_nf
  let z68 : ℝ := z60+z67
  have hz68 : RationalBound (-14158751629975780614768802563767589/50000000000000000000000000000000000) (-7079375814905913008337649889558389/25000000000000000000000000000000000) z68 := by
    dsimp only [z68]
    exact rationalBound_add hz60 hz67 (by norm_num) (by norm_num)
  let z69 : ℝ := besselPartial z9 z11 7
  have hz69 : RationalBound (-14158751629975780614768802563767589/50000000000000000000000000000000000) (-7079375814905913008337649889558389/25000000000000000000000000000000000) z69 := by
    dsimp only [z69]
    rw [show (7:ℕ)=6+1 by norm_num,besselPartial_succ]
    convert hz68 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68]) <;> ring_nf
  let z70 : ℝ := 7
  have hz70 : RationalBound 7 7 z70 := by
    dsimp only [z70]
    constructor <;> norm_num
  let z71 : ℝ := z9+z61
  have hz71 : RationalBound (551339312526814944773879917860686033/100000000000000000000000000000000000) (275669656263407472386939958930343017/50000000000000000000000000000000000) z71 := by
    dsimp only [z71]
    exact rationalBound_add hz9 hz61 (by norm_num) (by norm_num)
  let z72 : ℝ := z70*z71
  have hz72 : RationalBound (3859375187687704613417159425024802231/100000000000000000000000000000000000) (1929687593843852306708579712512401119/50000000000000000000000000000000000) z72 := by
    dsimp only [z72]
    exact rationalBound_mul hz70 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z73 : ℝ := z67*z11
  have hz73 : RationalBound (-1584937056201/100000000000000000000000000000000000) (-792468528091/50000000000000000000000000000000000) z73 := by
    dsimp only [z73]
    exact rationalBound_mul hz67 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := 1/z72
  have hz74 : RationalBound (2591092991399826138754068580402753/100000000000000000000000000000000000) (1295546495699913069377034290201377/50000000000000000000000000000000000) z74 := by
    dsimp only [z74]
    exact rationalBound_inv_pos hz72 (by norm_num) (by norm_num) (by norm_num)
  let z75 : ℝ := z73*z74
  have hz75 : RationalBound (-20533596491/50000000000000000000000000000000000) (-2053359649/5000000000000000000000000000000000) z75 := by
    dsimp only [z75]
    exact rationalBound_mul hz73 hz74
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z76 : ℝ := real0F1Term z9 z11 7
  have hz76 : RationalBound (-20533596491/50000000000000000000000000000000000) (-2053359649/5000000000000000000000000000000000) z76 := by
    dsimp only [z76]
    rw [show (7:ℕ)=6+1 by norm_num,real0F1Term_succ z9 z11 6 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz75 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75]) <;> ring_nf
  let z77 : ℝ := z69+z76
  have hz77 : RationalBound (-176984395374697257684610288717051/625000000000000000000000000000000) (-3539687907452956504168830078178317/12500000000000000000000000000000000) z77 := by
    dsimp only [z77]
    exact rationalBound_add hz69 hz76 (by norm_num) (by norm_num)
  let z78 : ℝ := besselPartial z9 z11 8
  have hz78 : RationalBound (-176984395374697257684610288717051/625000000000000000000000000000000) (-3539687907452956504168830078178317/12500000000000000000000000000000000) z78 := by
    dsimp only [z78]
    rw [show (8:ℕ)=7+1 by norm_num,besselPartial_succ]
    convert hz77 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77]) <;> ring_nf
  let z79 : ℝ := 8
  have hz79 : RationalBound 8 8 z79 := by
    dsimp only [z79]
    constructor <;> norm_num
  let z80 : ℝ := z9+z70
  have hz80 : RationalBound (651339312526814944773879917860686033/100000000000000000000000000000000000) (325669656263407472386939958930343017/50000000000000000000000000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_add hz9 hz70 (by norm_num) (by norm_num)
  let z81 : ℝ := z79*z80
  have hz81 : RationalBound (651339312526814944773879917860686033/12500000000000000000000000000000000) (325669656263407472386939958930343017/6250000000000000000000000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_mul hz79 hz80
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z82 : ℝ := z76*z11
  have hz82 : RationalBound (51333991/50000000000000000000000000000000000) (102667983/100000000000000000000000000000000000) z82 := by
    dsimp only [z82]
    exact rationalBound_mul hz76 hz11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z83 : ℝ := 1/z81
  have hz83 : RationalBound (479780651942661158372167868050713/25000000000000000000000000000000000) (1919122607770644633488671472202853/100000000000000000000000000000000000) z83 := by
    dsimp only [z83]
    exact rationalBound_inv_pos hz81 (by norm_num) (by norm_num) (by norm_num)
  let z84 : ℝ := z82*z83
  have hz84 : RationalBound (492581/25000000000000000000000000000000000) (78813/4000000000000000000000000000000000) z84 := by
    dsimp only [z84]
    exact rationalBound_mul hz82 hz83
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z85 : ℝ := real0F1Term z9 z11 8
  have hz85 : RationalBound (492581/25000000000000000000000000000000000) (78813/4000000000000000000000000000000000) z85 := by
    dsimp only [z85]
    rw [show (8:ℕ)=7+1 by norm_num,real0F1Term_succ z9 z11 7 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz9.1,hz9.2])]
    convert hz84 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84]) <;> ring_nf
  let z86 : ℝ := real0F1 z9 z11
  have hz86 : RationalBound (-2831750325995156122953764619866881/10000000000000000000000000000000000) (-14158751629811826016675320310742943/50000000000000000000000000000000000) z86 := by
    dsimp only [z86]
    exact rationalBound_of_error (e := (78813/2000000000000000000000000000000000)) hz78 (by
      have h := real0F1_truncation (a := z9) (x := z11)
        (by linarith only [hz9.1]) (by norm_num [z11]) (N := 8) (by norm_num)
      have ht : |z85| ≤ (78813/4000000000000000000000000000000000) := by
        apply abs_le.mpr
        constructor <;> linarith only [hz85.1,hz85.2]
      change |real0F1 z9 z11-z78| ≤ 2*|z85| at h
      exact h.trans (by linarith only [ht])) (by norm_num) (by norm_num)
  let z87 : ℝ := -z6
  have hz87 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z87 := by
    dsimp only [z87]
    exact rationalBound_neg hz6 (by norm_num) (by norm_num)
  let z88 : ℝ := z87*z3
  have hz88 : RationalBound (111336904818035993495052079040804251/25000000000000000000000000000000000) (445347619272143973980208937460327459/100000000000000000000000000000000000) z88 := by
    dsimp only [z88]
    exact rationalBound_mul hz87 hz3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z89 : ℝ := z88/2
  have hz89 : RationalBound (111336904818035993495052079040804251/50000000000000000000000000000000000) (22267380963607198699010446873016373/10000000000000000000000000000000000) z89 := by
    dsimp only [z89]
    constructor <;> linarith only [hz88.1,hz88.2]
  let z90 : ℝ := z89/2
  have hz90 : RationalBound (111336904818035993495052079040804251/100000000000000000000000000000000000) (22267380963607198699010446873016373/20000000000000000000000000000000000) z90 := by
    dsimp only [z90]
    constructor <;> linarith only [hz89.1,hz89.2]
  let z91 : ℝ := z90/2
  have hz91 : RationalBound (445347619272143973980208316163217/800000000000000000000000000000000) (55668452409017996747526117182540933/100000000000000000000000000000000000) z91 := by
    dsimp only [z91]
    constructor <;> linarith only [hz90.1,hz90.2]
  let z92 : ℝ := Real.exp z91
  have hz92 : RationalBound (21810972489993239926303730576625491/12500000000000000000000000000000000) (1744877799199459194112992101817291/1000000000000000000000000000000000) z92 := by
    dsimp only [z92]
    exact rationalBound_exp hz91 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z93 : ℝ := z92*z92
  have hz93 : RationalBound (304459853413914824023782806835774221/100000000000000000000000000000000000) (304459853413914824026816680196288151/100000000000000000000000000000000000) z93 := by
    dsimp only [z93]
    exact rationalBound_mul hz92 hz92
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z94 : ℝ := Real.exp z90
  have hz94 : RationalBound (304459853413914824023782806835774221/100000000000000000000000000000000000) (304459853413914824026816680196288151/100000000000000000000000000000000000) z94 := by
    dsimp only [z94]
    rw [exp_eq_half_square]
    exact hz93
  let z95 : ℝ := z94*z94
  have hz95 : RationalBound (37078320936329000849971618117173407/4000000000000000000000000000000000) (463479011704112510633882152850852111/50000000000000000000000000000000000) z95 := by
    dsimp only [z95]
    exact rationalBound_mul hz94 hz94
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z96 : ℝ := Real.exp z89
  have hz96 : RationalBound (37078320936329000849971618117173407/4000000000000000000000000000000000) (463479011704112510633882152850852111/50000000000000000000000000000000000) z96 := by
    dsimp only [z96]
    rw [exp_eq_half_square]
    exact hz95
  let z97 : ℝ := z96*z96
  have hz97 : RationalBound (2148127942902208616098495511935714567/25000000000000000000000000000000000) (1718502354321766892947294353751010733/20000000000000000000000000000000000) z97 := by
    dsimp only [z97]
    exact rationalBound_mul hz96 hz96
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z98 : ℝ := Real.exp z88
  have hz98 : RationalBound (2148127942902208616098495511935714567/25000000000000000000000000000000000) (1718502354321766892947294353751010733/20000000000000000000000000000000000) z98 := by
    dsimp only [z98]
    rw [exp_eq_half_square]
    exact hz97
  let z99 : ℝ := (1/20 : ℝ)^z6
  have hz99 : RationalBound (2148127942902208616098495511935714567/25000000000000000000000000000000000) (1718502354321766892947294353751010733/20000000000000000000000000000000000) z99 := by
    dsimp only [z99]
    rw [one_twentieth_rpow]
    convert hz98 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98]) <;> ring_nf
  let z100 : ℝ := z99*z86
  have hz100 : RationalBound (-152074050064815834184109600630892133/6250000000000000000000000000000000) (-1216592400504438855283106355295736843/50000000000000000000000000000000000) z100 := by
    dsimp only [z100]
    exact rationalBound_mul hz99 hz86
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z101 : ℝ := qsiBesselJ z6 (1/10)
  have hz101 : RationalBound (-152074050064815834184109600630892133/6250000000000000000000000000000000) (-1216592400504438855283106355295736843/50000000000000000000000000000000000) z101 := by
    dsimp only [z101]
    unfold qsiBesselJ
    norm_num only
    convert hz100 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100]) <;> ring_nf
  exact hz101

end Mukanov


namespace Mukanov

set_option maxHeartbeats 2400000 in
theorem qsiBesselOneMinusNu_bound : RationalBound (49506074866385187242239026390102001/20000000000000000000000000000000000) (123765187167410126394765647798613849/50000000000000000000000000000000000)
    (qsiBesselJ (1-qsiHankelOrder (1/5)) (1/10)) := by
  let z0 : ℝ := qsiHankelOrder (1/5)
  have hz0 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z0 := by
    dsimp only [z0]
    exact qsiHankelBenchmark_constants.1
  let z1 : ℝ := Real.Gamma z0
  have hz1 : RationalBound (88586848318476645280464715688839533/100000000000000000000000000000000000) (88586848320476645325061050149653251/100000000000000000000000000000000000) z1 := by
    dsimp only [z1]
    exact qsiGammaNu_bound
  let z2 : ℝ := Real.Gamma (2-z0)
  have hz2 : RationalBound (5397509654182534774581853988460359/3125000000000000000000000000000000) (86360154467920559244499000166605779/50000000000000000000000000000000000) z2 := by
    dsimp only [z2]
    exact qsiGammaTwoMinusNu_bound
  let z3 : ℝ := Real.log 20
  have hz3 : RationalBound (299573227355399099343522349457219929/100000000000000000000000000000000000) (149786613677699549671761383693441559/50000000000000000000000000000000000) z3 := by
    dsimp only [z3]
    exact qsiHankelBenchmark_constants.2.2.2
  let z4 : ℝ := 1/z1
  have hz4 : RationalBound (14110446682536118489537950807827911/12500000000000000000000000000000000) (2822089336570937205115545266711043/2500000000000000000000000000000000) z4 := by
    dsimp only [z4]
    exact rationalBound_inv_pos hz1 (by norm_num) (by norm_num) (by norm_num)
  let z5 : ℝ := 1/z2
  have hz5 : RationalBound (57897071060211056720528123358293733/100000000000000000000000000000000000) (1447426776522036819987095934172517/2500000000000000000000000000000000) z5 := by
    dsimp only [z5]
    exact rationalBound_inv_pos hz2 (by norm_num) (by norm_num) (by norm_num)
  let z6 : ℝ := 1
  have hz6 : RationalBound 1 1 z6 := by
    dsimp only [z6]
    constructor <;> norm_num
  let z7 : ℝ := -z0
  have hz7 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z7 := by
    dsimp only [z7]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z8 : ℝ := z6+z7
  have hz8 : RationalBound (-48660687473185055226120082139313967/100000000000000000000000000000000000) (-24330343736592527613060041069656983/50000000000000000000000000000000000) z8 := by
    dsimp only [z8]
    exact rationalBound_add hz6 hz7 (by norm_num) (by norm_num)
  let z9 : ℝ := 2
  have hz9 : RationalBound 2 2 z9 := by
    dsimp only [z9]
    constructor <;> norm_num
  let z10 : ℝ := -z0
  have hz10 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z10 := by
    dsimp only [z10]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z11 : ℝ := z9+z10
  have hz11 : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) z11 := by
    dsimp only [z11]
    exact rationalBound_add hz9 hz10 (by norm_num) (by norm_num)
  let z12 : ℝ := (-1/400)
  have hz12 : RationalBound (-1/400) (-1/400) z12 := by
    dsimp only [z12]
    constructor <;> norm_num
  let z13 : ℝ := real0F1Term z11 z12 0
  have hz13 : RationalBound (57897071060211056720528123358293733/100000000000000000000000000000000000) (1447426776522036819987095934172517/2500000000000000000000000000000000) z13 := by
    dsimp only [z13]
    rw [real0F1Term_zero]
    convert hz5 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12]) <;> ring_nf
  let z14 : ℝ := besselPartial z11 z12 0
  have hz14 : RationalBound 0 0 z14 := by
    dsimp only [z14]
    simp [RationalBound]
  let z15 : ℝ := z14+z13
  have hz15 : RationalBound (57897071060211056720528123358293733/100000000000000000000000000000000000) (1447426776522036819987095934172517/2500000000000000000000000000000000) z15 := by
    dsimp only [z15]
    exact rationalBound_add hz14 hz13 (by norm_num) (by norm_num)
  let z16 : ℝ := besselPartial z11 z12 1
  have hz16 : RationalBound (57897071060211056720528123358293733/100000000000000000000000000000000000) (1447426776522036819987095934172517/2500000000000000000000000000000000) z16 := by
    dsimp only [z16]
    rw [show (1:ℕ)=0+1 by norm_num,besselPartial_succ]
    convert hz15 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15]) <;> ring_nf
  let z17 : ℝ := 0
  have hz17 : RationalBound 0 0 z17 := by
    dsimp only [z17]
    constructor <;> norm_num
  let z18 : ℝ := z11+z17
  have hz18 : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) z18 := by
    dsimp only [z18]
    exact rationalBound_add hz11 hz17 (by norm_num) (by norm_num)
  let z19 : ℝ := z6*z18
  have hz19 : RationalBound (51339312526814944773879917860686033/100000000000000000000000000000000000) (25669656263407472386939958930343017/50000000000000000000000000000000000) z19 := by
    dsimp only [z19]
    exact rationalBound_mul hz6 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := z13*z12
  have hz20 : RationalBound (-36185669413050920499677398354313/25000000000000000000000000000000000) (-72371338825263820900660154197867/50000000000000000000000000000000000) z20 := by
    dsimp only [z20]
    exact rationalBound_mul hz13 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z21 : ℝ := 1/z19
  have hz21 : RationalBound (194782506968259807388893900636488247/100000000000000000000000000000000000) (48695626742064951847223475159122063/25000000000000000000000000000000000) z21 := by
    dsimp only [z21]
    exact rationalBound_inv_pos hz19 (by norm_num) (by norm_num) (by norm_num)
  let z22 : ℝ := z20*z21
  have hz22 : RationalBound (-2202604813937105217704002978871/781250000000000000000000000000000) (-281933416180684834751841761768089/100000000000000000000000000000000000) z22 := by
    dsimp only [z22]
    exact rationalBound_mul hz20 hz21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z23 : ℝ := real0F1Term z11 z12 1
  have hz23 : RationalBound (-2202604813937105217704002978871/781250000000000000000000000000000) (-281933416180684834751841761768089/100000000000000000000000000000000000) z23 := by
    dsimp only [z23]
    rw [show (1:ℕ)=0+1 by norm_num,real0F1Term_succ z11 z12 0 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz22 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22]) <;> ring_nf
  let z24 : ℝ := z16+z23
  have hz24 : RationalBound (11523027528805421450532402195399649/20000000000000000000000000000000000) (57615137644700787964731995605132591/100000000000000000000000000000000000) z24 := by
    dsimp only [z24]
    exact rationalBound_add hz16 hz23 (by norm_num) (by norm_num)
  let z25 : ℝ := besselPartial z11 z12 2
  have hz25 : RationalBound (11523027528805421450532402195399649/20000000000000000000000000000000000) (57615137644700787964731995605132591/100000000000000000000000000000000000) z25 := by
    dsimp only [z25]
    rw [show (2:ℕ)=1+1 by norm_num,besselPartial_succ]
    convert hz24 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24]) <;> ring_nf
  let z26 : ℝ := z11+z6
  have hz26 : RationalBound (151339312526814944773879917860686033/100000000000000000000000000000000000) (75669656263407472386939958930343017/50000000000000000000000000000000000) z26 := by
    dsimp only [z26]
    exact rationalBound_add hz11 hz6 (by norm_num) (by norm_num)
  let z27 : ℝ := z9*z26
  have hz27 : RationalBound (151339312526814944773879917860686033/50000000000000000000000000000000000) (75669656263407472386939958930343017/25000000000000000000000000000000000) z27 := by
    dsimp only [z27]
    exact rationalBound_mul hz9 hz26
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z28 : ℝ := z23*z12
  have hz28 : RationalBound (35241677022585604343980220221/5000000000000000000000000000000000) (704833540459873669665280953239/100000000000000000000000000000000000) z28 := by
    dsimp only [z28]
    exact rationalBound_mul hz23 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z29 : ℝ := 1/z27
  have hz29 : RationalBound (33038342229247794935649490584632839/100000000000000000000000000000000000) (33038342229247794935649490584632841/100000000000000000000000000000000000) z29 := by
    dsimp only [z29]
    exact rationalBound_inv_pos hz27 (by norm_num) (by norm_num) (by norm_num)
  let z30 : ℝ := z28*z29
  have hz30 : RationalBound (29108164655120041696379982061/12500000000000000000000000000000000) (232865317243656785223095050269/100000000000000000000000000000000000) z30 := by
    dsimp only [z30]
    exact rationalBound_mul hz28 hz29
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z31 : ℝ := real0F1Term z11 z12 2
  have hz31 : RationalBound (29108164655120041696379982061/12500000000000000000000000000000000) (232865317243656785223095050269/100000000000000000000000000000000000) z31 := by
    dsimp only [z31]
    rw [show (2:ℕ)=1+1 by norm_num,real0F1Term_succ z11 z12 1 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz30 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30]) <;> ring_nf
  let z32 : ℝ := z25+z31
  have hz32 : RationalBound (57615370509344348212995582016854733/100000000000000000000000000000000000) (2880768525500901581075860935009143/5000000000000000000000000000000000) z32 := by
    dsimp only [z32]
    exact rationalBound_add hz25 hz31 (by norm_num) (by norm_num)
  let z33 : ℝ := besselPartial z11 z12 3
  have hz33 : RationalBound (57615370509344348212995582016854733/100000000000000000000000000000000000) (2880768525500901581075860935009143/5000000000000000000000000000000000) z33 := by
    dsimp only [z33]
    rw [show (3:ℕ)=2+1 by norm_num,besselPartial_succ]
    convert hz32 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32]) <;> ring_nf
  let z34 : ℝ := 3
  have hz34 : RationalBound 3 3 z34 := by
    dsimp only [z34]
    constructor <;> norm_num
  let z35 : ℝ := z11+z9
  have hz35 : RationalBound (251339312526814944773879917860686033/100000000000000000000000000000000000) (125669656263407472386939958930343017/50000000000000000000000000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_add hz11 hz9 (by norm_num) (by norm_num)
  let z36 : ℝ := z34*z35
  have hz36 : RationalBound (754017937580444834321639753582058099/100000000000000000000000000000000000) (377008968790222417160819876791029051/50000000000000000000000000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_mul hz34 hz35
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z37 : ℝ := z31*z12
  have hz37 : RationalBound (-291081646554570981528868813/50000000000000000000000000000000000) (-582163293102400833927599641/100000000000000000000000000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_mul hz31 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := 1/z36
  have hz38 : RationalBound (53049135844639599248355821333267/400000000000000000000000000000000) (13262283961159899812088955333316751/100000000000000000000000000000000000) z38 := by
    dsimp only [z38]
    exact rationalBound_inv_pos hz36 (by norm_num) (by norm_num) (by norm_num)
  let z39 : ℝ := z37*z38
  have hz39 : RationalBound (-3088325961990961232122371/4000000000000000000000000000000000) (-38604074524440001557815953/50000000000000000000000000000000000) z39 := by
    dsimp only [z39]
    exact rationalBound_mul hz37 hz38
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z40 : ℝ := real0F1Term z11 z12 3
  have hz40 : RationalBound (-3088325961990961232122371/4000000000000000000000000000000000) (-38604074524440001557815953/50000000000000000000000000000000000) z40 := by
    dsimp only [z40]
    rw [show (3:ℕ)=2+1 by norm_num,real0F1Term_succ z11 z12 2 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz39 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39]) <;> ring_nf
  let z41 : ℝ := z33+z40
  have hz41 : RationalBound (28807685216068099581610775606897729/50000000000000000000000000000000000) (28807685216404941286318607792275477/50000000000000000000000000000000000) z41 := by
    dsimp only [z41]
    exact rationalBound_add hz33 hz40 (by norm_num) (by norm_num)
  let z42 : ℝ := besselPartial z11 z12 4
  have hz42 : RationalBound (28807685216068099581610775606897729/50000000000000000000000000000000000) (28807685216404941286318607792275477/50000000000000000000000000000000000) z42 := by
    dsimp only [z42]
    rw [show (4:ℕ)=3+1 by norm_num,besselPartial_succ]
    convert hz41 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41]) <;> ring_nf
  let z43 : ℝ := 4
  have hz43 : RationalBound 4 4 z43 := by
    dsimp only [z43]
    constructor <;> norm_num
  let z44 : ℝ := z11+z34
  have hz44 : RationalBound (351339312526814944773879917860686033/100000000000000000000000000000000000) (175669656263407472386939958930343017/50000000000000000000000000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_add hz11 hz34 (by norm_num) (by norm_num)
  let z45 : ℝ := z43*z44
  have hz45 : RationalBound (351339312526814944773879917860686033/25000000000000000000000000000000000) (175669656263407472386939958930343017/12500000000000000000000000000000000) z45 := by
    dsimp only [z45]
    exact rationalBound_mul hz43 hz44
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z46 : ℝ := z40*z12
  have hz46 : RationalBound (193020372622200007789079/100000000000000000000000000000000000) (193020372624435077007649/100000000000000000000000000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_mul hz40 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := 1/z45
  have hz47 : RationalBound (3557814213872230447707986409276623/50000000000000000000000000000000000) (7115628427744460895415972818553247/100000000000000000000000000000000000) z47 := by
    dsimp only [z47]
    exact rationalBound_inv_pos hz45 (by norm_num) (by norm_num) (by norm_num)
  let z48 : ℝ := z46*z47
  have hz48 : RationalBound (6867306252821775130697/50000000000000000000000000000000000) (13734612505802589482091/100000000000000000000000000000000000) z48 := by
    dsimp only [z48]
    exact rationalBound_mul hz46 hz47
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z49 : ℝ := real0F1Term z11 z12 4
  have hz49 : RationalBound (6867306252821775130697/50000000000000000000000000000000000) (13734612505802589482091/100000000000000000000000000000000000) z49 := by
    dsimp only [z49]
    rw [show (4:ℕ)=3+1 by norm_num,real0F1Term_succ z11 z12 3 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz48 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48]) <;> ring_nf
  let z50 : ℝ := z42+z49
  have hz50 : RationalBound (14403842608037483443931798691014213/25000000000000000000000000000000000) (11523074086564723437028603634806609/20000000000000000000000000000000000) z50 := by
    dsimp only [z50]
    exact rationalBound_add hz42 hz49 (by norm_num) (by norm_num)
  let z51 : ℝ := besselPartial z11 z12 5
  have hz51 : RationalBound (14403842608037483443931798691014213/25000000000000000000000000000000000) (11523074086564723437028603634806609/20000000000000000000000000000000000) z51 := by
    dsimp only [z51]
    rw [show (5:ℕ)=4+1 by norm_num,besselPartial_succ]
    convert hz50 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50]) <;> ring_nf
  let z52 : ℝ := 5
  have hz52 : RationalBound 5 5 z52 := by
    dsimp only [z52]
    constructor <;> norm_num
  let z53 : ℝ := z11+z43
  have hz53 : RationalBound (451339312526814944773879917860686033/100000000000000000000000000000000000) (225669656263407472386939958930343017/50000000000000000000000000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_add hz11 hz43 (by norm_num) (by norm_num)
  let z54 : ℝ := z52*z53
  have hz54 : RationalBound (451339312526814944773879917860686033/20000000000000000000000000000000000) (225669656263407472386939958930343017/10000000000000000000000000000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_mul hz52 hz53
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := z49*z12
  have hz55 : RationalBound (-17168265632253236853/50000000000000000000000000000000000) (-34336531264108875653/100000000000000000000000000000000000) z55 := by
    dsimp only [z55]
    exact rationalBound_mul hz49 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z56 : ℝ := 1/z54
  have hz56 : RationalBound (27695349492201282007477067258779/625000000000000000000000000000000) (4431255918752205121196330761404641/100000000000000000000000000000000000) z56 := by
    dsimp only [z56]
    exact rationalBound_inv_pos hz54 (by norm_num) (by norm_num) (by norm_num)
  let z57 : ℝ := z55*z56
  have hz57 : RationalBound (-1521539573952644497/100000000000000000000000000000000000) (-380384893483756477/25000000000000000000000000000000000) z57 := by
    dsimp only [z57]
    exact rationalBound_mul hz55 hz56
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z58 : ℝ := real0F1Term z11 z12 5
  have hz58 : RationalBound (-1521539573952644497/100000000000000000000000000000000000) (-380384893483756477/25000000000000000000000000000000000) z58 := by
    dsimp only [z58]
    rw [show (5:ℕ)=4+1 by norm_num,real0F1Term_succ z11 z12 4 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz57 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57]) <;> ring_nf
  let z59 : ℝ := z51+z58
  have hz59 : RationalBound (11523074086429986450837524162282471/20000000000000000000000000000000000) (57615370432823615663603444239007137/100000000000000000000000000000000000) z59 := by
    dsimp only [z59]
    exact rationalBound_add hz51 hz58 (by norm_num) (by norm_num)
  let z60 : ℝ := besselPartial z11 z12 6
  have hz60 : RationalBound (11523074086429986450837524162282471/20000000000000000000000000000000000) (57615370432823615663603444239007137/100000000000000000000000000000000000) z60 := by
    dsimp only [z60]
    rw [show (6:ℕ)=5+1 by norm_num,besselPartial_succ]
    convert hz59 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59]) <;> ring_nf
  let z61 : ℝ := 6
  have hz61 : RationalBound 6 6 z61 := by
    dsimp only [z61]
    constructor <;> norm_num
  let z62 : ℝ := z11+z52
  have hz62 : RationalBound (551339312526814944773879917860686033/100000000000000000000000000000000000) (275669656263407472386939958930343017/50000000000000000000000000000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_add hz11 hz52 (by norm_num) (by norm_num)
  let z63 : ℝ := z61*z62
  have hz63 : RationalBound (1654017937580444834321639753582058099/50000000000000000000000000000000000) (827008968790222417160819876791029051/25000000000000000000000000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_mul hz61 hz62
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z64 : ℝ := z58*z12
  have hz64 : RationalBound (950962233709391/25000000000000000000000000000000000) (950962233720403/25000000000000000000000000000000000) z64 := by
    dsimp only [z64]
    exact rationalBound_mul hz58 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z65 : ℝ := 1/z63
  have hz65 : RationalBound (1511470911649898580939873338568273/50000000000000000000000000000000000) (3022941823299797161879746677136547/100000000000000000000000000000000000) z65 := by
    dsimp only [z65]
    exact rationalBound_inv_pos hz63 (by norm_num) (by norm_num) (by norm_num)
  let z66 : ℝ := z64*z65
  have hz66 : RationalBound (28747035086587/25000000000000000000000000000000000) (114988140347681/100000000000000000000000000000000000) z66 := by
    dsimp only [z66]
    exact rationalBound_mul hz64 hz65
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z67 : ℝ := real0F1Term z11 z12 6
  have hz67 : RationalBound (28747035086587/25000000000000000000000000000000000) (114988140347681/100000000000000000000000000000000000) z67 := by
    dsimp only [z67]
    rw [show (6:ℕ)=5+1 by norm_num,real0F1Term_succ z11 z12 5 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz66 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66]) <;> ring_nf
  let z68 : ℝ := z60+z67
  have hz68 : RationalBound (57615370432149932254302608951758703/100000000000000000000000000000000000) (28807685216411807831859216189677409/50000000000000000000000000000000000) z68 := by
    dsimp only [z68]
    exact rationalBound_add hz60 hz67 (by norm_num) (by norm_num)
  let z69 : ℝ := besselPartial z11 z12 7
  have hz69 : RationalBound (57615370432149932254302608951758703/100000000000000000000000000000000000) (28807685216411807831859216189677409/50000000000000000000000000000000000) z69 := by
    dsimp only [z69]
    rw [show (7:ℕ)=6+1 by norm_num,besselPartial_succ]
    convert hz68 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68]) <;> ring_nf
  let z70 : ℝ := 7
  have hz70 : RationalBound 7 7 z70 := by
    dsimp only [z70]
    constructor <;> norm_num
  let z71 : ℝ := z11+z61
  have hz71 : RationalBound (651339312526814944773879917860686033/100000000000000000000000000000000000) (325669656263407472386939958930343017/50000000000000000000000000000000000) z71 := by
    dsimp only [z71]
    exact rationalBound_add hz11 hz61 (by norm_num) (by norm_num)
  let z72 : ℝ := z70*z71
  have hz72 : RationalBound (4559375187687704613417159425024802231/100000000000000000000000000000000000) (2279687593843852306708579712512401119/50000000000000000000000000000000000) z72 := by
    dsimp only [z72]
    exact rationalBound_mul hz70 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z73 : ℝ := z67*z12
  have hz73 : RationalBound (-28747035087/10000000000000000000000000000000000) (-57494070173/20000000000000000000000000000000000) z73 := by
    dsimp only [z73]
    exact rationalBound_mul hz67 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := 1/z72
  have hz74 : RationalBound (438656596061861630511696336503509/20000000000000000000000000000000000) (1096641490154654076279240841258773/50000000000000000000000000000000000) z74 := by
    dsimp only [z74]
    exact rationalBound_inv_pos hz72 (by norm_num) (by norm_num) (by norm_num)
  let z75 : ℝ := z73*z74
  have hz75 : RationalBound (-157625957/2500000000000000000000000000000000) (-3152519139/50000000000000000000000000000000000) z75 := by
    dsimp only [z75]
    exact rationalBound_mul hz73 hz74
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z76 : ℝ := real0F1Term z11 z12 7
  have hz76 : RationalBound (-157625957/2500000000000000000000000000000000) (-3152519139/50000000000000000000000000000000000) z76 := by
    dsimp only [z76]
    rw [show (7:ℕ)=6+1 by norm_num,real0F1Term_succ z11 z12 6 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz75 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75]) <;> ring_nf
  let z77 : ℝ := z69+z76
  have hz77 : RationalBound (57615370432149932254302602646720423/100000000000000000000000000000000000) (2880768521641180783185921303715827/5000000000000000000000000000000000) z77 := by
    dsimp only [z77]
    exact rationalBound_add hz69 hz76 (by norm_num) (by norm_num)
  let z78 : ℝ := besselPartial z11 z12 8
  have hz78 : RationalBound (57615370432149932254302602646720423/100000000000000000000000000000000000) (2880768521641180783185921303715827/5000000000000000000000000000000000) z78 := by
    dsimp only [z78]
    rw [show (8:ℕ)=7+1 by norm_num,besselPartial_succ]
    convert hz77 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77]) <;> ring_nf
  let z79 : ℝ := 8
  have hz79 : RationalBound 8 8 z79 := by
    dsimp only [z79]
    constructor <;> norm_num
  let z80 : ℝ := z11+z70
  have hz80 : RationalBound (751339312526814944773879917860686033/100000000000000000000000000000000000) (375669656263407472386939958930343017/50000000000000000000000000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_add hz11 hz70 (by norm_num) (by norm_num)
  let z81 : ℝ := z79*z80
  have hz81 : RationalBound (751339312526814944773879917860686033/12500000000000000000000000000000000) (375669656263407472386939958930343017/6250000000000000000000000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_mul hz79 hz80
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z82 : ℝ := z76*z12
  have hz82 : RationalBound (3152519/20000000000000000000000000000000000) (3940649/25000000000000000000000000000000000) z82 := by
    dsimp only [z82]
    exact rationalBound_mul hz76 hz12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z83 : ℝ := 1/z81
  have hz83 : RationalBound (831847860985836603016023672213569/50000000000000000000000000000000000) (1663695721971673206032047344427139/100000000000000000000000000000000000) z83 := by
    dsimp only [z83]
    exact rationalBound_inv_pos hz81 (by norm_num) (by norm_num) (by norm_num)
  let z84 : ℝ := z82*z83
  have hz84 : RationalBound (262241/100000000000000000000000000000000000) (131121/50000000000000000000000000000000000) z84 := by
    dsimp only [z84]
    exact rationalBound_mul hz82 hz83
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z85 : ℝ := real0F1Term z11 z12 8
  have hz85 : RationalBound (262241/100000000000000000000000000000000000) (131121/50000000000000000000000000000000000) z85 := by
    dsimp only [z85]
    rw [show (8:ℕ)=7+1 by norm_num,real0F1Term_succ z11 z12 7 (by norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one]; linarith only [hz11.1,hz11.2])]
    convert hz84 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84]) <;> ring_nf
  let z86 : ℝ := real0F1 z11 z12
  have hz86 : RationalBound (57615370432149932254302602646195939/100000000000000000000000000000000000) (900240163012868994745600407419391/1562500000000000000000000000000000) z86 := by
    dsimp only [z86]
    exact rationalBound_of_error (e := (131121/25000000000000000000000000000000000)) hz78 (by
      have h := real0F1_truncation (a := z11) (x := z12)
        (by linarith only [hz11.1]) (by norm_num [z12]) (N := 8) (by norm_num)
      have ht : |z85| ≤ (131121/50000000000000000000000000000000000) := by
        apply abs_le.mpr
        constructor <;> linarith only [hz85.1,hz85.2]
      change |real0F1 z11 z12-z78| ≤ 2*|z85| at h
      exact h.trans (by linarith only [ht])) (by norm_num) (by norm_num)
  let z87 : ℝ := -z8
  have hz87 : RationalBound (24330343736592527613060041069656983/50000000000000000000000000000000000) (48660687473185055226120082139313967/100000000000000000000000000000000000) z87 := by
    dsimp only [z87]
    exact rationalBound_neg hz8 (by norm_num) (by norm_num)
  let z88 : ℝ := z87*z3
  have hz88 : RationalBound (5830975676669794985467438668239883/4000000000000000000000000000000000) (145774391916744874636686170073444341/100000000000000000000000000000000000) z88 := by
    dsimp only [z88]
    exact rationalBound_mul hz87 hz3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z89 : ℝ := z88/2
  have hz89 : RationalBound (72887195958372437318342983352998537/100000000000000000000000000000000000) (72887195958372437318343085036722171/100000000000000000000000000000000000) z89 := by
    dsimp only [z89]
    constructor <;> linarith only [hz88.1,hz88.2]
  let z90 : ℝ := Real.exp z89
  have hz90 : RationalBound (207274115262963243646656586940217667/100000000000000000000000000000000000) (103637057631481621878901220261082423/50000000000000000000000000000000000) z90 := by
    dsimp only [z90]
    exact rationalBound_exp hz89 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z91 : ℝ := z90*z90
  have hz91 : RationalBound (85925117716088344555859802086158451/20000000000000000000000000000000000) (429625588580441723240052179757691369/100000000000000000000000000000000000) z91 := by
    dsimp only [z91]
    exact rationalBound_mul hz90 hz90
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z92 : ℝ := Real.exp z88
  have hz92 : RationalBound (85925117716088344555859802086158451/20000000000000000000000000000000000) (429625588580441723240052179757691369/100000000000000000000000000000000000) z92 := by
    dsimp only [z92]
    rw [exp_eq_half_square]
    exact hz91
  let z93 : ℝ := (1/20 : ℝ)^z8
  have hz93 : RationalBound (85925117716088344555859802086158451/20000000000000000000000000000000000) (429625588580441723240052179757691369/100000000000000000000000000000000000) z93 := by
    dsimp only [z93]
    rw [one_twentieth_rpow]
    convert hz92 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92]) <;> ring_nf
  let z94 : ℝ := z93*z86
  have hz94 : RationalBound (49506074866385187242239026390102001/20000000000000000000000000000000000) (123765187167410126394765647798613849/50000000000000000000000000000000000) z94 := by
    dsimp only [z94]
    exact rationalBound_mul hz93 hz86
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z95 : ℝ := qsiBesselJ z8 (1/10)
  have hz95 : RationalBound (49506074866385187242239026390102001/20000000000000000000000000000000000) (123765187167410126394765647798613849/50000000000000000000000000000000000) z95 := by
    dsimp only [z95]
    unfold qsiBesselJ
    norm_num only
    convert hz94 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94]) <;> ring_nf
  exact hz95

end Mukanov


namespace Mukanov

set_option maxHeartbeats 1800000 in
/-- Exact canonical Hankel input at the manuscript benchmark. These are
proved interval memberships, not assumptions on arbitrary shell amplitudes. -/
theorem qsiHankel_actual_benchmark_intervals :
    RationalBound (46579622/100000) (46579623/100000) (qsiHankelS (qsiHankelOrder (1/5)) (1/10)) ∧
    RationalBound (-10956191/1000000) (-10956190/1000000) (qsiHankelQ (qsiHankelOrder (1/5)) (1/10)) ∧
    Real.sin (Real.pi*qsiHankelOrder (1/5)) ≠ 0 := by
  let z0 : ℝ := qsiHankelOrder (1/5)
  have hz0 : RationalBound (74330343736592527613060041069656983/50000000000000000000000000000000000) (148660687473185055226120082139313967/100000000000000000000000000000000000) z0 := by
    dsimp only [z0]
    exact qsiHankelBenchmark_constants.1
  let z1 : ℝ := Real.pi
  have hz1 : RationalBound (157079632679489661923/50000000000000000000) (314159265358979323847/100000000000000000000) z1 := by
    dsimp only [z1]
    exact qsiHankelBenchmark_constants.2.1
  let z2 : ℝ := 1
  have hz2 : RationalBound 1 1 z2 := by
    dsimp only [z2]
    constructor <;> norm_num
  let z3 : ℝ := -z2
  have hz3 : RationalBound (-1) (-1) z3 := by
    dsimp only [z3]
    exact rationalBound_neg hz2 (by norm_num) (by norm_num)
  let z4 : ℝ := z0+z3
  have hz4 : RationalBound (24330343736592527613060041069656983/50000000000000000000000000000000000) (48660687473185055226120082139313967/100000000000000000000000000000000000) z4 := by
    dsimp only [z4]
    exact rationalBound_add hz0 hz3 (by norm_num) (by norm_num)
  let z5 : ℝ := -z0
  have hz5 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z5 := by
    dsimp only [z5]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z6 : ℝ := -z0
  have hz6 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z6 := by
    dsimp only [z6]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z7 : ℝ := z2+z6
  have hz7 : RationalBound (-48660687473185055226120082139313967/100000000000000000000000000000000000) (-24330343736592527613060041069656983/50000000000000000000000000000000000) z7 := by
    dsimp only [z7]
    exact rationalBound_add hz2 hz6 (by norm_num) (by norm_num)
  let z8 : ℝ := qsiBesselJ z0 (1/10)
  have hz8 : RationalBound (27588481779745027993965253992081/3125000000000000000000000000000000) (882831416971812447275302379265297/100000000000000000000000000000000000) z8 := by
    dsimp only [z8]
    exact qsiBesselNu_bound
  let z9 : ℝ := qsiBesselJ z4 (1/10)
  have hz9 : RationalBound (26230708223483555987212698904202297/100000000000000000000000000000000000) (1639419264004859655361496825023333/6250000000000000000000000000000000) z9 := by
    dsimp only [z9]
    exact qsiBesselNuMinusOne_bound
  let z10 : ℝ := qsiBesselJ z5 (1/10)
  have hz10 : RationalBound (-152074050064815834184109600630892133/6250000000000000000000000000000000) (-1216592400504438855283106355295736843/50000000000000000000000000000000000) z10 := by
    dsimp only [z10]
    exact qsiBesselNegNu_bound
  let z11 : ℝ := qsiBesselJ z7 (1/10)
  have hz11 : RationalBound (49506074866385187242239026390102001/20000000000000000000000000000000000) (123765187167410126394765647798613849/50000000000000000000000000000000000) z11 := by
    dsimp only [z11]
    exact qsiBesselOneMinusNu_bound
  let z12 : ℝ := (3/2)
  have hz12 : RationalBound (3/2) (3/2) z12 := by
    dsimp only [z12]
    constructor <;> norm_num
  let z13 : ℝ := -z12
  have hz13 : RationalBound (-3/2) (-3/2) z13 := by
    dsimp only [z13]
    exact rationalBound_neg hz12 (by norm_num) (by norm_num)
  let z14 : ℝ := z0+z13
  have hz14 : RationalBound (-669656263407472386939958930343017/50000000000000000000000000000000000) (-1339312526814944773879917860686033/100000000000000000000000000000000000) z14 := by
    dsimp only [z14]
    exact rationalBound_add hz0 hz13 (by norm_num) (by norm_num)
  let z15 : ℝ := z1*z14
  have hz15 : RationalBound (-4207574395102613464735521247955561/100000000000000000000000000000000000) (-4207574395102613464722128122687407/100000000000000000000000000000000000) z15 := by
    dsimp only [z15]
    exact rationalBound_mul hz1 hz14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z16 : ℝ := Real.pi*(z0-3/2)
  have hz16 : RationalBound (-4207574395102613464735521247955561/100000000000000000000000000000000000) (-4207574395102613464722128122687407/100000000000000000000000000000000000) z16 := by
    dsimp only [z16]
    convert hz15 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15]) <;> ring_nf
  let z17 : ℝ := z16*z16
  have hz17 : RationalBound (177036822903231235985046536810001/100000000000000000000000000000000000) (11064801431451952249135849264311/6250000000000000000000000000000000) z17 := by
    dsimp only [z17]
    exact rationalBound_mul hz16 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z18 : ℝ := 2
  have hz18 : RationalBound 2 2 z18 := by
    dsimp only [z18]
    constructor <;> norm_num
  let z19 : ℝ := 1/z18
  have hz19 : RationalBound (1/2) (1/2) z19 := by
    dsimp only [z19]
    exact rationalBound_inv_pos hz18 (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := z17*z19
  have hz20 : RationalBound (17703682290323123598504653681/20000000000000000000000000000000) (11064801431451952249135849264311/12500000000000000000000000000000000) z20 := by
    dsimp only [z20]
    exact rationalBound_mul hz17 hz19
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z21 : ℝ := -z20
  have hz21 : RationalBound (-11064801431451952249135849264311/12500000000000000000000000000000000) (-17703682290323123598504653681/20000000000000000000000000000000) z21 := by
    dsimp only [z21]
    exact rationalBound_neg hz20 (by norm_num) (by norm_num)
  let z22 : ℝ := z2+z21
  have hz22 : RationalBound (12488935198568548047750864150735689/12500000000000000000000000000000000) (19982296317709676876401495346319/20000000000000000000000000000000) z22 := by
    dsimp only [z22]
    exact rationalBound_add hz2 hz21 (by norm_num) (by norm_num)
  let z23 : ℝ := z16*z16
  have hz23 : RationalBound (177036822903231235985046536810001/100000000000000000000000000000000000) (11064801431451952249135849264311/6250000000000000000000000000000000) z23 := by
    dsimp only [z23]
    exact rationalBound_mul hz16 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z24 : ℝ := z23*z23
  have hz24 : RationalBound (313420366636700599156760224569/100000000000000000000000000000000000) (313420366636700599160750816619/100000000000000000000000000000000000) z24 := by
    dsimp only [z24]
    exact rationalBound_mul hz23 hz23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z25 : ℝ := 24
  have hz25 : RationalBound 24 24 z25 := by
    dsimp only [z25]
    constructor <;> norm_num
  let z26 : ℝ := 1/z25
  have hz26 : RationalBound (2083333333333333333333333333333333/50000000000000000000000000000000000) (4166666666666666666666666666666667/100000000000000000000000000000000000) z26 := by
    dsimp only [z26]
    exact rationalBound_inv_pos hz25 (by norm_num) (by norm_num) (by norm_num)
  let z27 : ℝ := z24*z26
  have hz27 : RationalBound (1305918194319585829819834269/10000000000000000000000000000000000) (163239774289948228729557717/1250000000000000000000000000000000) z27 := by
    dsimp only [z27]
    exact rationalBound_mul hz24 hz26
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z28 : ℝ := z22+z27
  have hz28 : RationalBound (49955747323865163788932605702114101/50000000000000000000000000000000000) (2497787366193258189446644377405309/2500000000000000000000000000000000) z28 := by
    dsimp only [z28]
    exact rationalBound_add hz22 hz27 (by norm_num) (by norm_num)
  let z29 : ℝ := z16*z16
  have hz29 : RationalBound (177036822903231235985046536810001/100000000000000000000000000000000000) (11064801431451952249135849264311/6250000000000000000000000000000000) z29 := by
    dsimp only [z29]
    exact rationalBound_mul hz16 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z30 : ℝ := z29*z16
  have hz30 : RationalBound (-744895603037951673083496002691/10000000000000000000000000000000000) (-3724478015189758365381913868261/50000000000000000000000000000000000) z30 := by
    dsimp only [z30]
    exact rationalBound_mul hz29 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z31 : ℝ := z30*z30
  have hz31 : RationalBound (554869459425273677803622351/100000000000000000000000000000000000) (554869459425273677814219579/100000000000000000000000000000000000) z31 := by
    dsimp only [z31]
    exact rationalBound_mul hz30 hz30
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z32 : ℝ := 720
  have hz32 : RationalBound 720 720 z32 := by
    dsimp only [z32]
    constructor <;> norm_num
  let z33 : ℝ := 1/z32
  have hz33 : RationalBound (17361111111111111111111111111111/12500000000000000000000000000000000) (138888888888888888888888888888889/100000000000000000000000000000000000) z33 := by
    dsimp only [z33]
    exact rationalBound_inv_pos hz32 (by norm_num) (by norm_num) (by norm_num)
  let z34 : ℝ := z31*z33
  have hz34 : RationalBound (770652026979546774727253/100000000000000000000000000000000000) (192663006744886693685493/25000000000000000000000000000000000) z34 := by
    dsimp only [z34]
    exact rationalBound_mul hz31 hz33
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z35 : ℝ := -z34
  have hz35 : RationalBound (-192663006744886693685493/25000000000000000000000000000000000) (-770652026979546774727253/100000000000000000000000000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_neg hz34 (by norm_num) (by norm_num)
  let z36 : ℝ := z28+z35
  have hz36 : RationalBound (9991149464695967555088566462948623/10000000000000000000000000000000000) (99911494646959675550886228321485107/100000000000000000000000000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_add hz28 hz35 (by norm_num) (by norm_num)
  let z37 : ℝ := z16*z16
  have hz37 : RationalBound (177036822903231235985046536810001/100000000000000000000000000000000000) (11064801431451952249135849264311/6250000000000000000000000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_mul hz16 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := z37*z16
  have hz38 : RationalBound (-744895603037951673083496002691/10000000000000000000000000000000000) (-3724478015189758365381913868261/50000000000000000000000000000000000) z38 := by
    dsimp only [z38]
    exact rationalBound_mul hz37 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z39 : ℝ := 6
  have hz39 : RationalBound 6 6 z39 := by
    dsimp only [z39]
    constructor <;> norm_num
  let z40 : ℝ := 1/z39
  have hz40 : RationalBound (8333333333333333333333333333333333/50000000000000000000000000000000000) (16666666666666666666666666666666667/100000000000000000000000000000000000) z40 := by
    dsimp only [z40]
    exact rationalBound_inv_pos hz39 (by norm_num) (by norm_num) (by norm_num)
  let z41 : ℝ := z38*z40
  have hz41 : RationalBound (-620746335864959727569580002243/50000000000000000000000000000000000) (-1241492671729919455127304622753/100000000000000000000000000000000000) z41 := by
    dsimp only [z41]
    exact rationalBound_mul hz38 hz40
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z42 : ℝ := -z41
  have hz42 : RationalBound (1241492671729919455127304622753/100000000000000000000000000000000000) (620746335864959727569580002243/50000000000000000000000000000000000) z42 := by
    dsimp only [z42]
    exact rationalBound_neg hz41 (by norm_num) (by norm_num)
  let z43 : ℝ := z16+z42
  have hz43 : RationalBound (-525791612803860443160049242916601/12500000000000000000000000000000000) (-4206332902430883545266988962682921/100000000000000000000000000000000000) z43 := by
    dsimp only [z43]
    exact rationalBound_add hz16 hz42 (by norm_num) (by norm_num)
  let z44 : ℝ := z16*z16
  have hz44 : RationalBound (177036822903231235985046536810001/100000000000000000000000000000000000) (11064801431451952249135849264311/6250000000000000000000000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_mul hz16 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z45 : ℝ := z44*z44
  have hz45 : RationalBound (313420366636700599156760224569/100000000000000000000000000000000000) (313420366636700599160750816619/100000000000000000000000000000000000) z45 := by
    dsimp only [z45]
    exact rationalBound_mul hz44 hz44
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z46 : ℝ := z45*z16
  have hz46 : RationalBound (-6593697547821274290246014211/50000000000000000000000000000000000) (-1318739509564254858028214451/10000000000000000000000000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_mul hz45 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := 120
  have hz47 : RationalBound 120 120 z47 := by
    dsimp only [z47]
    constructor <;> norm_num
  let z48 : ℝ := 1/z47
  have hz48 : RationalBound (833333333333333333333333333333333/100000000000000000000000000000000000) (416666666666666666666666666666667/50000000000000000000000000000000000) z48 := by
    dsimp only [z48]
    exact rationalBound_inv_pos hz47 (by norm_num) (by norm_num) (by norm_num)
  let z49 : ℝ := z46*z48
  have hz49 : RationalBound (-109894959130354571504100237/100000000000000000000000000000000000) (-27473739782588642875587801/25000000000000000000000000000000000) z49 := by
    dsimp only [z49]
    exact rationalBound_mul hz46 hz48
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z50 : ℝ := z43+z49
  have hz50 : RationalBound (-841266602465168535126993089486609/20000000000000000000000000000000000) (-33650664098606741404972483720273/800000000000000000000000000000000) z50 := by
    dsimp only [z50]
    exact rationalBound_add hz43 hz49 (by norm_num) (by norm_num)
  let z51 : ℝ := z16*z16
  have hz51 : RationalBound (177036822903231235985046536810001/100000000000000000000000000000000000) (11064801431451952249135849264311/6250000000000000000000000000000000) z51 := by
    dsimp only [z51]
    exact rationalBound_mul hz16 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z52 : ℝ := z51*z16
  have hz52 : RationalBound (-744895603037951673083496002691/10000000000000000000000000000000000) (-3724478015189758365381913868261/50000000000000000000000000000000000) z52 := by
    dsimp only [z52]
    exact rationalBound_mul hz51 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z53 : ℝ := z52*z52
  have hz53 : RationalBound (554869459425273677803622351/100000000000000000000000000000000000) (554869459425273677814219579/100000000000000000000000000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_mul hz52 hz52
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z54 : ℝ := z53*z16
  have hz54 : RationalBound (-2334654530102210020346143/10000000000000000000000000000000000) (-5836636325255525050735307/25000000000000000000000000000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_mul hz53 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := 5040
  have hz55 : RationalBound 5040 5040 z55 := by
    dsimp only [z55]
    constructor <;> norm_num
  let z56 : ℝ := 1/z55
  have hz56 : RationalBound (19841269841269841269841269841269/100000000000000000000000000000000000) (1984126984126984126984126984127/10000000000000000000000000000000000) z56 := by
    dsimp only [z56]
    exact rationalBound_inv_pos hz55 (by norm_num) (by norm_num) (by norm_num)
  let z57 : ℝ := z54*z56
  have hz57 : RationalBound (-4632251051790099246719/100000000000000000000000000000000000) (-926450210358019849323/20000000000000000000000000000000000) z57 := by
    dsimp only [z57]
    exact rationalBound_mul hz54 hz56
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z58 : ℝ := -z57
  have hz58 : RationalBound (926450210358019849323/20000000000000000000000000000000000) (4632251051790099246719/100000000000000000000000000000000000) z58 := by
    dsimp only [z58]
    exact rationalBound_neg hz57 (by norm_num) (by norm_num)
  let z59 : ℝ := z50+z58
  have hz59 : RationalBound (-420633301232121042458317534818643/10000000000000000000000000000000000) (-2103166506160605212284885182893703/50000000000000000000000000000000000) z59 := by
    dsimp only [z59]
    exact rationalBound_add hz50 hz58 (by norm_num) (by norm_num)
  let z60 : ℝ := trigCos7 z16
  have hz60 : RationalBound (9991149464695967555088566462948623/10000000000000000000000000000000000) (99911494646959675550886228321485107/100000000000000000000000000000000000) z60 := by
    dsimp only [z60]
    unfold trigCos7
    convert hz36 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59]) <;> ring_nf
  let z61 : ℝ := trigSin7 z16
  have hz61 : RationalBound (-420633301232121042458317534818643/10000000000000000000000000000000000) (-2103166506160605212284885182893703/50000000000000000000000000000000000) z61 := by
    dsimp only [z61]
    unfold trigSin7
    convert hz59 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60]) <;> ring_nf
  let z62 : ℝ := Real.cos z16
  have hz62 : RationalBound (49955747323479813412266685815778321/50000000000000000000000000000000000) (19982298929391944855447704263882939/20000000000000000000000000000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_of_error (e := (98232326222683826048151280530708859921514052503141861146887674846313520699226590120078708844731703366531798459085366322353322030635004377885437601737728222980619584463235173712081558122068829527163112848978922552952806532383091134688091459536893314822914369561720521281/201600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) hz60 (by have h := trigTaylor7_error_of_le (x := z16) (r := (4207574395102613464735521247955561/100000000000000000000000000000000000)) (by apply abs_le.mpr; constructor <;> linarith only [hz16.1,hz16.2]) (by norm_num); convert h.1 using 1 <;> norm_num [Nat.factorial]) (by norm_num) (by norm_num)
  let z63 : ℝ := Real.sin z16
  have hz63 : RationalBound (-2103166506160629575467734173058009/50000000000000000000000000000000000) (-2103166506160580849108738683928909/50000000000000000000000000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_of_error (e := (98232326222683826048151280530708859921514052503141861146887674846313520699226590120078708844731703366531798459085366322353322030635004377885437601737728222980619584463235173712081558122068829527163112848978922552952806532383091134688091459536893314822914369561720521281/201600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) hz61 (by have h := trigTaylor7_error_of_le (x := z16) (r := (4207574395102613464735521247955561/100000000000000000000000000000000000)) (by apply abs_le.mpr; constructor <;> linarith only [hz16.1,hz16.2]) (by norm_num); convert h.2 using 1 <;> norm_num [Nat.factorial]) (by norm_num) (by norm_num)
  let z64 : ℝ := Real.cos (Real.pi*z0)
  have hz64 : RationalBound (-2103166506160629575467734173058009/50000000000000000000000000000000000) (-2103166506160580849108738683928909/50000000000000000000000000000000000) z64 := by
    dsimp only [z64]
    rw [cos_order_shift]
    convert hz63 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63]) <;> ring_nf
  let z65 : ℝ := -z62
  have hz65 : RationalBound (-19982298929391944855447704263882939/20000000000000000000000000000000000) (-49955747323479813412266685815778321/50000000000000000000000000000000000) z65 := by
    dsimp only [z65]
    exact rationalBound_neg hz62 (by norm_num) (by norm_num)
  let z66 : ℝ := Real.sin (Real.pi*z0)
  have hz66 : RationalBound (-19982298929391944855447704263882939/20000000000000000000000000000000000) (-49955747323479813412266685815778321/50000000000000000000000000000000000) z66 := by
    dsimp only [z66]
    rw [sin_order_shift]
    convert hz65 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65]) <;> ring_nf
  let z67 : ℝ := z64*z8
  have hz67 : RationalBound (-9283707333807223604705336841227/25000000000000000000000000000000000) (-18567414667193982056560804839377/50000000000000000000000000000000000) z67 := by
    dsimp only [z67]
    exact rationalBound_mul hz64 hz8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z68 : ℝ := -z10
  have hz68 : RationalBound (1216592400504438855283106355295736843/50000000000000000000000000000000000) (152074050064815834184109600630892133/6250000000000000000000000000000000) z68 := by
    dsimp only [z68]
    exact rationalBound_neg hz10 (by norm_num) (by norm_num)
  let z69 : ℝ := z67+z68
  have hz69 : RationalBound (1216573833089771240835896944622054389/50000000000000000000000000000000000) (1216573833103859479490820244242297687/50000000000000000000000000000000000) z69 := by
    dsimp only [z69]
    exact rationalBound_add hz67 hz68 (by norm_num) (by norm_num)
  let z70 : ℝ := 1/z66
  have hz70 : RationalBound (-100088583754404945689773421455862921/100000000000000000000000000000000000) (-12511072969300606008042158731768181/12500000000000000000000000000000000) z70 := by
    dsimp only [z70]
    exact rationalBound_inv_neg hz66 (by norm_num) (by norm_num) (by norm_num)
  let z71 : ℝ := z69*z70
  have hz71 : RationalBound (-304412879970082759059175862451623653/12500000000000000000000000000000000) (-2435303039732458260011078860316316739/100000000000000000000000000000000000) z71 := by
    dsimp only [z71]
    exact rationalBound_mul hz69 hz70
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z72 : ℝ := qsiBesselYNoninteger z0 (1/10)
  have hz72 : RationalBound (-304412879970082759059175862451623653/12500000000000000000000000000000000) (-2435303039732458260011078860316316739/100000000000000000000000000000000000) z72 := by
    dsimp only [z72]
    unfold qsiBesselYNoninteger
    convert hz71 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71]) <;> ring_nf
  let z73 : ℝ := z64*z9
  have hz73 : RationalBound (-1103350939395050070008873364011029/100000000000000000000000000000000000) (-137918867421253817483330191204729/12500000000000000000000000000000000) z73 := by
    dsimp only [z73]
    exact rationalBound_mul hz64 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := z73+z11
  have hz74 : RationalBound (7700844481016590191912070580828093/3125000000000000000000000000000000) (123213511697725111124832327033794933/50000000000000000000000000000000000) z74 := by
    dsimp only [z74]
    exact rationalBound_add hz73 hz11 (by norm_num) (by norm_num)
  let z75 : ℝ := 1/z66
  have hz75 : RationalBound (-100088583754404945689773421455862921/100000000000000000000000000000000000) (-12511072969300606008042158731768181/12500000000000000000000000000000000) z75 := by
    dsimp only [z75]
    exact rationalBound_inv_neg hz66 (by norm_num) (by norm_num) (by norm_num)
  let z76 : ℝ := z74*z75
  have hz76 : RationalBound (-246645317704642265931411566839699739/100000000000000000000000000000000000) (-123322658850860051594974099795001319/50000000000000000000000000000000000) z76 := by
    dsimp only [z76]
    exact rationalBound_mul hz74 hz75
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z77 : ℝ := qsiBesselYNoninteger (z0-1) (1/10)
  have hz77 : RationalBound (-246645317704642265931411566839699739/100000000000000000000000000000000000) (-123322658850860051594974099795001319/50000000000000000000000000000000000) z77 := by
    dsimp only [z77]
    unfold qsiBesselYNoninteger
    rw [mul_sub,mul_one,Real.sin_sub_pi,Real.cos_sub_pi,show -(z0-1)=1-z0 by ring]
    simp only [div_neg,neg_sub,neg_add_rev]
    convert hz76 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76]) <;> ring_nf
  let z78 : ℝ := 4
  have hz78 : RationalBound 4 4 z78 := by
    dsimp only [z78]
    constructor <;> norm_num
  let z79 : ℝ := 1/z78
  have hz79 : RationalBound (1/4) (1/4) z79 := by
    dsimp only [z79]
    exact rationalBound_inv_pos hz78 (by norm_num) (by norm_num) (by norm_num)
  let z80 : ℝ := z1*z79
  have hz80 : RationalBound (157079632679489661923/200000000000000000000) (314159265358979323847/400000000000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_mul hz1 hz79
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z81 : ℝ := z8*z8
  have hz81 : RationalBound (3896956553785975743049040538373/50000000000000000000000000000000000) (1948478276981145436933451288273/25000000000000000000000000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_mul hz8 hz8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z82 : ℝ := z72*z72
  have hz82 : RationalBound (5930700895330151174627760147052422517/10000000000000000000000000000000000) (926672014916800130479946707362765577/1562500000000000000000000000000000) z82 := by
    dsimp only [z82]
    exact rationalBound_mul hz72 hz72
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z83 : ℝ := z81+z82
  have hz83 : RationalBound (14826754186803654829557271892151325479/25000000000000000000000000000000000) (2965350837429415813764916850251107501/5000000000000000000000000000000000) z83 := by
    dsimp only [z83]
    exact rationalBound_add hz81 hz82 (by norm_num) (by norm_num)
  let z84 : ℝ := z80*z83
  have hz84 : RationalBound (23289811014922035466885191998597307603/50000000000000000000000000000000000) (23289811015461485000532751721863553107/50000000000000000000000000000000000) z84 := by
    dsimp only [z84]
    exact rationalBound_mul hz80 hz83
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z85 : ℝ := -z1
  have hz85 : RationalBound (-314159265358979323847/100000000000000000000) (-157079632679489661923/50000000000000000000) z85 := by
    dsimp only [z85]
    exact rationalBound_neg hz1 (by norm_num) (by norm_num)
  let z86 : ℝ := 1/z78
  have hz86 : RationalBound (1/4) (1/4) z86 := by
    dsimp only [z86]
    exact rationalBound_inv_pos hz78 (by norm_num) (by norm_num) (by norm_num)
  let z87 : ℝ := z85*z86
  have hz87 : RationalBound (-314159265358979323847/400000000000000000000) (-157079632679489661923/200000000000000000000) z87 := by
    dsimp only [z87]
    exact rationalBound_mul hz85 hz86
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z88 : ℝ := z8*z9
  have hz88 : RationalBound (115786466542941464989979799316717/50000000000000000000000000000000000) (4631458661927347607958079806327/2000000000000000000000000000000000) z88 := by
    dsimp only [z88]
    exact rationalBound_mul hz8 hz9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z89 : ℝ := z72*z77
  have hz89 : RationalBound (3003280459673884315347780497630664037/50000000000000000000000000000000000) (240262436779539821264675127786100139/4000000000000000000000000000000000) z89 := by
    dsimp only [z89]
    exact rationalBound_mul hz72 hz77
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z90 : ℝ := z88+z89
  have hz90 : RationalBound (1501698123070213628406385238714990377/25000000000000000000000000000000000) (240271699696863675959891043945712793/4000000000000000000000000000000000) z90 := by
    dsimp only [z90]
    exact rationalBound_add hz88 hz89 (by norm_num) (by norm_num)
  let z91 : ℝ := (1/10)
  have hz91 : RationalBound (1/10) (1/10) z91 := by
    dsimp only [z91]
    constructor <;> norm_num
  let z92 : ℝ := z91*z90
  have hz92 : RationalBound (12013584984561709027251081909719923/2000000000000000000000000000000000) (600679249242159189899727609864281983/100000000000000000000000000000000000) z92 := by
    dsimp only [z92]
    exact rationalBound_mul hz91 hz90
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z93 : ℝ := -z0
  have hz93 : RationalBound (-148660687473185055226120082139313967/100000000000000000000000000000000000) (-74330343736592527613060041069656983/50000000000000000000000000000000000) z93 := by
    dsimp only [z93]
    exact rationalBound_neg hz0 (by norm_num) (by norm_num)
  let z94 : ℝ := z12+z93
  have hz94 : RationalBound (1339312526814944773879917860686033/100000000000000000000000000000000000) (669656263407472386939958930343017/50000000000000000000000000000000000) z94 := by
    dsimp only [z94]
    exact rationalBound_add hz12 hz93 (by norm_num) (by norm_num)
  let z95 : ℝ := z8*z8
  have hz95 : RationalBound (3896956553785975743049040538373/50000000000000000000000000000000000) (1948478276981145436933451288273/25000000000000000000000000000000000) z95 := by
    dsimp only [z95]
    exact rationalBound_mul hz8 hz8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z96 : ℝ := z72*z72
  have hz96 : RationalBound (5930700895330151174627760147052422517/10000000000000000000000000000000000) (926672014916800130479946707362765577/1562500000000000000000000000000000) z96 := by
    dsimp only [z96]
    exact rationalBound_mul hz72 hz72
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z97 : ℝ := z95+z96
  have hz97 : RationalBound (14826754186803654829557271892151325479/25000000000000000000000000000000000) (2965350837429415813764916850251107501/5000000000000000000000000000000000) z97 := by
    dsimp only [z97]
    exact rationalBound_add hz95 hz96 (by norm_num) (by norm_num)
  let z98 : ℝ := z94*z97
  have hz98 : RationalBound (794306304575682586157771167406394031/100000000000000000000000000000000000) (12411036009282510649754302174423331/1562500000000000000000000000000000) z98 := by
    dsimp only [z98]
    exact rationalBound_mul hz94 hz97
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z99 : ℝ := z92+z98
  have hz99 : RationalBound (1394985553803768037520325262892390181/100000000000000000000000000000000000) (1394985553836239871484002949027375167/100000000000000000000000000000000000) z99 := by
    dsimp only [z99]
    exact rationalBound_add hz92 hz98 (by norm_num) (by norm_num)
  let z100 : ℝ := z87*z99
  have hz100 : RationalBound (-1095619091948955048203937579386255507/100000000000000000000000000000000000) (-547809545961725864721615388284097243/50000000000000000000000000000000000) z100 := by
    dsimp only [z100]
    exact rationalBound_mul hz87 hz99
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z101 : ℝ := qsiHankelS z0 (1/10)
  have hz101 : RationalBound (23289811014922035466885191998597307603/50000000000000000000000000000000000) (23289811015461485000532751721863553107/50000000000000000000000000000000000) z101 := by
    dsimp only [z101]
    unfold qsiHankelS
    convert hz84 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100]) <;> ring_nf
  let z102 : ℝ := qsiHankelQ z0 (1/10)
  have hz102 : RationalBound (-1095619091948955048203937579386255507/100000000000000000000000000000000000) (-547809545961725864721615388284097243/50000000000000000000000000000000000) z102 := by
    dsimp only [z102]
    unfold qsiHankelQ
    convert hz100 using 1 <;> (try dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101]) <;> ring_nf
  refine ⟨rationalBound_widen hz101 (by norm_num) (by norm_num),
    rationalBound_widen hz102 (by norm_num) (by norm_num),?_⟩
  have hneg : z66 < 0 := by linarith only [hz66.2]
  exact ne_of_lt hneg

end Mukanov


namespace Mukanov
open MeasureTheory Filter Topology Set

/-- Reciprocal Gamma is continuous even at the poles of Gamma. -/
lemma real_reciprocal_Gamma_continuous : Continuous (fun a : ℝ => (Real.Gamma a)⁻¹) := by
  have h := Complex.continuous_re.comp
    (Complex.differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal)
  simpa [Function.comp_def,Complex.Gamma_ofReal] using h

lemma real0F1Term_joint_continuous (n : ℕ) :
    Continuous (fun p : ℝ×ℝ => real0F1Term p.1 p.2 n) := by
  have hg : Continuous (fun p : ℝ×ℝ => (Real.Gamma (p.1+n))⁻¹) :=
    real_reciprocal_Gamma_continuous.comp (continuous_fst.add continuous_const)
  unfold real0F1Term
  exact (continuous_const.mul hg).mul (continuous_snd.pow n)

lemma real0F1_zero_add_tail (a x : ℝ) :
    real0F1 a x=real0F1Term a x 0+∑' n : ℕ, real0F1Term a x (n+1) := by
  have h := (real0F1Term_hasSum a x).summable.sum_add_tsum_nat_add 1
  simpa only [Finset.sum_range_one,(real0F1Term_hasSum a x).tsum_eq] using h.symm

/-- Joint continuity follows from a locally uniform geometric majorant, not
from pointwise convergence plus compactness. The same majorant controls every
parameter in the explicit local set used in the proof. -/
theorem real0F1_joint_continuousAt {a x : ℝ} (ha : -1/2 < a) (hx : |x| < 1/2) :
    ContinuousAt (fun p : ℝ×ℝ => real0F1 p.1 p.2) (a,x) := by
  let C := |real0F1Term a x 1|+1
  let S : Set (ℝ×ℝ) := {p | -1/2 < p.1 ∧ |p.2| < 1/2 ∧ |real0F1Term p.1 p.2 1| < C}
  have hopen : IsOpen S := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_snd.abs continuous_const).inter
      (isOpen_lt (real0F1Term_joint_continuous 1).abs continuous_const))
  have hmem : (a,x) ∈ S := ⟨ha,hx,by dsimp [C]; linarith⟩
  have hb (n : ℕ) (p : ℝ×ℝ) (hp : p ∈ S) :
      ‖real0F1Term p.1 p.2 (n+1)‖ ≤ C*(1/2:ℝ)^n := by
    induction n with
    | zero => simpa only [zero_add,pow_zero,mul_one,Real.norm_eq_abs] using hp.2.2.le
    | succ n ih =>
      have hr := real0F1Term_tail_ratio hp.1.le hp.2.1.le (n := n+1) (by omega)
      rw [Real.norm_eq_abs] at ih ⊢
      have hs := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/2)
      rw [pow_succ]
      nlinarith only [hr,hs]
  have hu : Summable (fun n : ℕ => C*(1/2:ℝ)^n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left C
  have hc := continuousOn_tsum (s := S) (fun n => (real0F1Term_joint_continuous (n+1)).continuousOn) hu hb
  have ht := hc.continuousAt (hopen.mem_nhds hmem)
  have h := (real0F1Term_joint_continuous 0).continuousAt.add ht
  change ContinuousAt (fun p : ℝ×ℝ => real0F1Term p.1 p.2 0+∑' n : ℕ, real0F1Term p.1 p.2 (n+1)) (a,x) at h
  simpa only [← real0F1_zero_add_tail] using h

/-- Canonical J is jointly continuous in order and positive argument on the
local chart covering all four Bessel orders at the benchmark. -/
theorem qsiBesselJ_joint_continuousAt {nu z : ℝ}
    (hnu : -3/2 < nu) (hz : 0 < z) (hz1 : z < 1) :
    ContinuousAt (fun p : ℝ×ℝ => qsiBesselJ p.1 p.2) (nu,z) := by
  have hx : |(-z^2/4:ℝ)| < 1/2 := by rw [abs_of_nonpos (by nlinarith)]; nlinarith
  have hF := (real0F1_joint_continuousAt (a := nu+1) (by linarith) hx).comp
    (x := (nu,z)) (by fun_prop : ContinuousAt (fun p : ℝ×ℝ => (p.1+1,-p.2^2/4)) (nu,z))
  have hp : ContinuousAt (fun p : ℝ×ℝ => (p.2/2)^p.1) (nu,z) :=
    (continuous_snd.continuousAt.div_const 2).rpow continuous_fst.continuousAt
      (Or.inl (by positivity : z/2 ≠ 0))
  exact hp.mul hF

/-- Only the noninteger chart is used for Y; its denominator is explicitly
bounded away from zero locally by continuity. -/
theorem qsiBesselY_joint_continuousAt {nu z : ℝ}
    (hlo : -3/2 < nu) (hhi : nu < 3/2) (hz : 0 < z) (hz1 : z < 1)
    (hs : Real.sin (Real.pi*nu) ≠ 0) :
    ContinuousAt (fun p : ℝ×ℝ => qsiBesselYNoninteger p.1 p.2) (nu,z) := by
  have hJ := qsiBesselJ_joint_continuousAt hlo hz hz1
  have hJm := (qsiBesselJ_joint_continuousAt (nu := -nu) (by linarith) hz hz1).comp
    (x := (nu,z)) (by fun_prop : ContinuousAt (fun p : ℝ×ℝ => (-p.1,p.2)) (nu,z))
  unfold qsiBesselYNoninteger
  exact ((by fun_prop : ContinuousAt (fun p : ℝ×ℝ => Real.cos (Real.pi*p.1)) (nu,z)).mul hJ).sub hJm |>.div (by fun_prop) hs

/-- All four real Bessel values in the actual Hankel moments vary continuously
on a neighborhood of the original physical benchmark. -/
theorem qsiHankelSQ_joint_continuousAt {nu z : ℝ}
    (hlo : 0 < nu) (hhi : nu < 3/2) (hz : 0 < z) (hz1 : z < 1)
    (hs : Real.sin (Real.pi*nu) ≠ 0) :
    ContinuousAt (fun p : ℝ×ℝ => qsiHankelS p.1 p.2) (nu,z) ∧
    ContinuousAt (fun p : ℝ×ℝ => qsiHankelQ p.1 p.2) (nu,z) := by
  have hJ := qsiBesselJ_joint_continuousAt (by linarith : -3/2 < nu) hz hz1
  have hY := qsiBesselY_joint_continuousAt (by linarith) hhi hz hz1 hs
  have hsin : Real.sin (Real.pi*(nu-1)) ≠ 0 := by
    rw [mul_sub,mul_one,Real.sin_sub_pi]
    exact neg_ne_zero.mpr hs
  have hm : ContinuousAt (fun p : ℝ×ℝ => (p.1-1,p.2)) (nu,z) := by fun_prop
  have hJm := (qsiBesselJ_joint_continuousAt (nu := nu-1) (by linarith) hz hz1).comp (x := (nu,z)) hm
  have hYm := (qsiBesselY_joint_continuousAt (nu := nu-1) (by linarith) (by linarith) hz hz1 hsin).comp (x := (nu,z)) hm
  unfold qsiHankelS qsiHankelQ
  constructor <;> fun_prop

end Mukanov


namespace Mukanov
open Filter Topology Set

/-- An open chart in the original physical (mu,sigma_c) plane. -/
def QSIHankelPhysicalChart : Set (ℝ×ℝ) := Ioo 0 (1/2) ×ˢ Ioo 0 1

lemma qsiHankelPhysicalChart_isOpen : IsOpen QSIHankelPhysicalChart := isOpen_Ioo.prod isOpen_Ioo

lemma qsiHankelOrder_local_bounds {mu : ℝ} (hm : 0 < mu) (hl : mu < 1/2) :
    1 < qsiHankelOrder mu ∧ qsiHankelOrder mu < 3/2 := by
  have hsq : 0 < mu^2 := sq_pos_of_pos hm
  have hrad : 0 ≤ 9/4-mu^2 := by nlinarith
  have hs := Real.sq_sqrt hrad
  have hp := Real.sqrt_nonneg (9/4-mu^2)
  unfold qsiHankelOrder
  constructor <;> nlinarith

lemma qsiHankel_local_sin_ne_zero {mu : ℝ} (hm : 0 < mu) (hl : mu < 1/2) :
    Real.sin (Real.pi*qsiHankelOrder mu) ≠ 0 := by
  have hb := qsiHankelOrder_local_bounds hm hl
  have hp : 0 < Real.pi*(qsiHankelOrder mu-1) := mul_pos Real.pi_pos (by linarith)
  have hlt : Real.pi*(qsiHankelOrder mu-1) < Real.pi := by
    have h := mul_lt_mul_of_pos_left (show qsiHankelOrder mu-1 < 1 by linarith) Real.pi_pos
    simpa using h
  have hs := Real.sin_pos_of_pos_of_lt_pi hp hlt
  have he : Real.pi*qsiHankelOrder mu=Real.pi*(qsiHankelOrder mu-1)+Real.pi := by ring
  rw [he,Real.sin_add_pi]
  exact neg_ne_zero.mpr hs.ne'

lemma qsiHankelOrder_continuous : Continuous qsiHankelOrder := by unfold qsiHankelOrder; fun_prop

theorem qsiHankelSQ_physical_continuousAt {p : ℝ×ℝ} (hp : p ∈ QSIHankelPhysicalChart) :
    ContinuousAt (fun x : ℝ×ℝ => qsiHankelS (qsiHankelOrder x.1) x.2) p ∧
    ContinuousAt (fun x : ℝ×ℝ => qsiHankelQ (qsiHankelOrder x.1) x.2) p := by
  have hnu := qsiHankelOrder_local_bounds hp.1.1 hp.1.2
  have hs := qsiHankel_local_sin_ne_zero hp.1.1 hp.1.2
  have h := qsiHankelSQ_joint_continuousAt (by linarith : 0 < qsiHankelOrder p.1)
    hnu.2 hp.2.1 hp.2.2 hs
  have hc : ContinuousAt (fun x : ℝ×ℝ => (qsiHankelOrder x.1,x.2)) p :=
    (qsiHankelOrder_continuous.comp continuous_fst).continuousAt.prodMk continuous_snd.continuousAt
  exact ⟨h.1.comp (f := fun x : ℝ×ℝ => (qsiHankelOrder x.1,x.2))
    (g := fun y : ℝ×ℝ => qsiHankelS y.1 y.2) hc,
    h.2.comp (f := fun x : ℝ×ℝ => (qsiHankelOrder x.1,x.2))
    (g := fun y : ℝ×ℝ => qsiHankelQ y.1 y.2) hc⟩

/-- Strict positivity follows from the canonical signed Wronskian. -/
theorem qsiHankelS_pos {nu z : ℝ} (hz : 0 < z) (hs : Real.sin (Real.pi*nu) ≠ 0) :
    0 < qsiHankelS nu z := by
  have hw := qsiHankel_signed_normalization hz hs
  rw [← qsiHankelPhi_normSq]
  have hn := Complex.normSq_nonneg (qsiHankelPhi nu z)
  by_contra h
  have he : Complex.normSq (qsiHankelPhi nu z)=0 := le_antisymm (le_of_not_gt h) hn
  have hp : qsiHankelPhi nu z=0 := Complex.normSq_eq_zero.mp he
  norm_num [hp] at hw

/-- This is the original momentum amplitude, not a normalized surrogate. -/
theorem qsiHankelMomentum_normSq {nu z : ℝ} (hz : 0 < z)
    (hs : Real.sin (Real.pi*nu) ≠ 0) :
    Complex.normSq (qsiHankelMomentum nu z)=(qsiHankelQ nu z^2+1/4)/qsiHankelS nu z := by
  have hw := qsiHankel_signed_normalization hz hs
  have hp := qsiHankelS_pos hz hs
  have h := Complex.normSq_mul (star (qsiHankelPhi nu z)) (qsiHankelMomentum nu z)
  have he : Complex.normSq (star (qsiHankelPhi nu z))=qsiHankelS nu z := by
    simpa using qsiHankelPhi_normSq nu z
  rw [he] at h
  rw [Complex.normSq_apply,qsiHankel_product_re,hw] at h
  apply (eq_div_iff hp.ne').mpr
  nlinarith only [h]

noncomputable def qsiHankelChartA (p : ℝ×ℝ) : ℝ := 3*qsiHankelS (qsiHankelOrder p.1) p.2
noncomputable def qsiHankelChartB (p : ℝ×ℝ) : ℝ := 3*qsiHankelQ (qsiHankelOrder p.1) p.2
noncomputable def qsiHankelChartC (p : ℝ×ℝ) : ℝ :=
  3*(qsiHankelQ (qsiHankelOrder p.1) p.2^2+1/4)/qsiHankelS (qsiHankelOrder p.1) p.2

/-- The chart equals the three original canonical moments everywhere here. -/
theorem qsiHankelChart_original_entries {p : ℝ×ℝ} (hp : p ∈ QSIHankelPhysicalChart) :
    qsiHankelChartA p=3*Complex.normSq (qsiHankelPhi (qsiHankelOrder p.1) p.2) ∧
    qsiHankelChartB p=3*(star (qsiHankelPhi (qsiHankelOrder p.1) p.2)*
      qsiHankelMomentum (qsiHankelOrder p.1) p.2).re ∧
    qsiHankelChartC p=3*Complex.normSq (qsiHankelMomentum (qsiHankelOrder p.1) p.2) := by
  have hs := qsiHankel_local_sin_ne_zero hp.1.1 hp.1.2
  simp only [qsiHankelChartA,qsiHankelChartB,qsiHankelChartC,qsiHankelPhi_normSq,
    qsiHankel_product_re,qsiHankelMomentum_normSq hp.2.1 hs,mul_div_assoc,and_self]

theorem qsiHankelChart_entries_continuousAt {p : ℝ×ℝ} (hp : p ∈ QSIHankelPhysicalChart) :
    ContinuousAt qsiHankelChartA p ∧ ContinuousAt qsiHankelChartB p ∧ ContinuousAt qsiHankelChartC p := by
  have hS := (qsiHankelSQ_physical_continuousAt hp).1
  have hQ := (qsiHankelSQ_physical_continuousAt hp).2
  have hs := qsiHankelS_pos hp.2.1 (qsiHankel_local_sin_ne_zero hp.1.1 hp.1.2)
  unfold qsiHankelChartA qsiHankelChartB qsiHankelChartC
  refine ⟨?_,?_,?_⟩ <;> fun_prop (disch := positivity)

end Mukanov


namespace Mukanov
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The two-parameter shell chart preserves the exact quantum CP boundary.
It is not a replacement for identifying the manuscript Hankel amplitudes. -/
noncomputable def qsiBoundaryDiffusion (s q : ℝ) : Mat2 :=
  qsiDiffusionMatrix (3*s) (3*q) (3*(q^2+1/4)/s)

/-- A signed normalized shell has strictly positive field norm. -/
theorem qsiShell_normSq_pos_of_signed {phi pi : ℂ}
    (hW : (star phi*pi).im = (-1/2 : ℝ)) : 0 < Complex.normSq phi := by
  have hn := Complex.normSq_nonneg phi
  by_contra h
  have hz : Complex.normSq phi = 0 := le_antisymm (le_of_not_gt h) hn
  have hp : phi = 0 := Complex.normSq_eq_zero.mp hz
  norm_num [hp] at hW

/-- Preserve the relation between all three diffusion entries, rather than
checking CP on a Cartesian interval box that crosses the boundary. -/
theorem qsiShell_momentum_normSq {phi pi : ℂ}
    (hW : (star phi*pi).im = (-1/2 : ℝ)) :
    Complex.normSq pi = ((star phi*pi).re^2+1/4)/Complex.normSq phi := by
  have hs := qsiShell_normSq_pos_of_signed hW
  have h := complex_shell_gram_determinant phi pi
  rw [hW] at h
  apply (eq_div_iff hs.ne').mpr
  nlinarith

/-- Exact equality for the original amplitudes, not for nearby normalized
surrogates. Proving hW for the actual Hankel functions remains independent. -/
theorem qsiShellDiffusion_eq_boundary {phi pi : ℂ}
    (hW : (star phi*pi).im = (-1/2 : ℝ)) :
    qsiShellDiffusion phi pi =
      qsiBoundaryDiffusion (Complex.normSq phi) (star phi*pi).re := by
  unfold qsiShellDiffusion qsiShellQQ qsiShellQP qsiShellPP qsiBoundaryDiffusion
  rw [qsiShell_momentum_normSq hW]
  congr 1
  ring

theorem qsiBoundaryDiffusion_det {s : ℝ} (hs : 0 < s) (q : ℝ) :
    Matrix.det (qsiBoundaryDiffusion s q) = (9/4 : ℝ) := by
  simp [qsiBoundaryDiffusion,qsiDiffusionMatrix,Mat2.ofEntries,Matrix.det_fin_two]
  field_simp [hs.ne']
  ring

/-- A real Gram factor for the normalized boundary chart. -/
noncomputable def qsiBoundaryRealFactor (s q : ℝ) : Mat2 :=
  Mat2.ofEntries (Real.sqrt s) 0 (q/Real.sqrt s) (1/(2*Real.sqrt s))

theorem qsiBoundaryDiffusion_real_factor {s : ℝ} (hs : 0 < s) (q : ℝ) :
    qsiBoundaryDiffusion s q =
      (3:ℝ) • (qsiBoundaryRealFactor s q * (qsiBoundaryRealFactor s q).transpose) := by
  have hr := Real.sq_sqrt hs.le
  have hn := (Real.sqrt_pos.mpr hs).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qsiBoundaryDiffusion,qsiBoundaryRealFactor,qsiDiffusionMatrix,
      Mat2.ofEntries,Matrix.mul_apply,Matrix.transpose_apply,Mat2.transpose,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;>
    field_simp [hs.ne',hn] <;> (try simp only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]) <;> nlinarith [hr]

noncomputable def qsiBoundaryComplexVector (s q : ℝ) : Quad → ℂ :=
  ![(Real.sqrt s : ℂ), (q/Real.sqrt s : ℝ) - (1/(2*Real.sqrt s) : ℝ)*Complex.I]

/-- Exact rank-one microscopic CP factorization, including its sign. -/
theorem qsiBoundaryDiffusion_cp_factor {s : ℝ} (hs : 0 < s) (q : ℝ) :
    qsiInfinitesimalCP (qsiBoundaryDiffusion s q) =
      (3:ℂ) • Matrix.vecMulVec (qsiBoundaryComplexVector s q)
        (star (qsiBoundaryComplexVector s q)) := by
  have hr := Real.sq_sqrt hs.le
  have hn := (Real.sqrt_pos.mpr hs).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qsiInfinitesimalCP,qsiBoundaryDiffusion,qsiBoundaryComplexVector,
      qsiDiffusionMatrix,Mat2.ofEntries,Mat2.omega,complexify2,Matrix.vecMulVec,
      Complex.mul_re,Complex.mul_im] <;>
    field_simp [hs.ne',hn] <;> (try simp only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]) <;> nlinarith [hr]

theorem qsiBoundaryDiffusion_cp {s : ℝ} (hs : 0 < s) (q : ℝ) :
    (qsiInfinitesimalCP (qsiBoundaryDiffusion s q)).PosSemidef := by
  rw [qsiBoundaryDiffusion_cp_factor hs]
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℂ) ≤ 3)

theorem qsiBoundaryDiffusion_posSemidef {s : ℝ} (hs : 0 < s) (q : ℝ) :
    (qsiBoundaryDiffusion s q).PosSemidef := by
  rw [qsiBoundaryDiffusion_real_factor hs]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Mat2.transpose] using
    (Matrix.posSemidef_self_mul_conjTranspose (qsiBoundaryRealFactor s q)).smul
      (by norm_num : (0:ℝ) ≤ 3)

/-- The Cartesian-box obstruction is a proved regression, not a numerical
counterexample to the original physical diffusion. -/
theorem qsiBoundaryDiffusion_lower_pp_not_cp {s e : ℝ} (hs : 0 < s) (he : 0 < e) (q : ℝ) :
    ¬(qsiInfinitesimalCP (qsiDiffusionMatrix (3*s) (3*q) (3*(q^2+1/4)/s-e))).PosSemidef := by
  intro h
  have hd := h.det_nonneg
  rw [qsiInfinitesimalCP_det] at hd
  have hr : Matrix.det (qsiDiffusionMatrix (3*s) (3*q) (3*(q^2+1/4)/s-e)) - 9/4 = -3*s*e := by
    simp [qsiDiffusionMatrix,Mat2.ofEntries,Matrix.det_fin_two]
    field_simp [hs.ne']
    ring
  rw [hr] at hd
  have hreal : (0:ℝ) ≤ -3*s*e := by exact_mod_cast hd
  nlinarith [mul_pos hs he]

end Mukanov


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


namespace Mukanov
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 2400000 in
/-- Rational box certificate on the normalized shell chart. This does NOT
assert that actual Hankel amplitudes lie in the displayed box. -/
theorem qsiBoundaryBenchmark_enclosures (s q : ℝ)
    (hs : RationalBound (46579622/100000) (46579623/100000) s)
    (hq : RationalBound (-10956191/1000000) (-10956190/1000000) q) :
    let a := 3*s
    let b := 3*q
    let c := 3*(q^2+1/4)/s
    let V := qsiStationaryFieldVariance (1/5) a b c
    0 < V ∧
    (1/5)*qsiEigenDiffusion (1/5) a b c 1 1/(-2*qsiLambdaFast (1/5)*V) ≤
      3*‖qsiFastVector (1/5)‖^2/V ∧
    qsiActualSlowUpperSq (1/5) 1 a b c V (1/10) ≤ (3/4)*(1/1000000) ∧
    (29/10 : ℝ) ≤ qsiEBWitness (1/5) a b c (1/10) ∧
    qsiEBWitness (1/5) a b c (3/10) ≤ -(2/5) ∧
    (7/5)*(1/1000000) ≤ 20*‖qsiFastVector (1/5)‖^2*Real.exp (2*qsiLambdaFast (1/5)*(3/10))/V := by
  have hmu : (0:ℝ) < 1/5 := by norm_num
  have hlight : (1/5:ℝ) < 3/2 := by norm_num
  have hspos : 0 < s := by linarith only [hs.1]
  let z0 : ℝ := s
  have hz0 : RationalBound (23289811/50000) (46579623/100000) z0 := by
    dsimp only [z0]
    convert hs using 1 <;> norm_num
  let z1 : ℝ := q
  have hz1 : RationalBound (-10956191/1000000) (-1095619/100000) z1 := by
    dsimp only [z1]
    convert hq using 1 <;> norm_num
  let z2 : ℝ := (1/5)
  have hz2 : RationalBound (1/5) (1/5) z2 := by
    dsimp only [z2]
    constructor <;> norm_num
  let z3 : ℝ := 2
  have hz3 : RationalBound 2 2 z3 := by
    dsimp only [z3]
    constructor <;> norm_num
  let z4 : ℝ := 3
  have hz4 : RationalBound 3 3 z4 := by
    dsimp only [z4]
    constructor <;> norm_num
  let z5 : ℝ := qsiGap (1/5)
  have hz5 : RationalBound (2973213749463/1000000000000) (371651718683/125000000000) z5 := by
    dsimp only [z5]
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 9-4*(1/5:ℝ)^2 by norm_num)
    have hn := Real.sqrt_nonneg (9-4*(1/5:ℝ)^2)
    unfold qsiGap
    constructor <;> nlinarith
  let z6 : ℝ := -z4
  have hz6 : RationalBound (-3) (-3) z6 := by
    dsimp only [z6]
    exact rationalBound_neg hz4 (by norm_num) (by norm_num)
  let z7 : ℝ := z6+z5
  have hz7 : RationalBound (-26786250537/1000000000000) (-3348281317/125000000000) z7 := by
    dsimp only [z7]
    exact rationalBound_add hz6 hz5 (by norm_num) (by norm_num)
  let z8 : ℝ := 1/z3
  have hz8 : RationalBound (1/2) (1/2) z8 := by
    dsimp only [z8]
    exact rationalBound_inv_pos hz3 (by norm_num) (by norm_num) (by norm_num)
  let z9 : ℝ := z7*z8
  have hz9 : RationalBound (-26786250537/2000000000000) (-3348281317/250000000000) z9 := by
    dsimp only [z9]
    exact rationalBound_mul hz7 hz8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z10 : ℝ := qsiLambdaSlow (1/5)
  have hz10 : RationalBound (-26786250537/2000000000000) (-3348281317/250000000000) z10 := by
    dsimp only [z10]
    change RationalBound _ _ ((-3+qsiGap (1/5))/2)
    convert hz9 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9] <;> ring_nf
  let z11 : ℝ := -z4
  have hz11 : RationalBound (-3) (-3) z11 := by
    dsimp only [z11]
    exact rationalBound_neg hz4 (by norm_num) (by norm_num)
  let z12 : ℝ := -z5
  have hz12 : RationalBound (-371651718683/125000000000) (-2973213749463/1000000000000) z12 := by
    dsimp only [z12]
    exact rationalBound_neg hz5 (by norm_num) (by norm_num)
  let z13 : ℝ := z11+z12
  have hz13 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z13 := by
    dsimp only [z13]
    exact rationalBound_add hz11 hz12 (by norm_num) (by norm_num)
  let z14 : ℝ := 1/z3
  have hz14 : RationalBound (1/2) (1/2) z14 := by
    dsimp only [z14]
    exact rationalBound_inv_pos hz3 (by norm_num) (by norm_num) (by norm_num)
  let z15 : ℝ := z13*z14
  have hz15 : RationalBound (-746651718683/250000000000) (-5973213749463/2000000000000) z15 := by
    dsimp only [z15]
    exact rationalBound_mul hz13 hz14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z16 : ℝ := qsiLambdaFast (1/5)
  have hz16 : RationalBound (-746651718683/250000000000) (-5973213749463/2000000000000) z16 := by
    dsimp only [z16]
    change RationalBound _ _ ((-3-qsiGap (1/5))/2)
    convert hz15 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15] <;> ring_nf
  let z17 : ℝ := z4*z0
  have hz17 : RationalBound (69869433/50000) (139738869/100000) z17 := by
    dsimp only [z17]
    exact rationalBound_mul hz4 hz0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z18 : ℝ := z4*z1
  have hz18 : RationalBound (-32868573/1000000) (-3286857/100000) z18 := by
    dsimp only [z18]
    exact rationalBound_mul hz4 hz1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z19 : ℝ := z1*z1
  have hz19 : RationalBound (1200380993161/10000000000) (120038121228481/1000000000000) z19 := by
    dsimp only [z19]
    exact rationalBound_mul hz1 hz1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := (1/4)
  have hz20 : RationalBound (1/4) (1/4) z20 := by
    dsimp only [z20]
    constructor <;> norm_num
  let z21 : ℝ := z19+z20
  have hz21 : RationalBound (1202880993161/10000000000) (120288121228481/1000000000000) z21 := by
    dsimp only [z21]
    exact rationalBound_add hz19 hz20 (by norm_num) (by norm_num)
  let z22 : ℝ := z4*z21
  have hz22 : RationalBound (3608642979483/10000000000) (360864363685443/1000000000000) z22 := by
    dsimp only [z22]
    exact rationalBound_mul hz4 hz21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z23 : ℝ := 1/z0
  have hz23 : RationalBound (42937230299/20000000000000) (42937231221/20000000000000) z23 := by
    dsimp only [z23]
    exact rationalBound_inv_pos hz0 (by norm_num) (by norm_num) (by norm_num)
  let z24 : ℝ := z22*z23
  have hz24 : RationalBound (15494513467693/20000000000000) (15494516622981/20000000000000) z24 := by
    dsimp only [z24]
    exact rationalBound_mul hz22 hz23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z25 : ℝ := z2*z2
  have hz25 : RationalBound (1/25) (1/25) z25 := by
    dsimp only [z25]
    exact rationalBound_mul hz2 hz2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z26 : ℝ := 9
  have hz26 : RationalBound 9 9 z26 := by
    dsimp only [z26]
    constructor <;> norm_num
  let z27 : ℝ := z25+z26
  have hz27 : RationalBound (226/25) (226/25) z27 := by
    dsimp only [z27]
    exact rationalBound_add hz25 hz26 (by norm_num) (by norm_num)
  let z28 : ℝ := z27*z17
  have hz28 : RationalBound (7895245929/625000) (15790492197/1250000) z28 := by
    dsimp only [z28]
    exact rationalBound_mul hz27 hz17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z29 : ℝ := z24+z28
  have hz29 : RationalBound (252663364241467693/20000000000000) (252663369668622981/20000000000000) z29 := by
    dsimp only [z29]
    exact rationalBound_add hz24 hz28 (by norm_num) (by norm_num)
  let z30 : ℝ := 6
  have hz30 : RationalBound 6 6 z30 := by
    dsimp only [z30]
    constructor <;> norm_num
  let z31 : ℝ := z30*z18
  have hz31 : RationalBound (-98605719/500000) (-9860571/50000) z31 := by
    dsimp only [z31]
    exact rationalBound_mul hz30 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z32 : ℝ := z29+z31
  have hz32 : RationalBound (248719135481467693/20000000000000) (248719141268622981/20000000000000) z32 := by
    dsimp only [z32]
    exact rationalBound_add hz29 hz31 (by norm_num) (by norm_num)
  let z33 : ℝ := z2*z2
  have hz33 : RationalBound (1/25) (1/25) z33 := by
    dsimp only [z33]
    exact rationalBound_mul hz2 hz2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z34 : ℝ := z30*z33
  have hz34 : RationalBound (6/25) (6/25) z34 := by
    dsimp only [z34]
    exact rationalBound_mul hz30 hz33
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z35 : ℝ := 1/z34
  have hz35 : RationalBound (208333333333333/50000000000000) (416666666666667/100000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_inv_pos hz34 (by norm_num) (by norm_num) (by norm_num)
  let z36 : ℝ := z32*z35
  have hz36 : RationalBound (259082432793195099/5000000000000) (5181648776429649583/100000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_mul hz32 hz35
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z37 : ℝ := z2*z36
  have hz37 : RationalBound (259082432793195099/25000000000000) (1036329755285929917/100000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_mul hz2 hz36
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)
  have hz38 : RationalBound (259082432793195099/25000000000000) (1036329755285929917/100000000000000) z38 := by
    dsimp only [z38]
    change RationalBound _ _ ((1/5)*((3*(q^2+1/4)/s+((1/5)^2+9)*(3*s)+6*(3*q))/(6*(1/5)^2)))
    simp only [pow_two]
    convert hz37 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37] <;> ring_nf
  let z39 : ℝ := z10*z10
  have hz39 : RationalBound (4484395111/25000000000000) (8968790223/50000000000000) z39 := by
    dsimp only [z39]
    exact rationalBound_mul hz10 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z40 : ℝ := z2*z2
  have hz40 : RationalBound (1/25) (1/25) z40 := by
    dsimp only [z40]
    exact rationalBound_mul hz2 hz2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z41 : ℝ := z39+z40
  have hz41 : RationalBound (1004484395111/25000000000000) (2008968790223/50000000000000) z41 := by
    dsimp only [z41]
    exact rationalBound_add hz39 hz40 (by norm_num) (by norm_num)
  let z42 : ℝ := z5*z5
  have hz42 : RationalBound (883999999999583/100000000000000) (442000000000089/50000000000000) z42 := by
    dsimp only [z42]
    exact rationalBound_mul hz5 hz5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z43 : ℝ := 1/z42
  have hz43 : RationalBound (11312217194567/100000000000000) (707013574661/6250000000000) z43 := by
    dsimp only [z43]
    exact rationalBound_inv_pos hz42 (by norm_num) (by norm_num) (by norm_num)
  let z44 : ℝ := z41*z43
  have hz44 : RationalBound (454517825841/100000000000000) (454517825843/100000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_mul hz41 hz43
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z45 : ℝ := ‖qsiFastVector (1/5)‖^2
  have hz45 : RationalBound (454517825841/100000000000000) (454517825843/100000000000000) z45 := by
    dsimp only [z45]
    rw [qsiFastVector_norm_sq_rational]
    simp only [pow_two]
    convert hz44 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44] <;> ring_nf
  let z46 : ℝ := z10*z10
  have hz46 : RationalBound (4484395111/25000000000000) (8968790223/50000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_mul hz10 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := z46*z17
  have hz47 : RationalBound (25065771500283/100000000000000) (12532886020603/50000000000000) z47 := by
    dsimp only [z47]
    exact rationalBound_mul hz46 hz17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z48 : ℝ := z3*z10
  have hz48 : RationalBound (-26786250537/1000000000000) (-3348281317/125000000000) z48 := by
    dsimp only [z48]
    exact rationalBound_mul hz3 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z49 : ℝ := z48*z18
  have hz49 : RationalBound (17608515015601/20000000000000) (5502661444823/6250000000000) z49 := by
    dsimp only [z49]
    exact rationalBound_mul hz48 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z50 : ℝ := -z49
  have hz50 : RationalBound (-5502661444823/6250000000000) (-17608515015601/20000000000000) z50 := by
    dsimp only [z50]
    exact rationalBound_neg hz49 (by norm_num) (by norm_num)
  let z51 : ℝ := z47+z50
  have hz51 : RationalBound (-12595362323377/20000000000000) (-62976803036799/100000000000000) z51 := by
    dsimp only [z51]
    exact rationalBound_add hz47 hz50 (by norm_num) (by norm_num)
  let z52 : ℝ := z51+z24
  have hz52 : RationalBound (724787786079/5000000000000) (7247890039053/50000000000000) z52 := by
    dsimp only [z52]
    exact rationalBound_add hz51 hz24 (by norm_num) (by norm_num)
  let z53 : ℝ := z5*z5
  have hz53 : RationalBound (883999999999583/100000000000000) (442000000000089/50000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_mul hz5 hz5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z54 : ℝ := 1/z53
  have hz54 : RationalBound (11312217194567/100000000000000) (707013574661/6250000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_inv_pos hz53 (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := z52*z54
  have hz55 : RationalBound (1639791371219/100000000000000) (409948531621/25000000000000) z55 := by
    dsimp only [z55]
    exact rationalBound_mul hz52 hz54
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z56 : ℝ := qsiEigenDiffusion (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) 1 1
  have hz56 : RationalBound (1639791371219/100000000000000) (409948531621/25000000000000) z56 := by
    dsimp only [z56]
    rw [qsiEigenDiffusion_fast_entry]
    simp only [pow_two]
    convert hz55 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55] <;> ring_nf
  let z57 : ℝ := z4*z45
  have hz57 : RationalBound (1363553477523/100000000000000) (1363553477529/100000000000000) z57 := by
    dsimp only [z57]
    exact rationalBound_mul hz4 hz45
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z58 : ℝ := 1/z38
  have hz58 : RationalBound (9649438269/100000000000000) (4824719247/50000000000000) z58 := by
    dsimp only [z58]
    exact rationalBound_inv_pos hz38 (by norm_num) (by norm_num) (by norm_num)
  let z59 : ℝ := z57*z58
  have hz59 : RationalBound (131575251/100000000000000) (26315051/20000000000000) z59 := by
    dsimp only [z59]
    exact rationalBound_mul hz57 hz58
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z60 : ℝ := z2*z56
  have hz60 : RationalBound (327958274243/100000000000000) (327958825297/100000000000000) z60 := by
    dsimp only [z60]
    exact rationalBound_mul hz2 hz56
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z61 : ℝ := (-2)
  have hz61 : RationalBound (-2) (-2) z61 := by
    dsimp only [z61]
    constructor <;> norm_num
  let z62 : ℝ := z61*z16
  have hz62 : RationalBound (5973213749463/1000000000000) (746651718683/125000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_mul hz61 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z63 : ℝ := z62*z38
  have hz63 : RationalBound (6190218999218546421/100000000000000) (6190219143252579013/100000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_mul hz62 hz38
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z64 : ℝ := 1/z63
  have hz64 : RationalBound (1615451693/100000000000000) (403862933/25000000000000) z64 := by
    dsimp only [z64]
    exact rationalBound_inv_pos hz63 (by norm_num) (by norm_num) (by norm_num)
  let z65 : ℝ := z60*z64
  have hz65 : RationalBound (5298007/100000000000000) (5298017/100000000000000) z65 := by
    dsimp only [z65]
    exact rationalBound_mul hz60 hz64
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z66 : ℝ := z3*z16
  have hz66 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z66 := by
    dsimp only [z66]
    exact rationalBound_mul hz3 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z67 : ℝ := (1/10)
  have hz67 : RationalBound (1/10) (1/10) z67 := by
    dsimp only [z67]
    constructor <;> norm_num
  let z68 : ℝ := z66*z67
  have hz68 : RationalBound (-746651718683/1250000000000) (-5973213749463/10000000000000) z68 := by
    dsimp only [z68]
    exact rationalBound_mul hz66 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z69 : ℝ := Real.exp z68
  have hz69 : RationalBound (13757091683047/25000000000000) (27514183366097/50000000000000) z69 := by
    dsimp only [z69]
    exact rationalBound_exp hz68 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z70 : ℝ := z3*z16
  have hz70 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z70 := by
    dsimp only [z70]
    exact rationalBound_mul hz3 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z71 : ℝ := (3/10)
  have hz71 : RationalBound (3/10) (3/10) z71 := by
    dsimp only [z71]
    constructor <;> norm_num
  let z72 : ℝ := z70*z71
  have hz72 : RationalBound (-2239955156049/1250000000000) (-17919641248389/10000000000000) z72 := by
    dsimp only [z72]
    exact rationalBound_mul hz70 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z73 : ℝ := 1/z3
  have hz73 : RationalBound (1/2) (1/2) z73 := by
    dsimp only [z73]
    exact rationalBound_inv_pos hz3 (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := z72*z73
  have hz74 : RationalBound (-2239955156049/2500000000000) (-17919641248389/20000000000000) z74 := by
    dsimp only [z74]
    exact rationalBound_mul hz72 hz73
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z75 : ℝ := Real.exp z74
  have hz75 : RationalBound (40820651744947/100000000000000) (20410325872477/50000000000000) z75 := by
    dsimp only [z75]
    exact rationalBound_exp hz74 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z76 : ℝ := z75*z75
  have hz76 : RationalBound (8331628044411/50000000000000) (16663256088829/100000000000000) z76 := by
    dsimp only [z76]
    exact rationalBound_mul hz75 hz75
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z77 : ℝ := Real.exp z72
  have hz77 : RationalBound (8331628044411/50000000000000) (16663256088829/100000000000000) z77 := by
    dsimp only [z77]
    rw [exp_eq_half_square]
    convert hz76 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76] <;> ring_nf
  let z78 : ℝ := -z65
  have hz78 : RationalBound (-5298017/100000000000000) (-5298007/100000000000000) z78 := by
    dsimp only [z78]
    exact rationalBound_neg hz65 (by norm_num) (by norm_num)
  let z79 : ℝ := z59+z78
  have hz79 : RationalBound (63138617/50000000000000) (986541/781250000000) z79 := by
    dsimp only [z79]
    exact rationalBound_add hz59 hz78 (by norm_num) (by norm_num)
  let z80 : ℝ := z79*z69
  have hz80 : RationalBound (69488299/100000000000000) (17372077/25000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_mul hz79 hz69
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z81 : ℝ := z65+z80
  have hz81 : RationalBound (37393153/50000000000000) (2991453/4000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_add hz65 hz80 (by norm_num) (by norm_num)
  let z82 : ℝ := 20
  have hz82 : RationalBound 20 20 z82 := by
    dsimp only [z82]
    constructor <;> norm_num
  let z83 : ℝ := z82*z45
  have hz83 : RationalBound (454517825841/5000000000000) (454517825843/5000000000000) z83 := by
    dsimp only [z83]
    exact rationalBound_mul hz82 hz45
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z84 : ℝ := z83*z77
  have hz84 : RationalBound (189343673223/12500000000000) (23667959153/1562500000000) z84 := by
    dsimp only [z84]
    exact rationalBound_mul hz83 hz77
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z85 : ℝ := 1/z38
  have hz85 : RationalBound (9649438269/100000000000000) (4824719247/50000000000000) z85 := by
    dsimp only [z85]
    exact rationalBound_inv_pos hz38 (by norm_num) (by norm_num) (by norm_num)
  let z86 : ℝ := z84*z85
  have hz86 : RationalBound (73082403/50000000000000) (146164811/100000000000000) z86 := by
    dsimp only [z86]
    exact rationalBound_mul hz84 hz85
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z87 : ℝ := z2*z2
  have hz87 : RationalBound (1/25) (1/25) z87 := by
    dsimp only [z87]
    exact rationalBound_mul hz2 hz2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z88 : ℝ := z87*z17
  have hz88 : RationalBound (69869433/1250000) (139738869/2500000) z88 := by
    dsimp only [z88]
    exact rationalBound_mul hz87 hz17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z89 : ℝ := z24+z88
  have hz89 : RationalBound (1133405441467693/20000000000000) (1133405468622981/20000000000000) z89 := by
    dsimp only [z89]
    exact rationalBound_add hz24 hz88 (by norm_num) (by norm_num)
  let z90 : ℝ := z4*z18
  have hz90 : RationalBound (-98605719/1000000) (-9860571/100000) z90 := by
    dsimp only [z90]
    exact rationalBound_mul hz4 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z91 : ℝ := z89+z90
  have hz91 : RationalBound (-838708938532307/20000000000000) (-838708731377019/20000000000000) z91 := by
    dsimp only [z91]
    exact rationalBound_add hz89 hz90 (by norm_num) (by norm_num)
  let z92 : ℝ := z91*z91
  have hz92 : RationalBound (175858084022012153/100000000000000) (175858170893497281/100000000000000) z92 := by
    dsimp only [z92]
    exact rationalBound_mul hz91 hz91
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z93 : ℝ := z5*z5
  have hz93 : RationalBound (883999999999583/100000000000000) (442000000000089/50000000000000) z93 := by
    dsimp only [z93]
    exact rationalBound_mul hz5 hz5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z94 : ℝ := 1/z93
  have hz94 : RationalBound (11312217194567/100000000000000) (707013574661/6250000000000) z94 := by
    dsimp only [z94]
    exact rationalBound_inv_pos hz93 (by norm_num) (by norm_num) (by norm_num)
  let z95 : ℝ := z92*z94
  have hz95 : RationalBound (994672420938707/5000000000000) (9946729122940523/50000000000000) z95 := by
    dsimp only [z95]
    exact rationalBound_mul hz92 hz94
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z96 : ℝ := z3*z10
  have hz96 : RationalBound (-26786250537/1000000000000) (-3348281317/125000000000) z96 := by
    dsimp only [z96]
    exact rationalBound_mul hz3 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z97 : ℝ := z96*z67
  have hz97 : RationalBound (-26786250537/10000000000000) (-3348281317/1250000000000) z97 := by
    dsimp only [z97]
    exact rationalBound_mul hz96 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z98 : ℝ := Real.exp z97
  have hz98 : RationalBound (24933123981533/25000000000000) (99732495926143/100000000000000) z98 := by
    dsimp only [z98]
    exact rationalBound_exp hz97 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z99 : ℝ := 1
  have hz99 : RationalBound 1 1 z99 := by
    dsimp only [z99]
    constructor <;> norm_num
  let z100 : ℝ := -z98
  have hz100 : RationalBound (-99732495926143/100000000000000) (-24933123981533/25000000000000) z100 := by
    dsimp only [z100]
    exact rationalBound_neg hz98 (by norm_num) (by norm_num)
  let z101 : ℝ := z99+z100
  have hz101 : RationalBound (267504073857/100000000000000) (66876018467/25000000000000) z101 := by
    dsimp only [z101]
    exact rationalBound_add hz99 hz100 (by norm_num) (by norm_num)
  let z102 : ℝ := -z96
  have hz102 : RationalBound (3348281317/125000000000) (26786250537/1000000000000) z102 := by
    dsimp only [z102]
    exact rationalBound_neg hz96 (by norm_num) (by norm_num)
  let z103 : ℝ := 1/z102
  have hz103 : RationalBound (1866629296658549/50000000000000) (3733258593456471/100000000000000) z103 := by
    dsimp only [z103]
    exact rationalBound_inv_pos hz102 (by norm_num) (by norm_num) (by norm_num)
  let z104 : ℝ := z101*z103
  have hz104 : RationalBound (9986618824739/100000000000000) (2496654706381/25000000000000) z104 := by
    dsimp only [z104]
    exact rationalBound_mul hz101 hz103
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z105 : ℝ := z3*z16
  have hz105 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z105 := by
    dsimp only [z105]
    exact rationalBound_mul hz3 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z106 : ℝ := z105*z67
  have hz106 : RationalBound (-746651718683/1250000000000) (-5973213749463/10000000000000) z106 := by
    dsimp only [z106]
    exact rationalBound_mul hz105 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z107 : ℝ := Real.exp z106
  have hz107 : RationalBound (13757091683047/25000000000000) (27514183366097/50000000000000) z107 := by
    dsimp only [z107]
    exact rationalBound_exp hz106 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z108 : ℝ := -z107
  have hz108 : RationalBound (-27514183366097/50000000000000) (-13757091683047/25000000000000) z108 := by
    dsimp only [z108]
    exact rationalBound_neg hz107 (by norm_num) (by norm_num)
  let z109 : ℝ := z99+z108
  have hz109 : RationalBound (22485816633903/50000000000000) (11242908316953/25000000000000) z109 := by
    dsimp only [z109]
    exact rationalBound_add hz99 hz108 (by norm_num) (by norm_num)
  let z110 : ℝ := -z105
  have hz110 : RationalBound (5973213749463/1000000000000) (746651718683/125000000000) z110 := by
    dsimp only [z110]
    exact rationalBound_neg hz105 (by norm_num) (by norm_num)
  let z111 : ℝ := 1/z110
  have hz111 : RationalBound (3348281317037/20000000000000) (16741406585189/100000000000000) z111 := by
    dsimp only [z111]
    exact rationalBound_inv_pos hz110 (by norm_num) (by norm_num) (by norm_num)
  let z112 : ℝ := z109*z111
  have hz112 : RationalBound (7528883973361/100000000000000) (1505776794673/20000000000000) z112 := by
    dsimp only [z112]
    exact rationalBound_mul hz109 hz111
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z113 : ℝ := (-3)
  have hz113 : RationalBound (-3) (-3) z113 := by
    dsimp only [z113]
    constructor <;> norm_num
  let z114 : ℝ := z113*z67
  have hz114 : RationalBound (-3/10) (-3/10) z114 := by
    dsimp only [z114]
    exact rationalBound_mul hz113 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z115 : ℝ := Real.exp z114
  have hz115 : RationalBound (74081822068171/100000000000000) (18520455517043/25000000000000) z115 := by
    dsimp only [z115]
    exact rationalBound_exp hz114 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z116 : ℝ := -z115
  have hz116 : RationalBound (-18520455517043/25000000000000) (-74081822068171/100000000000000) z116 := by
    dsimp only [z116]
    exact rationalBound_neg hz115 (by norm_num) (by norm_num)
  let z117 : ℝ := z99+z116
  have hz117 : RationalBound (6479544482957/25000000000000) (25918177931829/100000000000000) z117 := by
    dsimp only [z117]
    exact rationalBound_add hz99 hz116 (by norm_num) (by norm_num)
  let z118 : ℝ := -z113
  have hz118 : RationalBound 3 3 z118 := by
    dsimp only [z118]
    exact rationalBound_neg hz113 (by norm_num) (by norm_num)
  let z119 : ℝ := 1/z118
  have hz119 : RationalBound (33333333333333/100000000000000) (16666666666667/50000000000000) z119 := by
    dsimp only [z119]
    exact rationalBound_inv_pos hz118 (by norm_num) (by norm_num) (by norm_num)
  let z120 : ℝ := z117*z119
  have hz120 : RationalBound (4319696321971/50000000000000) (1079924080493/12500000000000) z120 := by
    dsimp only [z120]
    exact rationalBound_mul hz117 hz119
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z121 : ℝ := (9/4)
  have hz121 : RationalBound (9/4) (9/4) z121 := by
    dsimp only [z121]
    constructor <;> norm_num
  let z122 : ℝ := z121*z104
  have hz122 : RationalBound (11234946177831/50000000000000) (22469892357429/100000000000000) z122 := by
    dsimp only [z122]
    exact rationalBound_mul hz121 hz104
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z123 : ℝ := z122*z112
  have hz123 : RationalBound (422933031099/25000000000000) (1691732124531/100000000000000) z123 := by
    dsimp only [z123]
    exact rationalBound_mul hz122 hz112
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z124 : ℝ := z104*z112
  have hz124 : RationalBound (46992559011/6250000000000) (187970236059/25000000000000) z124 := by
    dsimp only [z124]
    exact rationalBound_mul hz104 hz112
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z125 : ℝ := z120*z120
  have hz125 : RationalBound (746391052561/100000000000000) (746391052563/100000000000000) z125 := by
    dsimp only [z125]
    exact rationalBound_mul hz120 hz120
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z126 : ℝ := -z125
  have hz126 : RationalBound (-746391052563/100000000000000) (-746391052561/100000000000000) z126 := by
    dsimp only [z126]
    exact rationalBound_neg hz125 (by norm_num) (by norm_num)
  let z127 : ℝ := z124+z126
  have hz127 : RationalBound (5489891613/100000000000000) (219595667/4000000000000) z127 := by
    dsimp only [z127]
    exact rationalBound_add hz124 hz126 (by norm_num) (by norm_num)
  let z128 : ℝ := z95*z127
  have hz128 : RationalBound (546064378139/50000000000000) (1092129308111/100000000000000) z128 := by
    dsimp only [z128]
    exact rationalBound_mul hz95 hz127
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z129 : ℝ := z123+z128
  have hz129 : RationalBound (1391930440337/50000000000000) (1391930716321/50000000000000) z129 := by
    dsimp only [z129]
    exact rationalBound_add hz123 hz128 (by norm_num) (by norm_num)
  let z130 : ℝ := z113*z67
  have hz130 : RationalBound (-3/10) (-3/10) z130 := by
    dsimp only [z130]
    exact rationalBound_mul hz113 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z131 : ℝ := Real.exp z130
  have hz131 : RationalBound (74081822068171/100000000000000) (18520455517043/25000000000000) z131 := by
    dsimp only [z131]
    exact rationalBound_exp hz130 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z132 : ℝ := z99+z131
  have hz132 : RationalBound (174081822068171/100000000000000) (43520455517043/25000000000000) z132 := by
    dsimp only [z132]
    exact rationalBound_add hz99 hz131 (by norm_num) (by norm_num)
  let z133 : ℝ := z132*z132
  have hz133 : RationalBound (303044807745743/100000000000000) (303044807745747/100000000000000) z133 := by
    dsimp only [z133]
    exact rationalBound_mul hz132 hz132
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z134 : ℝ := 4
  have hz134 : RationalBound 4 4 z134 := by
    dsimp only [z134]
    constructor <;> norm_num
  let z135 : ℝ := z134*z129
  have hz135 : RationalBound (1391930440337/12500000000000) (1391930716321/12500000000000) z135 := by
    dsimp only [z135]
    exact rationalBound_mul hz134 hz129
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z136 : ℝ := -z135
  have hz136 : RationalBound (-1391930716321/12500000000000) (-1391930440337/12500000000000) z136 := by
    dsimp only [z136]
    exact rationalBound_neg hz135 (by norm_num) (by norm_num)
  let z137 : ℝ := z133+z136
  have hz137 : RationalBound (11676374480607/4000000000000) (291909364223051/100000000000000) z137 := by
    dsimp only [z137]
    exact rationalBound_add hz133 hz136 (by norm_num) (by norm_num)
  let z138 : ℝ := z3*z10
  have hz138 : RationalBound (-26786250537/1000000000000) (-3348281317/125000000000) z138 := by
    dsimp only [z138]
    exact rationalBound_mul hz3 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z139 : ℝ := z138*z71
  have hz139 : RationalBound (-80358751611/10000000000000) (-10044843951/1250000000000) z139 := by
    dsimp only [z139]
    exact rationalBound_mul hz138 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z140 : ℝ := Real.exp z139
  have hz140 : RationalBound (99199632617067/100000000000000) (49599816308549/50000000000000) z140 := by
    dsimp only [z140]
    exact rationalBound_exp hz139 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z141 : ℝ := -z140
  have hz141 : RationalBound (-49599816308549/50000000000000) (-99199632617067/100000000000000) z141 := by
    dsimp only [z141]
    exact rationalBound_neg hz140 (by norm_num) (by norm_num)
  let z142 : ℝ := z99+z141
  have hz142 : RationalBound (400183691451/50000000000000) (800367382933/100000000000000) z142 := by
    dsimp only [z142]
    exact rationalBound_add hz99 hz141 (by norm_num) (by norm_num)
  let z143 : ℝ := -z138
  have hz143 : RationalBound (3348281317/125000000000) (26786250537/1000000000000) z143 := by
    dsimp only [z143]
    exact rationalBound_neg hz138 (by norm_num) (by norm_num)
  let z144 : ℝ := 1/z143
  have hz144 : RationalBound (1866629296658549/50000000000000) (3733258593456471/100000000000000) z144 := by
    dsimp only [z144]
    exact rationalBound_inv_pos hz143 (by norm_num) (by norm_num) (by norm_num)
  let z145 : ℝ := z142*z144
  have hz145 : RationalBound (3734973012537/12500000000000) (29879784102569/100000000000000) z145 := by
    dsimp only [z145]
    exact rationalBound_mul hz142 hz144
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z146 : ℝ := z3*z16
  have hz146 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z146 := by
    dsimp only [z146]
    exact rationalBound_mul hz3 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z147 : ℝ := z146*z71
  have hz147 : RationalBound (-2239955156049/1250000000000) (-17919641248389/10000000000000) z147 := by
    dsimp only [z147]
    exact rationalBound_mul hz146 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z148 : ℝ := 1/z3
  have hz148 : RationalBound (1/2) (1/2) z148 := by
    dsimp only [z148]
    exact rationalBound_inv_pos hz3 (by norm_num) (by norm_num) (by norm_num)
  let z149 : ℝ := z147*z148
  have hz149 : RationalBound (-2239955156049/2500000000000) (-17919641248389/20000000000000) z149 := by
    dsimp only [z149]
    exact rationalBound_mul hz147 hz148
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z150 : ℝ := Real.exp z149
  have hz150 : RationalBound (40820651744947/100000000000000) (20410325872477/50000000000000) z150 := by
    dsimp only [z150]
    exact rationalBound_exp hz149 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z151 : ℝ := z150*z150
  have hz151 : RationalBound (8331628044411/50000000000000) (16663256088829/100000000000000) z151 := by
    dsimp only [z151]
    exact rationalBound_mul hz150 hz150
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z152 : ℝ := Real.exp z147
  have hz152 : RationalBound (8331628044411/50000000000000) (16663256088829/100000000000000) z152 := by
    dsimp only [z152]
    rw [exp_eq_half_square]
    convert hz151 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151] <;> ring_nf
  let z153 : ℝ := -z152
  have hz153 : RationalBound (-16663256088829/100000000000000) (-8331628044411/50000000000000) z153 := by
    dsimp only [z153]
    exact rationalBound_neg hz152 (by norm_num) (by norm_num)
  let z154 : ℝ := z99+z153
  have hz154 : RationalBound (83336743911171/100000000000000) (41668371955589/50000000000000) z154 := by
    dsimp only [z154]
    exact rationalBound_add hz99 hz153 (by norm_num) (by norm_num)
  let z155 : ℝ := -z146
  have hz155 : RationalBound (5973213749463/1000000000000) (746651718683/125000000000) z155 := by
    dsimp only [z155]
    exact rationalBound_neg hz146 (by norm_num) (by norm_num)
  let z156 : ℝ := 1/z155
  have hz156 : RationalBound (3348281317037/20000000000000) (16741406585189/100000000000000) z156 := by
    dsimp only [z156]
    exact rationalBound_inv_pos hz155 (by norm_num) (by norm_num) (by norm_num)
  let z157 : ℝ := z154*z156
  have hz157 : RationalBound (13951743133023/100000000000000) (13951743133029/100000000000000) z157 := by
    dsimp only [z157]
    exact rationalBound_mul hz154 hz156
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z158 : ℝ := z113*z71
  have hz158 : RationalBound (-9/10) (-9/10) z158 := by
    dsimp only [z158]
    exact rationalBound_mul hz113 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z159 : ℝ := Real.exp z158
  have hz159 : RationalBound (40656965974059/100000000000000) (2032848298703/5000000000000) z159 := by
    dsimp only [z159]
    exact rationalBound_exp hz158 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z160 : ℝ := -z159
  have hz160 : RationalBound (-2032848298703/5000000000000) (-40656965974059/100000000000000) z160 := by
    dsimp only [z160]
    exact rationalBound_neg hz159 (by norm_num) (by norm_num)
  let z161 : ℝ := z99+z160
  have hz161 : RationalBound (2967151701297/5000000000000) (59343034025941/100000000000000) z161 := by
    dsimp only [z161]
    exact rationalBound_add hz99 hz160 (by norm_num) (by norm_num)
  let z162 : ℝ := -z113
  have hz162 : RationalBound 3 3 z162 := by
    dsimp only [z162]
    exact rationalBound_neg hz113 (by norm_num) (by norm_num)
  let z163 : ℝ := 1/z162
  have hz163 : RationalBound (33333333333333/100000000000000) (16666666666667/50000000000000) z163 := by
    dsimp only [z163]
    exact rationalBound_inv_pos hz162 (by norm_num) (by norm_num) (by norm_num)
  let z164 : ℝ := z161*z163
  have hz164 : RationalBound (19781011341979/100000000000000) (19781011341981/100000000000000) z164 := by
    dsimp only [z164]
    exact rationalBound_mul hz161 hz163
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z165 : ℝ := z121*z145
  have hz165 : RationalBound (33614757112833/50000000000000) (67229514230781/100000000000000) z165 := by
    dsimp only [z165]
    exact rationalBound_mul hz121 hz145
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z166 : ℝ := z165*z157
  have hz166 : RationalBound (1172461141793/12500000000000) (4689844567531/50000000000000) z166 := by
    dsimp only [z166]
    exact rationalBound_mul hz165 hz157
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z167 : ℝ := z145*z157
  have hz167 : RationalBound (33350005811/800000000000) (833750145339/20000000000000) z167 := by
    dsimp only [z167]
    exact rationalBound_mul hz145 hz157
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z168 : ℝ := z164*z164
  have hz168 : RationalBound (782576819423/20000000000000) (978221024279/25000000000000) z168 := by
    dsimp only [z168]
    exact rationalBound_mul hz164 hz164
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z169 : ℝ := -z168
  have hz169 : RationalBound (-978221024279/25000000000000) (-782576819423/20000000000000) z169 := by
    dsimp only [z169]
    exact rationalBound_neg hz168 (by norm_num) (by norm_num)
  let z170 : ℝ := z167+z169
  have hz170 : RationalBound (255866629259/100000000000000) (12793331479/5000000000000) z170 := by
    dsimp only [z170]
    exact rationalBound_add hz167 hz169 (by norm_num) (by norm_num)
  let z171 : ℝ := z95*z170
  have hz171 : RationalBound (10180139182499/20000000000000) (50900721120641/100000000000000) z171 := by
    dsimp only [z171]
    exact rationalBound_mul hz95 hz170
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z172 : ℝ := z166+z171
  have hz172 : RationalBound (60280385046839/100000000000000) (60280410255703/100000000000000) z172 := by
    dsimp only [z172]
    exact rationalBound_add hz166 hz171 (by norm_num) (by norm_num)
  let z173 : ℝ := z113*z71
  have hz173 : RationalBound (-9/10) (-9/10) z173 := by
    dsimp only [z173]
    exact rationalBound_mul hz113 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z174 : ℝ := Real.exp z173
  have hz174 : RationalBound (40656965974059/100000000000000) (2032848298703/5000000000000) z174 := by
    dsimp only [z174]
    exact rationalBound_exp hz173 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z175 : ℝ := z99+z174
  have hz175 : RationalBound (140656965974059/100000000000000) (7032848298703/5000000000000) z175 := by
    dsimp only [z175]
    exact rationalBound_add hz99 hz174 (by norm_num) (by norm_num)
  let z176 : ℝ := z175*z175
  have hz176 : RationalBound (7913752830811/4000000000000) (197843820770279/100000000000000) z176 := by
    dsimp only [z176]
    exact rationalBound_mul hz175 hz175
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z177 : ℝ := z134*z172
  have hz177 : RationalBound (60280385046839/25000000000000) (60280410255703/25000000000000) z177 := by
    dsimp only [z177]
    exact rationalBound_mul hz134 hz172
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z178 : ℝ := -z177
  have hz178 : RationalBound (-60280410255703/25000000000000) (-60280385046839/25000000000000) z178 := by
    dsimp only [z178]
    exact rationalBound_neg hz177 (by norm_num) (by norm_num)
  let z179 : ℝ := z176+z178
  have hz179 : RationalBound (-43277820252537/100000000000000) (-43277719417077/100000000000000) z179 := by
    dsimp only [z179]
    exact rationalBound_add hz176 hz178 (by norm_num) (by norm_num)
  have hVpos : 0 < z38 := by linarith only [hz38.1]
  have hU : qsiActualSlowUpperSq (1/5) 1 (3*s) (3*q) (3*(q^2+1/4)/s)
      (qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)) (1/10) = z81 := by
    rw [qsiActualSlowUpperSq_eq hmu hlight hVpos.ne']
    norm_num only [show (2*(1:ℝ)+1)=3 by norm_num]
    dsimp only [slowUpperSq,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179]
    ring_nf
  have hW1 : qsiEBWitness (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) (1/10) = z137 := by
    unfold qsiEBWitness
    rw [qsiNoise_det_two_scalar hmu hlight]
    change (1+Real.exp (-3*(1/10)))^2 - 4*(Matrix.det (qsiBoundaryDiffusion s q)*
      qsiH (2*qsiLambdaSlow (1/5)) (1/10)*qsiH (2*qsiLambdaFast (1/5)) (1/10)+
      ((3*(q^2+1/4)/s+(1/5)^2*(3*s)+3*(3*q))^2/qsiGap (1/5)^2)*
      (qsiH (2*qsiLambdaSlow (1/5)) (1/10)*qsiH (2*qsiLambdaFast (1/5)) (1/10)-qsiH (-3) (1/10)^2)) = _
    rw [qsiBoundaryDiffusion_det hspos]
    simp only [qsiH_neg_form,pow_two]
    dsimp only [slowUpperSq,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179]
    ring_nf
  have hW3 : qsiEBWitness (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) (3/10) = z179 := by
    unfold qsiEBWitness
    rw [qsiNoise_det_two_scalar hmu hlight]
    change (1+Real.exp (-3*(3/10)))^2 - 4*(Matrix.det (qsiBoundaryDiffusion s q)*
      qsiH (2*qsiLambdaSlow (1/5)) (3/10)*qsiH (2*qsiLambdaFast (1/5)) (3/10)+
      ((3*(q^2+1/4)/s+(1/5)^2*(3*s)+3*(3*q))^2/qsiGap (1/5)^2)*
      (qsiH (2*qsiLambdaSlow (1/5)) (3/10)*qsiH (2*qsiLambdaFast (1/5)) (3/10)-qsiH (-3) (3/10)^2)) = _
    rw [qsiBoundaryDiffusion_det hspos]
    simp only [qsiH_neg_form,pow_two]
    dsimp only [slowUpperSq,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179]
    ring_nf
  refine ⟨hVpos, ?_, ?_, ?_, ?_, ?_⟩
  · have hbound : z65 ≤ z59 := by linarith only [hz65.2,hz59.1]
    convert hbound using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179] <;> ring_nf
  · rw [hU]
    linarith only [hz81.2]
  · rw [hW1]
    linarith only [hz137.1]
  · rw [hW3]
    linarith only [hz179.2]
  · have hbound : (7/5)*(1/1000000) ≤ z86 := by linarith only [hz86.1]
    convert hbound using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179] <;> ring_nf

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The four fixed-time analytic inequalities are no longer hypotheses here:
they follow from a finite rational certificate on the normalized (s,q) box.
Identifying the actual Hankel amplitudes with this box is NOT asserted. -/
theorem qsiBoundaryFixedTimeBounds (s q : ℝ)
    (hs : RationalBound (46579622/100000) (46579623/100000) s)
    (hq : RationalBound (-10956191/1000000) (-10956190/1000000) q) :
    QSIReviewFixedTimeBounds (3*s) (3*q) (3*(q^2+1/4)/s) := by
  have hspos : 0 < s := by linarith [hs.1]
  obtain ⟨hV,hdec,hU,hW1,hW3,hL⟩ := qsiBoundaryBenchmark_enclosures s q hs hq
  refine ⟨qsiBoundaryDiffusion_cp hspos q,?_,hU,hW1,hW3,?_⟩
  · convert hdec using 1 <;> norm_num [qsiSlowA,qsiSlowB]
  · convert hL using 1 <;> norm_num [qsiCoherentLowerSq]

/-- The previously conditional clock theorem is now supplied by the verified
finite box certificate, not by four independent assumed decimal bounds. -/
theorem qsiBoundaryBox_orderings (s q : ℝ)
    (hs : RationalBound (46579622/100000) (46579623/100000) s)
    (hq : RationalBound (-10956191/1000000) (-10956190/1000000) q) :
    ∃ T > 0, qsiEBWitness (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) T=0 ∧
      qsiSourceAccuracyTime (1/5) 1 (3*s) (3*q) (3*(q^2+1/4)/s)
        (qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)) 15 (1/1000) ≤
        ENNReal.ofReal (1/10 : ℝ) ∧ (1/10 : ℝ)<T ∧ T<(3/10 : ℝ) ∧
      ENNReal.ofReal (3/10 : ℝ) ≤
        qsiSourceAccuracyTime (1/5) 10 (3*s) (3*q) (3*(q^2+1/4)/s)
          (qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)) 15 (1/1000) :=
  qsi_review_fixed_time_orderings (qsiBoundaryFixedTimeBounds s q hs hq)

/-- Exact signed shell normalization plus the two amplitude enclosures feeds
the original source theorem. The hypotheses are precisely the remaining
special-function obligations, not a substitute Hankel model. -/
theorem qsiSignedShell_fixedTimeBounds {phi pi : ℂ}
    (hW : (star phi*pi).im=(-1/2:ℝ))
    (hs : RationalBound (46579622/100000) (46579623/100000) (Complex.normSq phi))
    (hq : RationalBound (-10956191/1000000) (-10956190/1000000) (star phi*pi).re) :
    QSIReviewFixedTimeBounds (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi) := by
  have h := qsiBoundaryFixedTimeBounds (Complex.normSq phi) (star phi*pi).re hs hq
  simpa only [qsiShellQQ,qsiShellQP,qsiShellPP,qsiShell_momentum_normSq hW,mul_div_assoc] using h

/-- Non-vacuity regression for the chart certificate. This rational chart
point is explicitly auxiliary; it is not labeled as the physical Hankel point. -/
theorem qsiBoundary_auxiliary_rational_instance :
    QSIReviewFixedTimeBounds (3*(93159245/200000)) (3*(-21912381/2000000))
      (3*((-21912381/2000000)^2+1/4)/(93159245/200000)) := by
  exact qsiBoundaryFixedTimeBounds _ _ (by constructor <;> norm_num) (by constructor <;> norm_num)

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- Actual canonical amplitudes of the manuscript at mu=1/5, sigma_c=1/10.
No free amplitude, Wronskian or interval hypothesis is supplied. -/
noncomputable def qsiBenchmarkPhi : ℂ := qsiHankelPhi (qsiHankelOrder (1/5)) (1/10)
noncomputable def qsiBenchmarkMomentum : ℂ := qsiHankelMomentum (qsiHankelOrder (1/5)) (1/10)

/-- The signed Wronskian is an analytic identity of canonical functions,
not a decimal equality or a squared normalization supplied by the caller. -/
theorem qsi_actual_hankel_signed_wronskian :
    (star qsiBenchmarkPhi*qsiBenchmarkMomentum).im=(-1/2:ℝ) :=
  qsiHankel_signed_normalization (by norm_num) qsiHankel_actual_benchmark_intervals.2.2

theorem qsi_actual_hankel_box :
    RationalBound (46579622/100000) (46579623/100000) (Complex.normSq qsiBenchmarkPhi) ∧
    RationalBound (-10956191/1000000) (-10956190/1000000)
      (star qsiBenchmarkPhi*qsiBenchmarkMomentum).re := by
  rw [qsiBenchmarkPhi,qsiBenchmarkMomentum,qsiHankelPhi_normSq,qsiHankel_product_re]
  exact ⟨qsiHankel_actual_benchmark_intervals.1,qsiHankel_actual_benchmark_intervals.2.1⟩

/-- The original diffusion, not an auxiliary rational point or nearby matrix,
inhabits the already verified fixed-time certificate. -/
theorem qsi_actual_hankel_fixed_time :
    QSIReviewFixedTimeBounds (qsiShellQQ qsiBenchmarkPhi)
      (qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum) (qsiShellPP qsiBenchmarkMomentum) :=
  qsiSignedShell_fixedTimeBounds qsi_actual_hankel_signed_wronskian
    qsi_actual_hankel_box.1 qsi_actual_hankel_box.2

/-- Direct identification with the boundary-preserving chart follows for
the very same canonical amplitudes. -/
theorem qsi_actual_hankel_diffusion_chart :
    qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum =
      qsiBoundaryDiffusion (qsiHankelS (qsiHankelOrder (1/5)) (1/10))
        (qsiHankelQ (qsiHankelOrder (1/5)) (1/10)) := by
  rw [qsiShellDiffusion_eq_boundary qsi_actual_hankel_signed_wronskian,
    qsiBenchmarkPhi,qsiBenchmarkMomentum,qsiHankelPhi_normSq,qsiHankel_product_re]

/-- The original Hankel benchmark gives both source clock orderings with no
numerical premise. T_G remains the Gaussian matrix threshold; its identification
with operator-level all-reference EB is a separate theorem obligation. -/
theorem qsi_actual_hankel_clock_orderings :
    let a := qsiShellQQ qsiBenchmarkPhi
    let b := qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum
    let c := qsiShellPP qsiBenchmarkMomentum
    let V := qsiStationaryFieldVariance (1/5) a b c
    ∃ T > 0, qsiEBWitness (1/5) a b c T=0 ∧
      qsiSourceAccuracyTime (1/5) 1 a b c V 15 (1/1000) ≤ ENNReal.ofReal (1/10:ℝ) ∧
      (1/10:ℝ)<T ∧ T<(3/10:ℝ) ∧
      ENNReal.ofReal (3/10:ℝ) ≤ qsiSourceAccuracyTime (1/5) 10 a b c V 15 (1/1000) :=
  qsi_review_fixed_time_orderings qsi_actual_hankel_fixed_time

/-- Microscopic CP for the original canonical Hankel benchmark. -/
theorem qsi_actual_hankel_microscopic_cp :
    (qsiInfinitesimalCP (qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum)).PosSemidef := by
  exact qsi_actual_hankel_fixed_time.microscopicCP

/-- The same actual source channel is physically completely positive at
every nonnegative time, not merely at the two certificate times. -/
theorem qsi_actual_hankel_finite_time_cp (N : ℝ) (hN : 0 ≤ N) :
    IsGaussianCP (qsiPatchGaussianData (1/5) N
      (qsiDiffusionMatrix (qsiShellQQ qsiBenchmarkPhi)
        (qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum) (qsiShellPP qsiBenchmarkMomentum))
      (qsiDiffusionMatrix_isSymm _ _ _)) :=
  qsiPatchGaussianData_cp _ N _ _ hN qsi_actual_hankel_microscopic_cp

end Mukanov


namespace Mukanov
open MeasureTheory Filter Topology Set
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable def qsiHankelPhysicalV (p : ℝ×ℝ) : ℝ :=
  qsiStationaryFieldVariance p.1 (qsiHankelChartA p) (qsiHankelChartB p) (qsiHankelChartC p)
noncomputable def qsiHankelPhysicalUpper (n N : ℝ) (p : ℝ×ℝ) : ℝ :=
  qsiActualSlowUpperSq p.1 n (qsiHankelChartA p) (qsiHankelChartB p) (qsiHankelChartC p)
    (qsiHankelPhysicalV p) N
noncomputable def qsiHankelPhysicalWitness (N : ℝ) (p : ℝ×ℝ) : ℝ :=
  qsiEBWitness p.1 (qsiHankelChartA p) (qsiHankelChartB p) (qsiHankelChartC p) N
noncomputable def qsiHankelPhysicalLower (n N : ℝ) (p : ℝ×ℝ) : ℝ :=
  qsiCoherentLowerSq p.1 n (qsiHankelPhysicalV p) N

lemma qsiHankelChart_cp {p : ℝ×ℝ} (hp : p ∈ QSIHankelPhysicalChart) :
    (qsiInfinitesimalCP (qsiDiffusionMatrix (qsiHankelChartA p) (qsiHankelChartB p) (qsiHankelChartC p))).PosSemidef := by
  exact qsiBoundaryDiffusion_cp
    (qsiHankelS_pos hp.2.1 (qsiHankel_local_sin_ne_zero hp.1.1 hp.1.2)) _

lemma qsiHankelPhysicalV_pos {p : ℝ×ℝ} (hp : p ∈ QSIHankelPhysicalChart) :
    0 < qsiHankelPhysicalV p :=
  qsiStationaryFieldVariance_pos hp.1.1 (by linarith [hp.1.2]) (qsiHankelChart_cp hp)

lemma qsiHankelPhysical_evaluations_continuousAt {p : ℝ×ℝ}
    (hp : p ∈ QSIHankelPhysicalChart) (n N : ℝ) :
    ContinuousAt (qsiHankelPhysicalUpper n N) p ∧
    ContinuousAt (qsiHankelPhysicalWitness N) p ∧
    ContinuousAt (qsiHankelPhysicalLower n N) p := by
  have h := qsiHankelChart_entries_continuousAt hp
  have hm := continuous_fst.continuousAt (x := p)
  have hl : p.1 < 3/2 := by linarith [hp.1.2]
  have hV := qsiHankelPhysicalV_pos hp
  exact ⟨qsiActualSlowUpperSq_continuousAt_parameters hm h.1 h.2.1 h.2.2 hp.1.1 hl hV n N,
    qsiEBWitness_continuousAt_parameters hm h.1 h.2.1 h.2.2 hp.1.1.ne' N,
    qsiCoherentLowerSq_continuousAt_parameters hm h.1 h.2.1 h.2.2 hp.1.1 hl hV n N⟩

/-- A region in the ORIGINAL physical parameter plane, not a ball of
independent diffusion entries. Strict fixed-time margins avoid assuming
continuity of an extended-real accuracy clock. -/
def QSIHankelOrderingRegion : Set (ℝ×ℝ) := {p | p ∈ QSIHankelPhysicalChart ∧
  qsiHankelPhysicalUpper 1 (1/10) p < (1/1000:ℝ)^2 ∧
  qsiHankelPhysicalUpper 1 15 p < (1/1000:ℝ)^2 ∧
  0 < qsiHankelPhysicalWitness (1/10) p ∧ qsiHankelPhysicalWitness (3/10) p < 0 ∧
  (1/1000:ℝ)^2 < qsiHankelPhysicalLower 10 (3/10) p}

theorem qsiHankelOrderingRegion_isOpen : IsOpen QSIHankelOrderingRegion := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hU1 := (qsiHankelPhysical_evaluations_continuousAt hp.1 1 (1/10)).1
  have hUM := (qsiHankelPhysical_evaluations_continuousAt hp.1 1 15).1
  have hW1 := (qsiHankelPhysical_evaluations_continuousAt hp.1 1 (1/10)).2.1
  have hW3 := (qsiHankelPhysical_evaluations_continuousAt hp.1 1 (3/10)).2.1
  have hL := (qsiHankelPhysical_evaluations_continuousAt hp.1 10 (3/10)).2.2
  filter_upwards [qsiHankelPhysicalChart_isOpen.mem_nhds hp.1,
    hU1.eventually (gt_mem_nhds hp.2.1),hUM.eventually (gt_mem_nhds hp.2.2.1),
    hW1.eventually (lt_mem_nhds hp.2.2.2.1),hW3.eventually (gt_mem_nhds hp.2.2.2.2.1),
    hL.eventually (lt_mem_nhds hp.2.2.2.2.2)] with q hq h1 h2 h3 h4 h5
  exact ⟨hq,h1,h2,h3,h4,h5⟩

lemma qsiActualSlowUpperSq_antitone_of_decreasing {mu n a b c V : ℝ}
    (hm : 0 < mu) (hl : mu < 3/2) (hV : 0 < V)
    (hd : qsiSlowB mu a b c V ≤ qsiSlowA mu n V) :
    Antitone (fun N => qsiActualSlowUpperSq mu n a b c V N) := by
  intro s t hst
  dsimp only
  rw [qsiActualSlowUpperSq_eq hm hl hV.ne',qsiActualSlowUpperSq_eq hm hl hV.ne']
  have he : Real.exp (2*qsiLambdaFast mu*t) ≤ Real.exp (2*qsiLambdaFast mu*s) := by
    apply Real.exp_le_exp.mpr
    nlinarith [qsi_lambdaFast_neg hm hl]
  have h := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hd)
  change qsiSlowB mu a b c V+(qsiSlowA mu n V-qsiSlowB mu a b c V)*Real.exp (2*qsiLambdaFast mu*t) ≤
    qsiSlowB mu a b c V+(qsiSlowA mu n V-qsiSlowB mu a b c V)*Real.exp (2*qsiLambdaFast mu*s)
  linarith only [h]

lemma qsiHankelChart_benchmark_coefficients :
    qsiHankelChartA (1/5,1/10)=qsiShellQQ qsiBenchmarkPhi ∧
    qsiHankelChartB (1/5,1/10)=qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum ∧
    qsiHankelChartC (1/5,1/10)=qsiShellPP qsiBenchmarkMomentum := by
  have hp : ((1/5,1/10):ℝ×ℝ) ∈ QSIHankelPhysicalChart := by
    constructor <;> constructor <;> norm_num
  simpa [qsiShellQQ,qsiShellQP,qsiShellPP,qsiBenchmarkPhi,qsiBenchmarkMomentum] using
    qsiHankelChart_original_entries hp

end Mukanov

namespace Mukanov
open MeasureTheory Filter Topology Set
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem qsiHankelOrderingRegion_contains_benchmark :
    ((1/5,1/10):ℝ×ℝ) ∈ QSIHankelOrderingRegion := by
  have hp : ((1/5,1/10):ℝ×ℝ) ∈ QSIHankelPhysicalChart := by
    constructor <;> constructor <;> norm_num
  have hm : (0:ℝ) < 1/5 := by norm_num
  have hl : (1/5:ℝ) < 3/2 := by norm_num
  have h := qsi_actual_hankel_fixed_time
  have hV := qsiStationaryFieldVariance_pos hm hl h.microscopicCP
  have hdec := qsiActualSlowUpperSq_antitone_of_decreasing hm hl hV h.decreasing
  have hM := hdec (show (1/10:ℝ) ≤ 15 by norm_num)
  refine ⟨hp,?_⟩
  unfold qsiHankelPhysicalUpper qsiHankelPhysicalWitness qsiHankelPhysicalLower qsiHankelPhysicalV
  rw [qsiHankelChart_benchmark_coefficients.1,qsiHankelChart_benchmark_coefficients.2.1,
    qsiHankelChart_benchmark_coefficients.2.2]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h.forwardUpper]
  · linarith only [h.forwardUpper,hM]
  · linarith only [h.forwardWitness]
  · linarith only [h.reverseWitness]
  · linarith only [h.reverseLower]

/-- Both orders hold on an open region in the ORIGINAL physical variables.
The proof uses strict fixed-time margins and not continuity of N_acc itself. -/
theorem qsiHankel_region_clock_orderings {p : ℝ×ℝ} (hp : p ∈ QSIHankelOrderingRegion) :
    let a := qsiHankelChartA p
    let b := qsiHankelChartB p
    let c := qsiHankelChartC p
    let V := qsiHankelPhysicalV p
    ∃ T > 0, qsiEBWitness p.1 a b c T=0 ∧
      qsiSourceAccuracyTime p.1 1 a b c V 15 (1/1000) ≤ ENNReal.ofReal (1/10:ℝ) ∧
      (1/10:ℝ)<T ∧ T<(3/10:ℝ) ∧
      ENNReal.ofReal (3/10:ℝ) ≤ qsiSourceAccuracyTime p.1 10 a b c V 15 (1/1000) := by
  have hm := hp.1.1.1
  have hl : p.1 < 3/2 := by linarith [hp.1.1.2]
  have hCP := qsiHankelChart_cp hp.1
  have hV := qsiHankelPhysicalV_pos hp.1
  have ha := (qsi_stationary_accuracy_from_endpoints hm hl (by norm_num)
    (by constructor <;> norm_num) (by norm_num) hCP hp.2.1.le hp.2.2.1.le).2
  obtain ⟨T,hT,hz⟩ := qsi_gaussian_threshold_crossing hm hl hCP
  refine ⟨T,hT,hz,ha,?_,?_,?_⟩
  · exact (qsiEBWitness_pos_iff_before hCP hT hz (by norm_num)).mp hp.2.2.2.1
  · exact (qsiEBWitness_neg_iff_after hCP hT hz (by norm_num)).mp hp.2.2.2.2.1
  · exact qsi_source_accuracy_lower_from_coherent hm hl (by norm_num) (by norm_num)
      (by norm_num) hV (by norm_num) (qsiHankelChartA p) (qsiHankelChartB p) (qsiHankelChartC p)
      (qsi_diffusion_real_posSemidef hCP) hp.2.2.2.2.2

/-- Source-facing predicate uses the canonical field and momentum amplitudes,
not free s,q variables or an independent diffusion chart. -/
def QSIOriginalHankelClockOrderings (p : ℝ×ℝ) : Prop :=
  let phi := qsiHankelPhi (qsiHankelOrder p.1) p.2
  let mom := qsiHankelMomentum (qsiHankelOrder p.1) p.2
  let a := 3*Complex.normSq phi
  let b := 3*(star phi*mom).re
  let c := 3*Complex.normSq mom
  let V := qsiStationaryFieldVariance p.1 a b c
  ∃ T > 0, qsiEBWitness p.1 a b c T=0 ∧
    qsiSourceAccuracyTime p.1 1 a b c V 15 (1/1000) ≤ ENNReal.ofReal (1/10:ℝ) ∧
    (1/10:ℝ)<T ∧ T<(3/10:ℝ) ∧
    ENNReal.ofReal (3/10:ℝ) ≤ qsiSourceAccuracyTime p.1 10 a b c V 15 (1/1000)

theorem qsiHankel_region_original_clock_orderings {p : ℝ×ℝ}
    (hp : p ∈ QSIHankelOrderingRegion) : QSIOriginalHankelClockOrderings p := by
  have h := qsiHankel_region_clock_orderings hp
  have he := qsiHankelChart_original_entries hp.1
  unfold qsiHankelPhysicalV at h
  rw [he.1,he.2.1,he.2.2] at h
  exact h

/-- Nonempty open physical parameter region containing the actual certified
Hankel benchmark. The matrix zero is not relabeled operator-level EB. -/
theorem qsi_actual_hankel_open_ordering_region :
    ∃ U : Set (ℝ×ℝ), IsOpen U ∧ ((1/5,1/10):ℝ×ℝ) ∈ U ∧
      U ⊆ QSIHankelPhysicalChart ∧ ∀ p ∈ U, QSIOriginalHankelClockOrderings p := by
  exact ⟨QSIHankelOrderingRegion,qsiHankelOrderingRegion_isOpen,
    qsiHankelOrderingRegion_contains_benchmark,(fun _ hp => hp.1),
    (fun _ hp => qsiHankel_region_original_clock_orderings hp)⟩

end Mukanov


/-! Independent source-facing contracts for the actual canonical Hankel input.
No arbitrary amplitudes, interval assumptions, unproved Wronskians or diffusion
commutation assumptions are provided to these final statements. The canonical
noninteger Hankel chart is explicit and is not an integer-order extension.
-/
namespace Mukanov.PaperSpecV20
open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The original formula, with its exact phase and momentum convention. -/
def ActualHankelNormalization : Prop :=
  let nu := qsiHankelOrder (1/5)
  let phase := (((Real.sqrt Real.pi/2 : ℝ) : ℂ)*
    Complex.exp (((Real.pi*(2*nu+1)/4 : ℝ) : ℂ)*Complex.I))
  let phi := phase*qsiHankel1Noninteger nu (1/10)
  let mom := -(phase*((1/10:ℂ)*qsiHankel1Noninteger (nu-1) (1/10)+
    ((3/2-nu:ℝ):ℂ)*qsiHankel1Noninteger nu (1/10)))
  (star phi*mom).im=(-1/2:ℝ)

theorem actualHankelNormalization_checked : ActualHankelNormalization := by
  simpa only [ActualHankelNormalization,qsiBenchmarkPhi,qsiBenchmarkMomentum,
    qsiHankelPhi,qsiHankelMomentum,qsiHankelPhase,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat] using qsi_actual_hankel_signed_wronskian

/-- Neither box membership nor the four downstream bounds are hypotheses. -/
def ActualHankelInputIntervals : Prop :=
  RationalBound (46579622/100000) (46579623/100000)
    (Complex.normSq (qsiHankelPhi (qsiHankelOrder (1/5)) (1/10))) ∧
  RationalBound (-10956191/1000000) (-10956190/1000000)
    (star (qsiHankelPhi (qsiHankelOrder (1/5)) (1/10))*
      qsiHankelMomentum (qsiHankelOrder (1/5)) (1/10)).re

theorem actualHankelInputIntervals_checked : ActualHankelInputIntervals := qsi_actual_hankel_box

def ActualHankelFixedTime : Prop :=
  QSIReviewFixedTimeBounds (qsiShellQQ (qsiHankelPhi (qsiHankelOrder (1/5)) (1/10)))
    (qsiShellQP (qsiHankelPhi (qsiHankelOrder (1/5)) (1/10))
      (qsiHankelMomentum (qsiHankelOrder (1/5)) (1/10)))
    (qsiShellPP (qsiHankelMomentum (qsiHankelOrder (1/5)) (1/10)))

theorem actualHankelFixedTime_checked : ActualHankelFixedTime := qsi_actual_hankel_fixed_time

/-- Original canonical amplitudes, physical normalization and both source
ENNReal clocks at the original manuscript benchmark. -/
def ActualBenchmarkOrders : Prop := QSIOriginalHankelClockOrderings ((1/5,1/10):ℝ×ℝ)

theorem actualBenchmarkOrders_checked : ActualBenchmarkOrders :=
  qsiHankel_region_original_clock_orderings qsiHankelOrderingRegion_contains_benchmark

/-- An open set in the manuscript's (mu,sigma_c) plane, not in a substitute
normalized-diffusion chart. No continuity of N_acc is assumed. -/
def ActualPhysicalOpenOrders : Prop :=
  ∃ U : Set (ℝ×ℝ), IsOpen U ∧ ((1/5,1/10):ℝ×ℝ) ∈ U ∧
    U ⊆ QSIHankelPhysicalChart ∧ ∀ p ∈ U, QSIOriginalHankelClockOrderings p

theorem actualPhysicalOpenOrders_checked : ActualPhysicalOpenOrders :=
  qsi_actual_hankel_open_ordering_region

/-- The same actual kernel integral appears on the left. The source scalar
variance, sqrt(mu) factor and B^-1*(exp(N B)-I)*D*c order appear on the right. -/
def ActualCrossResolvent : Prop := ∀ (mu a b c N : ℝ),
  0 < mu → mu < 3/2 → 0 ≤ N → ∀ p : QSIProtocol3,
  let rate := qsiProtocolRate mu p
  let row := qsiProtocolNoiseRow mu p
  let D := qsiDiffusionMatrix a b c
  let B := qsiDrift mu+rate • (1:Mat2)
  qsiProtocolNoiseError mu p D N = mu*qsiNoise mu N D 0 0+
    (∑ i, ∑ j, row i*D i j*row j)*((Real.exp (2*rate*N)-1)/(2*rate))-
    2*(Real.sqrt mu*((B⁻¹*(NormedSpace.exp (N • B)-1)*D).mulVec row) 0)

theorem actualCrossResolvent_checked : ActualCrossResolvent := by
  intro mu a b c N hm hl hN p
  exact qsiProtocolNoiseError_resolvent hm hl p (qsiDiffusionMatrix a b c)
    (qsiDiffusionMatrix_isSymm a b c) N

/-- Resolvent invertibility is derived, not supplied by the specification. -/
def PhysicalResolventInvertible : Prop := ∀ (mu : ℝ), 0 < mu → mu < 3/2 →
  ∀ p : QSIProtocol3, IsUnit (qsiDrift mu+qsiProtocolRate mu p • (1:Mat2))

theorem physicalResolventInvertible_checked : PhysicalResolventInvertible := by
  intro mu hm hl p
  exact qsiProtocolShiftedDrift_invertible hm hl p

end Mukanov.PaperSpecV20

#eval IO.println "AXIOM_AUDIT_BEGIN"
#print axioms Mukanov.PaperSpecV20.actualHankelNormalization_checked
#print axioms Mukanov.PaperSpecV20.actualHankelInputIntervals_checked
#print axioms Mukanov.PaperSpecV20.actualHankelFixedTime_checked
#print axioms Mukanov.PaperSpecV20.actualBenchmarkOrders_checked
#print axioms Mukanov.PaperSpecV20.actualPhysicalOpenOrders_checked
#print axioms Mukanov.PaperSpecV20.actualCrossResolvent_checked
#print axioms Mukanov.PaperSpecV20.physicalResolventInvertible_checked
#print axioms Mukanov.real0F1Term_hasSum
#print axioms Mukanov.real0F1Term_zero
#print axioms Mukanov.real0F1Term_succ
#print axioms Mukanov.real0F1Term_tail_ratio
#print axioms Mukanov.real0F1_truncation
#print axioms Mukanov.real0F1_wronskian_invariant
#print axioms Mukanov.qsiBesselJ_cross_order
#print axioms Mukanov.qsiBessel_cross_wronskian
#print axioms Mukanov.qsiProtocolRate_neg
#print axioms Mukanov.qsiProtocolShiftedDrift_invertible
#print axioms Mukanov.qsiShiftedDrift_slow_det
#print axioms Mukanov.qsiProtocolCrossIntegral_resolvent
#print axioms Mukanov.qsiProtocolScalarVariance_integral
#print axioms Mukanov.qsiExactNoiseIntegral
#print axioms Mukanov.qsiProtocolNoiseError_resolvent
#print axioms Mukanov.qsiShiftedDrift_det
#print axioms Mukanov.qsiShiftedDrift_det_pos
#print axioms Mukanov.qsiShiftedDrift_isUnit
#print axioms Mukanov.qsiShiftedDrift_inv
#print axioms Mukanov.matrixExp_integral_resolvent
#print axioms Mukanov.qsiShiftedDrift_exp
#print axioms Mukanov.qsiCrossNoiseIntegral_resolvent
#print axioms Mukanov.gammaExpPolynomial_error
#print axioms Mukanov.gamma_rpow_integral
#print axioms Mukanov.gammaFiniteApprox_integral
#print axioms Mukanov.gamma_linear_exp_tail
#print axioms Mukanov.gamma_weighted_polynomial_error
#print axioms Mukanov.gamma_tail_bound
#print axioms Mukanov.gamma_finite_enclosure
#print axioms Mukanov.gamma_exp_one_lower
#print axioms Mukanov.gamma_exp_minus32_upper
#print axioms Mukanov.gamma_benchmark_truncation
#print axioms Mukanov.qsiHankel_actual_benchmark_intervals
#print axioms Mukanov.qsiHankelBenchmark_constants
#print axioms Mukanov.qsiBesselNegNu_bound
#print axioms Mukanov.qsiBesselNu_bound
#print axioms Mukanov.qsiBesselNuMinusOne_bound
#print axioms Mukanov.qsiBesselOneMinusNu_bound
#print axioms Mukanov.rationalBound_div_shift_pos
#print axioms Mukanov.rationalBound_div_shift_neg
#print axioms Mukanov.gammaPartial_zero
#print axioms Mukanov.gammaPartial_succ
#print axioms Mukanov.gammaFiniteApprox_partial
#print axioms Mukanov.besselPartial_zero
#print axioms Mukanov.besselPartial_succ
#print axioms Mukanov.real0F1Term_initial_Gamma
#print axioms Mukanov.real_Gamma_reciprocal_recurrence
#print axioms Mukanov.real_reciprocal_Gamma_continuous
#print axioms Mukanov.real0F1Term_joint_continuous
#print axioms Mukanov.real0F1_zero_add_tail
#print axioms Mukanov.real0F1_joint_continuousAt
#print axioms Mukanov.qsiBesselJ_joint_continuousAt
#print axioms Mukanov.qsiBesselY_joint_continuousAt
#print axioms Mukanov.qsiHankelSQ_joint_continuousAt
#print axioms Mukanov.qsiGammaPartialNu32
#print axioms Mukanov.qsiGammaPartialNu64
#print axioms Mukanov.qsiGammaPartialNu96
#print axioms Mukanov.qsiGammaPartialNu128
#print axioms Mukanov.qsiGammaNu_bound
#print axioms Mukanov.qsiGammaPartialTwoMinusNu32
#print axioms Mukanov.qsiGammaPartialTwoMinusNu64
#print axioms Mukanov.qsiGammaPartialTwoMinusNu96
#print axioms Mukanov.qsiGammaPartialTwoMinusNu128
#print axioms Mukanov.qsiGammaTwoMinusNu_bound
#print axioms Mukanov.qsiHankelPhase_normSq
#print axioms Mukanov.qsiHankelPhi_normSq
#print axioms Mukanov.qsiHankel_product
#print axioms Mukanov.qsiHankel_product_re
#print axioms Mukanov.qsiHankel_signed_normalization
#print axioms Mukanov.qsiHankelOrder_benchmark
#print axioms Mukanov.qsiHankelChart_cp
#print axioms Mukanov.qsiHankelPhysicalV_pos
#print axioms Mukanov.qsiHankelPhysical_evaluations_continuousAt
#print axioms Mukanov.qsiHankelOrderingRegion_isOpen
#print axioms Mukanov.qsiActualSlowUpperSq_antitone_of_decreasing
#print axioms Mukanov.qsiHankelChart_benchmark_coefficients
#print axioms Mukanov.qsiHankelOrderingRegion_contains_benchmark
#print axioms Mukanov.qsiHankel_region_clock_orderings
#print axioms Mukanov.qsiHankel_region_original_clock_orderings
#print axioms Mukanov.qsi_actual_hankel_open_ordering_region
#print axioms Mukanov.qsiHankelPhysicalChart_isOpen
#print axioms Mukanov.qsiHankelOrder_local_bounds
#print axioms Mukanov.qsiHankel_local_sin_ne_zero
#print axioms Mukanov.qsiHankelOrder_continuous
#print axioms Mukanov.qsiHankelSQ_physical_continuousAt
#print axioms Mukanov.qsiHankelS_pos
#print axioms Mukanov.qsiHankelMomentum_normSq
#print axioms Mukanov.qsiHankelChart_original_entries
#print axioms Mukanov.qsiHankelChart_entries_continuousAt
#print axioms Mukanov.qsi_actual_hankel_signed_wronskian
#print axioms Mukanov.qsi_actual_hankel_box
#print axioms Mukanov.qsi_actual_hankel_fixed_time
#print axioms Mukanov.qsi_actual_hankel_diffusion_chart
#print axioms Mukanov.qsi_actual_hankel_clock_orderings
#print axioms Mukanov.qsi_actual_hankel_microscopic_cp
#print axioms Mukanov.qsi_actual_hankel_finite_time_cp
#print axioms Mukanov.rationalBound_inv_neg
#print axioms Mukanov.rationalBound_widen
#print axioms Mukanov.rationalBound_of_error
#print axioms Mukanov.rationalBound_log_ratio
#print axioms Mukanov.log_thirtytwo
#print axioms Mukanov.log_twenty
#print axioms Mukanov.positive_rpow_exp
#print axioms Mukanov.trigTaylor7_error
#print axioms Mukanov.sin_order_shift
#print axioms Mukanov.cos_order_shift
#print axioms Mukanov.one_twentieth_rpow
#print axioms Mukanov.trigTaylor7_error_of_le
#print axioms Mukanov.gamma0F1_series_coeff
#print axioms Mukanov.gamma0F1_series_apply
#print axioms Mukanov.gamma0F1_radius
#print axioms Mukanov.gamma0F1_hasSum
#print axioms Mukanov.gamma0F1_zero
#print axioms Mukanov.gamma0F1Coeff_deriv
#print axioms Mukanov.gamma0F1_hasDerivAt
#print axioms Mukanov.gamma0F1Coeff_recurrence
#print axioms Mukanov.gamma0F1_contiguous
#print axioms Mukanov.gamma0F1Coeff_ofReal
#print axioms Mukanov.real0F1_hasSum
#print axioms Mukanov.real0F1_ofReal
#print axioms Mukanov.real0F1_zero
#print axioms Mukanov.real0F1_hasDerivAt
#print axioms Mukanov.real0F1_contiguous
#print axioms Mukanov.qsiStationaryCovariance_continuousAt_parameters
#print axioms Mukanov.qsiStationaryFieldVariance_continuousAt_parameters
#print axioms Mukanov.qsiXMatrix_continuousAt_parameter
#print axioms Mukanov.qsiNoise_continuousAt_parameters
#print axioms Mukanov.qsiEBWitness_continuousAt_parameters
#print axioms Mukanov.qsiSlowCoefficients_continuousAt_parameters
#print axioms Mukanov.qsiActualSlowUpperSq_continuousAt_parameters
#print axioms Mukanov.qsiCoherentLowerSq_continuousAt_parameters
#eval IO.println "AXIOM_AUDIT_END"

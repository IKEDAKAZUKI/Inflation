import Mukanov.QSI.CausalKernel
import Mukanov.QSI.FiniteObservation
import Mukanov.QSI.SlowResponse

namespace Mukanov
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

/-- Exactly the three reductions in the manuscript. -/
inductive QSIProtocol3 where
  | leading | matched | slow
  deriving DecidableEq, Repr

noncomputable def qsiProtocolRate (mu : ℝ) : QSIProtocol3 → ℝ
  | .leading => -mu^2/3
  | .matched => qsiLambdaSlow mu
  | .slow => qsiLambdaSlow mu

noncomputable def qsiProtocolInitialRow (mu : ℝ) : QSIProtocol3 → Quad → ℝ
  | .leading => ![1,0]
  | .matched => qsiSlowRow mu
  | .slow => qsiSlowRow mu

noncomputable def qsiProtocolNoiseRow (mu : ℝ) : QSIProtocol3 → Quad → ℝ
  | .leading => ![Real.sqrt mu,0]
  | .matched => ![Real.sqrt mu,0]
  | .slow => fun a => Real.sqrt mu*qsiEigenPInv mu 0 a

noncomputable def qsiProtocolResponse (mu : ℝ) (p : QSIProtocol3) (t : ℝ) : Quad → ℝ :=
  fun a => Real.exp (t*qsiProtocolRate mu p)*qsiProtocolInitialRow mu p a

noncomputable def qsiExactLagKernel (mu t : ℝ) : Quad → ℝ :=
  fun a => Real.sqrt mu*qsiXMatrix mu t 0 a
noncomputable def qsiReducedLagKernel (mu : ℝ) (p : QSIProtocol3) (t : ℝ) : Quad → ℝ :=
  fun a => Real.exp (t*qsiProtocolRate mu p)*qsiProtocolNoiseRow mu p a

lemma qsiExactLagKernel_continuous (mu : ℝ) : Continuous (qsiExactLagKernel mu) := by
  have h := qsiXMatrix_continuous mu
  unfold qsiExactLagKernel
  fun_prop

lemma qsiReducedLagKernel_continuous (mu : ℝ) (p : QSIProtocol3) :
    Continuous (qsiReducedLagKernel mu p) := by unfold qsiReducedLagKernel; fun_prop

@[simp] theorem qsiProtocolResponse_slow (mu t : ℝ) :
    qsiProtocolResponse mu .slow t=qsiSlowResponseRow mu t := rfl

/-- Equal initial slow projections do not imply equal noise reductions. -/
@[simp] theorem qsiProtocolResponse_matched (mu t : ℝ) :
    qsiProtocolResponse mu .matched t=qsiSlowResponseRow mu t := rfl

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

noncomputable def qsiFiniteResponse (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ) :
    Matrix (ComparisonIndex ι) Quad ℝ :=
  fun i a => if i.2=0 then qsiExactResponseRow mu (times i.1) a
    else qsiProtocolResponse mu p (times i.1) a

noncomputable def qsiFiniteLagKernel (mu : ℝ) (p : QSIProtocol3) :
    ComparisonIndex ι → ℝ → Quad → ℝ :=
  fun i t a => if i.2=0 then qsiExactLagKernel mu t a else qsiReducedLagKernel mu p t a

lemma qsiFiniteLagKernel_continuous (mu : ℝ) (p : QSIProtocol3) (i : ComparisonIndex ι) :
    Continuous (qsiFiniteLagKernel mu p i) := by
  unfold qsiFiniteLagKernel
  by_cases h : i.2=0
  · simp only [h,if_true]
    exact qsiExactLagKernel_continuous mu
  · simp only [h,if_false]
    exact qsiReducedLagKernel_continuous mu p

noncomputable def qsiFiniteNoise (mu : ℝ) (p : QSIProtocol3) (D : Mat2)
    (times : ι → ℝ) (T : ℝ) : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ :=
  causalNoiseCovariance D (qsiFiniteLagKernel mu p) (fun i => times i.1) T

noncomputable def qsiFiniteFieldLaw (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    (T : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) (side : Quad) :
    Measure (EuclideanSpace ℝ ι) :=
  finiteObservationLaw (qsiFiniteResponse mu p times) d C (qsiFiniteNoise mu p D times T) side

/-- The source synchronous noise difference for each of the three protocols. -/
noncomputable def qsiProtocolNoiseError (mu : ℝ) (p : QSIProtocol3) (D : Mat2) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, ∑ a, ∑ b,
    (qsiExactLagKernel mu s a-qsiReducedLagKernel mu p s a)*D a b*
      (qsiExactLagKernel mu s b-qsiReducedLagKernel mu p s b)

lemma qsiFiniteNoise_posSemidef (mu : ℝ) (p : QSIProtocol3) {D : Mat2}
    (hD : D.PosSemidef) (times : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (qsiFiniteNoise mu p D times T).PosSemidef := causalNoiseCovariance_posSemidef hD _ _ hT

/-- The actual finite shared-noise law has the source per-observation noise
cost. The causal cutoff was proved integrable, rather than called continuous. -/
theorem qsiFiniteNoise_cost (mu : ℝ) (p : QSIProtocol3) (D : Mat2)
    (times : ι → ℝ) {T : ℝ} (ht : ∀ i, times i ∈ Icc 0 T) :
    comparisonNoiseCost (qsiFiniteNoise mu p D times T) =
      ∑ i, qsiProtocolNoiseError mu p D (times i) := by
  unfold comparisonNoiseCost
  apply Finset.sum_congr rfl
  intro i _
  have hobs : ∀ j : ComparisonIndex ι, times j.1 ∈ Icc 0 T := fun j => ht j.1
  have he (a b : Quad) := causalNoiseCovariance_entry D (qsiFiniteLagKernel mu p)
    (qsiFiniteLagKernel_continuous mu p) (fun j : ComparisonIndex ι => times j.1) hobs (i,a) (i,b)
  simp only [min_self] at he
  change causalNoiseCovariance D (qsiFiniteLagKernel mu p) (fun j => times j.1) T (i,0) (i,0)+
    causalNoiseCovariance D (qsiFiniteLagKernel mu p) (fun j => times j.1) T (i,1) (i,1)-
    causalNoiseCovariance D (qsiFiniteLagKernel mu p) (fun j => times j.1) T (i,0) (i,1)-
    causalNoiseCovariance D (qsiFiniteLagKernel mu p) (fun j => times j.1) T (i,1) (i,0)=_
  rw [he 0 0,he 1 1,he 0 1,he 1 0]
  let F := fun a b : Quad => causalGramEntry D (qsiFiniteLagKernel mu p)
    (fun j : ComparisonIndex ι => times j.1) (i,a) (i,b)
  have hi (a b : Quad) : IntervalIntegrable (F a b) volume 0 (times i) :=
    (causalGramEntry_continuous D _ (qsiFiniteLagKernel_continuous mu p) _ _ _).intervalIntegrable _ _
  change (∫ s in (0:ℝ)..times i, F 0 0 s)+(∫ s in (0:ℝ)..times i, F 1 1 s)-
    (∫ s in (0:ℝ)..times i, F 0 1 s)-(∫ s in (0:ℝ)..times i, F 1 0 s)=_
  rw [← intervalIntegral.integral_add (hi 0 0) (hi 1 1),
    ← intervalIntegral.integral_sub ((hi 0 0).add (hi 1 1)) (hi 0 1),
    ← intervalIntegral.integral_sub (((hi 0 0).add (hi 1 1)).sub (hi 0 1)) (hi 1 0)]
  have heq : (∫ s in (0:ℝ)..times i, (F 0 0 s+F 1 1 s-F 0 1 s)-F 1 0 s)=
      ∫ s in (0:ℝ)..times i, ∑ a, ∑ b,
        (qsiExactLagKernel mu (times i-s) a-qsiReducedLagKernel mu p (times i-s) a)*D a b*
          (qsiExactLagKernel mu (times i-s) b-qsiReducedLagKernel mu p (times i-s) b) := by
    apply intervalIntegral.integral_congr
    intro s _
    simp [F,causalGramEntry,qsiFiniteLagKernel,Fin.sum_univ_two]
    ring
  rw [heq]
  let G := fun r : ℝ => ∑ a, ∑ b,
    (qsiExactLagKernel mu r a-qsiReducedLagKernel mu p r a)*D a b*
      (qsiExactLagKernel mu r b-qsiReducedLagKernel mu p r b)
  have hr := intervalIntegral.integral_comp_sub_left G (times i) (a := 0) (b := times i)
  simpa only [sub_self,sub_zero,G,qsiProtocolNoiseError] using hr

/-- Finite-J source certificate for leading, matched and slow protocols,
with the spectral norm before the separate row/Frobenius relaxation. -/
theorem qsi_finite_protocol_transport (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {T n : ℝ} (ht : ∀ i, times i ∈ Icc 0 T)
    {d : EuclideanSpace ℝ Quad} {C D : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : D.PosSemidef) :
    (wasserstein2Sq (qsiFiniteFieldLaw mu p times T d C D 0)
      (qsiFiniteFieldLaw mu p times T d C D 1)).toReal ≤
      (2*n+1)*‖observationMatrixCLM (comparisonResponse (qsiFiniteResponse mu p times))‖^2+
        ∑ i, qsiProtocolNoiseError mu p D (times i) := by
  have hT : 0 ≤ T := (ht (Classical.arbitrary ι)).1.trans (ht (Classical.arbitrary ι)).2
  have h := finiteObservation_transport_upper (qsiFiniteResponse mu p times) hin
    (qsiFiniteNoise_posSemidef mu p hD times hT)
  rw [qsiFiniteNoise_cost mu p D times ht] at h
  exact h

/-- The weaker row-norm bound is valid for all protocols but is not declared
equal to their operator norm. -/
theorem qsi_finite_protocol_row_bound (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {T n : ℝ} (ht : ∀ i, times i ∈ Icc 0 T) (hn : 0 ≤ n)
    {d : EuclideanSpace ℝ Quad} {C D : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : D.PosSemidef) :
    (wasserstein2Sq (qsiFiniteFieldLaw mu p times T d C D 0)
      (qsiFiniteFieldLaw mu p times T d C D 1)).toReal ≤
      (2*n+1)*(∑ i, ‖(WithLp.toLp 2 (comparisonResponse (qsiFiniteResponse mu p times) i) :
        EuclideanSpace ℝ Quad)‖^2)+∑ i, qsiProtocolNoiseError mu p D (times i) := by
  have hT : 0 ≤ T := (ht (Classical.arbitrary ι)).1.trans (ht (Classical.arbitrary ι)).2
  have h := finiteObservation_transport_row_upper (qsiFiniteResponse mu p times) hn hin
    (qsiFiniteNoise_posSemidef mu p hD times hT)
  rw [qsiFiniteNoise_cost mu p D times ht] at h
  exact h

end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

def comparisonFamilySelect (sel : κ → ι) : ComparisonIndex κ → ComparisonIndex ι :=
  fun j => (sel j.1,j.2)

/-- All finite observation families use the same source noise, including
coordinate deletion, reordering and repetition. -/
theorem qsiFiniteNoise_select (mu : ℝ) (p : QSIProtocol3) (D : Mat2)
    (times : ι → ℝ) (T : ℝ) (sel : κ → ι) :
    (qsiFiniteNoise mu p D times T).submatrix (comparisonFamilySelect sel) (comparisonFamilySelect sel) =
      qsiFiniteNoise mu p D (times ∘ sel) T := by
  unfold qsiFiniteNoise
  rw [causalNoiseCovariance_select D _ (qsiFiniteLagKernel_continuous mu p)]
  rfl

lemma qsiFiniteResponse_select (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ) (sel : κ → ι) :
    (qsiFiniteResponse mu p times).submatrix (comparisonFamilySelect sel) id=
      qsiFiniteResponse mu p (times ∘ sel) := rfl

theorem qsiFiniteCovariance_select (mu : ℝ) (p : QSIProtocol3) (C D : Mat2)
    (times : ι → ℝ) (T : ℝ) (sel : κ → ι) :
    (comparisonCovariance (qsiFiniteResponse mu p times) C (qsiFiniteNoise mu p D times T)).submatrix
      (comparisonFamilySelect sel) (comparisonFamilySelect sel) =
    comparisonCovariance (qsiFiniteResponse mu p (times ∘ sel)) C
      (qsiFiniteNoise mu p D (times ∘ sel) T) := by
  unfold comparisonCovariance
  simp only [Matrix.submatrix_add,Pi.add_apply]
  rw [covariance_congruence_submatrix,qsiFiniteResponse_select,qsiFiniteNoise_select]

/-- Consistency is equality of the actual finite-dimensional probability
laws, not just a covariance statement. Selectors need not be injective. -/
theorem qsiFiniteFieldLaw_select (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (d : EuclideanSpace ℝ Quad) {C D : Mat2}
    (hC : C.PosSemidef) (hD : D.PosSemidef) (side : Quad) (sel : κ → ι) :
    (qsiFiniteFieldLaw mu p times T d C D side).map (gaussianSelectCLM sel) =
      qsiFiniteFieldLaw mu p (times ∘ sel) T d C D side := by
  have hp := comparisonCovariance_posSemidef (qsiFiniteResponse mu p times) hC
    (qsiFiniteNoise_posSemidef mu p hD times hT)
  unfold qsiFiniteFieldLaw finiteObservationLaw
  rw [multivariateGaussian_map_select _ (hp.submatrix (comparisonSelect side))]
  congr 1
  have h := qsiFiniteCovariance_select mu p C D times T sel
  exact congrArg (fun A : Matrix (ComparisonIndex κ) (ComparisonIndex κ) ℝ =>
    A.submatrix (comparisonSelect side) (comparisonSelect side)) h

/-- Extending the integration horizon beyond all observations does not
change their joint law's noise covariance. -/
theorem qsiFiniteNoise_horizon (mu : ℝ) (p : QSIProtocol3) (D : Mat2) (times : ι → ℝ)
    {T U : ℝ} (hT : ∀ i, times i ∈ Icc 0 T) (hU : ∀ i, times i ∈ Icc 0 U) :
    qsiFiniteNoise mu p D times T=qsiFiniteNoise mu p D times U := by
  ext i j
  exact (causalNoiseCovariance_entry D _ (qsiFiniteLagKernel_continuous mu p)
    (fun k : ComparisonIndex ι => times k.1) (fun k => hT k.1) i j).trans
    (causalNoiseCovariance_entry D _ (qsiFiniteLagKernel_continuous mu p)
      (fun k : ComparisonIndex ι => times k.1) (fun k => hU k.1) i j).symm

theorem qsiFiniteFieldLaw_horizon (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {T U : ℝ} (hT : ∀ i, times i ∈ Icc 0 T) (hU : ∀ i, times i ∈ Icc 0 U)
    (d : EuclideanSpace ℝ Quad) (C D : Mat2) (side : Quad) :
    qsiFiniteFieldLaw mu p times T d C D side=qsiFiniteFieldLaw mu p times U d C D side := by
  unfold qsiFiniteFieldLaw
  rw [qsiFiniteNoise_horizon mu p D times hT hU]

lemma qsiProtocolNoiseDifference_slow (mu t : ℝ) (a : Quad) :
    qsiExactLagKernel mu t a-qsiReducedLagKernel mu .slow t a=qsiNoiseDifferenceRow mu t a := by
  simp [qsiExactLagKernel,qsiReducedLagKernel,qsiProtocolRate,qsiProtocolNoiseRow,
    qsiNoiseDifferenceRow]
  ring

/-- The new finite-time family specializes to the already proved physical
slow noise error, rather than introducing a second inconsistent model. -/
theorem qsiProtocolNoiseError_slow (mu a b c t : ℝ) :
    qsiProtocolNoiseError mu .slow (qsiDiffusionMatrix a b c) t=qsiSynchronousNoiseError mu a b c t := by
  unfold qsiProtocolNoiseError qsiSynchronousNoiseError
  simp only [qsiProtocolNoiseDifference_slow]

theorem qsiFiniteResponse_slow (mu : ℝ) (times : ι → ℝ) :
    comparisonResponse (qsiFiniteResponse mu .slow times)=qsiSlowErrorStack mu times := by
  ext i a
  simp [comparisonResponse,qsiFiniteResponse,qsiSlowErrorStack]

/-- Exact equality of spectral norm and sum of squared row norms is asserted
only after using the actual slow rank-one response and its maximizing probe. -/
theorem qsiSlowErrorStack_opNorm_sq {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) (times : ι → ℝ) :
    ‖observationMatrixCLM (qsiSlowErrorStack mu times)‖^2 =
      ∑ i, ‖(WithLp.toLp 2 (qsiSlowErrorStack mu times i) : EuclideanSpace ℝ Quad)‖^2 := by
  apply le_antisymm (observationMatrixCLM_le_row_sum _)
  let d := qsiCoherentVector mu (1/2)
  have hd : ‖d‖=1 := by simpa [d] using qsiCoherentVector_norm hmu hl (n := (1/2))
  have h := observationMatrixCLM_sq_le (qsiSlowErrorStack mu times) d
  rw [hd,one_pow,mul_one] at h
  have he : ‖observationMatrixCLM (qsiSlowErrorStack mu times) d‖^2=
      ∑ i, ‖(WithLp.toLp 2 (qsiSlowErrorStack mu times i) : EuclideanSpace ℝ Quad)‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,observationMatrixCLM_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hc := qsi_coherent_mean_difference_sq hmu hl (by norm_num : (0:ℝ) ≤ 1/2) (times i)
    have hr := qsiSlowResponse_norm_sq hmu hl (times i)
    change (∑ a, qsiSlowErrorStack mu times i a*d a)^2=∑ a, qsiSlowErrorStack mu times i a^2
    have hm : (∑ a, qsiSlowErrorStack mu times i a*d a)=
        qsiExactFieldMean mu (times i) d-qsiSlowFieldMean mu (times i) d := by
      simp [qsiSlowErrorStack,qsiExactFieldMean,qsiSlowFieldMean,Finset.sum_sub_distrib,sub_mul]
    rw [hm]
    simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs] at hr
    change (∑ a, qsiSlowErrorStack mu times i a^2)=_ at hr
    rw [hr]
    simpa [d,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,Fin.sum_univ_two] using hc
  rwa [he] at h

end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def qsiFiniteJointLaw (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    (T : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) :=
  finiteObservationJointLaw (qsiFiniteResponse mu p times) d C (qsiFiniteNoise mu p D times T)

theorem qsiFiniteJointLaw_marginal (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (d : EuclideanSpace ℝ Quad) {C D : Mat2}
    (hC : C.PosSemidef) (hD : D.PosSemidef) (side : Quad) :
    (qsiFiniteJointLaw mu p times T d C D).map (gaussianSelectCLM (comparisonSelect side)) =
      qsiFiniteFieldLaw mu p times T d C D side :=
  finiteObservationJointLaw_marginal _ d hC (qsiFiniteNoise_posSemidef mu p hD times hT) side

end Mukanov

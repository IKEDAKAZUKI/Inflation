import Mukanov.QSI.FiniteProtocols
import Mukanov.QSI.StochasticAccuracy

namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

noncomputable def qsiProtocolUpperSq (mu n V : ℝ) (p : QSIProtocol3) (D : Mat2) (t : ℝ) : ℝ :=
  ((2*n+1)*‖(WithLp.toLp 2 (qsiExactResponseRow mu t-qsiProtocolResponse mu p t) :
    EuclideanSpace ℝ Quad)‖^2+qsiProtocolNoiseError mu p D t)/V
noncomputable def qsiProtocolUpper (mu n V : ℝ) (p : QSIProtocol3) (D : Mat2) (t : ℝ) : ℝ :=
  Real.sqrt (qsiProtocolUpperSq mu n V p D t)

lemma qsiProtocolNoiseError_nonneg (mu : ℝ) (p : QSIProtocol3) {D : Mat2}
    (hD : D.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ qsiProtocolNoiseError mu p D t := by
  unfold qsiProtocolNoiseError
  rw [intervalIntegral.integral_of_le ht]
  apply integral_nonneg
  intro s
  have h := hD.dotProduct_mulVec_nonneg (fun a => qsiExactLagKernel mu s a-qsiReducedLagKernel mu p s a)
  simpa [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc,mul_add] using h

lemma qsiProtocolUpperSq_nonneg (mu : ℝ) (p : QSIProtocol3) {n V t : ℝ}
    (hn : 0 ≤ n) (hV : 0 < V) (ht : 0 ≤ t) {D : Mat2} (hD : D.PosSemidef) :
    0 ≤ qsiProtocolUpperSq mu n V p D t := by
  unfold qsiProtocolUpperSq
  exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (qsiProtocolNoiseError_nonneg mu p hD ht)) hV.le

lemma qsiProtocolNoiseError_continuous (mu : ℝ) (p : QSIProtocol3) (D : Mat2) :
    Continuous (qsiProtocolNoiseError mu p D) := by
  have he := qsiExactLagKernel_continuous mu
  have hr := qsiReducedLagKernel_continuous mu p
  have hc : Continuous (fun s => ∑ a, ∑ b,
      (qsiExactLagKernel mu s a-qsiReducedLagKernel mu p s a)*D a b*
        (qsiExactLagKernel mu s b-qsiReducedLagKernel mu p s b)) := by fun_prop
  exact (intervalIntegral.differentiable_integral_of_continuous hc (a := 0)).continuous

lemma qsiProtocolUpper_continuous (mu n V : ℝ) (p : QSIProtocol3) (D : Mat2) :
    Continuous (qsiProtocolUpper mu n V p D) := by
  have hx := qsiXMatrix_continuous mu
  have hi := qsiProtocolNoiseError_continuous mu p D
  unfold qsiProtocolUpper qsiProtocolUpperSq qsiExactResponseRow qsiProtocolResponse
  fun_prop

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The source numerator is recovered from the actual finite-family row
bound for every one of the three protocols. -/
theorem qsi_finite_protocol_sum_upper (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {T n V : ℝ} (ht : ∀ i, times i ∈ Icc 0 T) (hn : 0 ≤ n) (hV : 0 < V)
    {d : EuclideanSpace ℝ Quad} {C D : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : D.PosSemidef) :
    (wasserstein2Sq (qsiFiniteFieldLaw mu p times T d C D 0)
      (qsiFiniteFieldLaw mu p times T d C D 1)).toReal ≤
      ∑ i, V*(qsiProtocolUpper mu n V p D (times i))^2 := by
  have h := qsi_finite_protocol_row_bound mu p times ht hn hin hD
  have he : (2*n+1)*(∑ i, ‖(WithLp.toLp 2 (comparisonResponse (qsiFiniteResponse mu p times) i) :
      EuclideanSpace ℝ Quad)‖^2)+∑ i, qsiProtocolNoiseError mu p D (times i) =
      ∑ i, V*(qsiProtocolUpper mu n V p D (times i))^2 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold qsiProtocolUpper
    rw [Real.sq_sqrt (qsiProtocolUpperSq_nonneg mu p hn hV (ht i).1 hD)]
    have hr : comparisonResponse (qsiFiniteResponse mu p times) i=
        qsiExactResponseRow mu (times i)-qsiProtocolResponse mu p (times i) := by
      ext a
      simp [comparisonResponse,qsiFiniteResponse]
    rw [hr]
    unfold qsiProtocolUpperSq
    field_simp
  rwa [he] at h

/-- The paper's unnormalized sqrt(J) continuous-window bound. It concerns
finite-dimensional laws only and makes no claim of path-space convergence. -/
theorem qsi_finite_protocol_window_bound (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {N M n V : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M) (ht : ∀ i, times i ∈ Icc N M)
    (hn : 0 ≤ n) (hV : 0 < V) {d : EuclideanSpace ℝ Quad} {C D : Mat2}
    (hin : QSIInputAdmissible n d C) (hD : D.PosSemidef) :
    Real.sqrt ((wasserstein2Sq (qsiFiniteFieldLaw mu p times M d C D 0)
      (qsiFiniteFieldLaw mu p times M d C D 1)).toReal) ≤
      Real.sqrt ((Fintype.card ι : ℝ)*V)*sSup (qsiProtocolUpper mu n V p D '' Icc N M) := by
  let K := sSup (qsiProtocolUpper mu n V p D '' Icc N M)
  have hb : BddAbove (qsiProtocolUpper mu n V p D '' Icc N M) :=
    isCompact_Icc.bddAbove_image (qsiProtocolUpper_continuous mu n V p D).continuousOn
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans
    (le_csSup hb ⟨N,⟨le_rfl,hNM⟩,rfl⟩)
  have hi (i : ι) : qsiProtocolUpper mu n V p D (times i) ≤ K := le_csSup hb ⟨times i,ht i,rfl⟩
  have hsq (i : ι) : (qsiProtocolUpper mu n V p D (times i))^2 ≤ K^2 := by
    have hp : 0 ≤ qsiProtocolUpper mu n V p D (times i) := Real.sqrt_nonneg _
    nlinarith [hi i]
  have hs := qsi_finite_protocol_sum_upper mu p times
    (fun i => ⟨hN.trans (ht i).1,(ht i).2⟩) hn hV hin hD
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hsq i) hV.le)
  have hm' : (∑ i, V*(qsiProtocolUpper mu n V p D (times i))^2) ≤ (Fintype.card ι : ℝ)*V*K^2 := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc] using hm
  have h := Real.sqrt_le_sqrt (hs.trans hm')
  rw [Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card ι : ℝ)*V),Real.sqrt_sq hK] at h
  exact h

end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The finite-time source bound uses the same derived physical stationary
normalization as the original one/two-time accuracy theorem. -/
theorem qsi_finite_stationary_window_bound {mu a b c : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (p : QSIProtocol3) (times : ι → ℝ) {N M n : ℝ}
    (hN : 0 ≤ N) (hNM : N ≤ M) (ht : ∀ i, times i ∈ Icc N M) (hn : 0 ≤ n)
    {d : EuclideanSpace ℝ Quad} {C : Mat2} (hin : QSIInputAdmissible n d C) :
    Real.sqrt ((wasserstein2Sq (qsiFiniteFieldLaw mu p times M d C (qsiDiffusionMatrix a b c) 0)
      (qsiFiniteFieldLaw mu p times M d C (qsiDiffusionMatrix a b c) 1)).toReal) ≤
      Real.sqrt ((Fintype.card ι : ℝ)*qsiStationaryFieldVariance mu a b c)*
        sSup (qsiProtocolUpper mu n (qsiStationaryFieldVariance mu a b c) p
          (qsiDiffusionMatrix a b c) '' Icc N M) :=
  qsi_finite_protocol_window_bound mu p times hN hNM ht hn
    (qsiStationaryFieldVariance_pos hmu hl hCP) hin (qsi_diffusion_real_posSemidef hCP)

end Mukanov

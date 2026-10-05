import Mukanov.Bosonic.CoherentPointwise
import Mukanov.Bosonic.BochnerSeries
import Mukanov.Bosonic.IsometryChannels

/-! Continuous plane-indexed Kraus frames on the original Fock Hilbert spaces.
Square-integrability and normalization are explicit analytic obligations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal

structure PlaneFrame (ι μ : Type*) where
  op : (ℝ × ℝ) → FockSpace ι →L[ℂ] FockSpace μ
  continuous_op : Continuous op
  memLp : ∀ x, MemLp (fun p => op p x) 2 (volume : Measure (ℝ × ℝ))
  normalized : ∀ x, (∫ p : ℝ × ℝ, ‖op p x‖^2) = ‖x‖^2

/-- Integrability of the dominating product before any trace-class integration. -/
lemma plane_frame_product_integrable {ι μ : Type*} (A : PlaneFrame ι μ)
    (x y : FockSpace ι) : Integrable (fun p : ℝ × ℝ => ‖A.op p x‖*‖A.op p y‖) := by
  exact memLp_one_iff_integrable.mp ((A.memLp y).norm.mul (A.memLp x).norm)

/-- Cauchy-Schwarz has the exact original Hilbert norms as its budget. -/
theorem plane_frame_product_bound {ι μ : Type*} (A : PlaneFrame ι μ)
    (x y : FockSpace ι) :
    (∫ p : ℝ × ℝ, ‖A.op p x‖*‖A.op p y‖) ≤ ‖x‖*‖y‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq
    (by rw [Real.holderConjugate_iff]; norm_num : (2:ℝ).HolderConjugate 2)
    (by simpa using A.memLp x) (by simpa using A.memLp y)
  simp only [Real.rpow_two,A.normalized] at h
  have hs (z : FockSpace ι) : (‖z‖^2)^((1:ℝ)/2)=‖z‖ := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg z)]
  simpa only [hs] using h

/-- A coherent-frame coefficient satisfies exact Parseval in ordinary integrals. -/
theorem coherent_coefficient_square_integral (x : FockSpace ℕ) :
    (∫ p : ℝ × ℝ, ‖coherentCoefficient p x‖^2)=‖x‖^2 := by
  have hg := coherentAnalysisIsometry.inner_map_map x x
  change inner ℂ (coherentAnalysis x) (coherentAnalysis x)=inner ℂ x x at hg
  rw [MeasureTheory.L2.inner_def] at hg
  have hr := congrArg Complex.re hg
  change Complex.reCLM (∫ p : ℝ × ℝ, inner ℂ (coherentAnalysis x p) (coherentAnalysis x p)) = _ at hr
  rw [← Complex.reCLM.integral_comp_comm
    (MeasureTheory.L2.integrable_inner (coherentAnalysis x) (coherentAnalysis x))] at hr
  calc
    _ = ∫ p : ℝ × ℝ, (inner ℂ (coherentAnalysis x p) (coherentAnalysis x p)).re := by
      apply integral_congr_ae
      filter_upwards [coherent_analysis_pointwise x] with p hp
      rw [hp]
      simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
    _ = _ := by simpa [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow] using hr

/-- Rank-one Kraus operator of a normalized outcome preparation. -/
def coherentKraus (out : (ℝ × ℝ) → FockSpace ℕ) (p : ℝ × ℝ) : FockOperator ℕ :=
  (Real.sqrt Real.pi : ℂ)⁻¹ • rankOne ℂ (out p) (normalizedCoherent (planeAmplitude p))

lemma coherent_kraus_apply (out : (ℝ × ℝ) → FockSpace ℕ) (p : ℝ × ℝ) (x : FockSpace ℕ) :
    coherentKraus out p x = coherentCoefficient p x • out p := by
  simp only [coherentKraus,coherentCoefficient,smul_apply,rankOne_apply,smul_smul]
  rfl

lemma coherent_kraus_continuous (out : (ℝ × ℝ) → FockSpace ℕ) (hout : Continuous out) :
    Continuous (coherentKraus out) := by
  have h : Continuous (fun p : ℝ × ℝ =>
      FockTraceClass.rankOneOp (out p) (normalizedCoherent (planeAmplitude p))) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact FockTraceClass.rankOneOp_tendsto _ _ _ _ (hout.tendsto p)
      ((normalized_coherent_continuous.comp plane_amplitude_continuous).tendsto p)
  exact (FockTraceClass.toOperator.continuous.comp h).const_smul ((Real.sqrt Real.pi : ℂ)⁻¹)

/-- Actual normalized coherent measurement, followed by any continuous unit-vector preparation. -/
def coherentPlaneFrame (out : (ℝ × ℝ) → FockSpace ℕ) (hout : Continuous out)
    (hn : ∀ p, ‖out p‖=1) : PlaneFrame ℕ ℕ where
  op := coherentKraus out
  continuous_op := coherent_kraus_continuous out hout
  memLp := by
    intro x
    apply (coherent_coefficient_memLp x).of_le_mul
      (((coherent_kraus_continuous out hout).clm_apply continuous_const).aestronglyMeasurable) (c:=1)
    filter_upwards [] with p
    simp [coherent_kraus_apply,norm_smul,hn]
  normalized := by
    intro x
    simpa only [coherent_kraus_apply,norm_smul,hn,mul_one] using coherent_coefficient_square_integral x

end Mukanov.Bosonic

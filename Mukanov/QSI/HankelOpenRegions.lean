import Mukanov.QSI.HankelSourceCertificate
import Mukanov.QSI.HankelPhysicalParameters
import Mukanov.QSI.SourceParameterContinuity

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

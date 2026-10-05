import Mukanov.Bosonic.FrameAnalysis
import Mukanov.Bosonic.BochnerSeries

/-! Trace-norm integrability of the actual continuous Kraus sandwich.
A nuclear representation supplies a countable support for each input, even
when its underlying Fock index type is uncountable. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

lemma plane_frame_rank_one_continuous {ι μ : Type*} (A : PlaneFrame ι μ)
    (x y : FockSpace ι) :
    Continuous (fun p : ℝ × ℝ => rankOneOp (A.op p x) (A.op p y)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact rankOneOp_tendsto _ _ _ _
    ((A.continuous_op.clm_apply continuous_const).tendsto p)
    ((A.continuous_op.clm_apply continuous_const).tendsto p)

lemma plane_frame_rank_one_integrable {ι μ : Type*} (A : PlaneFrame ι μ)
    (x y : FockSpace ι) :
    Integrable (fun p : ℝ × ℝ => rankOneOp (A.op p x) (A.op p y)) := by
  apply (plane_frame_product_integrable A x y).mono'
    (plane_frame_rank_one_continuous A x y).aestronglyMeasurable
  filter_upwards [] with p
  simp only [rankOneOp_norm,le_refl]

/-- The input itself determines a countable nuclear support with its exact norm budget. -/
theorem trace_class_countable_nuclear_series {ι : Type*} (T : FockTraceClass ι) :
    ∃ S : Set ι, S.Countable ∧ ∃ u v : S → FockSpace ι,
      Summable (fun i => ‖u i‖*‖v i‖) ∧
      (∑' i, ‖u i‖*‖v i‖) ≤ ‖T‖ ∧
      HasSum (fun i => rankOneOp (u i) (v i)) T := by
  classical
  obtain ⟨u,v,hs,hb,ht⟩ := fock_trace_class_nuclear_series T
  let S := Function.support (fun i => ‖u i‖*‖v i‖)
  refine ⟨S,hs.countable_support,fun i => u i.val,fun i => v i.val,hs.subtype S,?_,?_⟩
  · simpa only [S,tsum_subtype_support] using hb
  · apply (hasSum_subtype_iff_of_support_subset (s:=S) ?_).mpr ht
    intro i hi
    change ‖u i‖*‖v i‖ ≠ 0
    intro hz
    have hzero : rankOneOp (u i) (v i)=0 := norm_eq_zero.mp (by simpa only [rankOneOp_norm] using hz)
    exact hi hzero

def planeFrameTerm {ι μ : Type*} (A : PlaneFrame ι μ) (p : ℝ × ℝ) :
    FockTraceClass ι →L[ℂ] FockTraceClass μ :=
  sandwich (A.op p) (A.op p).adjoint

@[simp] lemma plane_frame_term_rank_one {ι μ : Type*} (A : PlaneFrame ι μ)
    (p : ℝ × ℝ) (x y : FockSpace ι) :
    planeFrameTerm A p (rankOneOp x y)=rankOneOp (A.op p x) (A.op p y) := by
  simp only [planeFrameTerm,sandwich_rankOne,ContinuousLinearMap.adjoint_adjoint]

/-- Absolute integral-norm control is established before defining the channel integral. -/
theorem plane_frame_nuclear_integrable {ι μ κ : Type*} [Countable κ]
    (A : PlaneFrame ι μ) (T : FockTraceClass ι) (u v : κ → FockSpace ι)
    (hs : Summable (fun i => ‖u i‖*‖v i‖))
    (ht : HasSum (fun i => rankOneOp (u i) (v i)) T) :
    Integrable (fun p : ℝ × ℝ => planeFrameTerm A p T) ∧
      (∫ p : ℝ × ℝ, ‖planeFrameTerm A p T‖) ≤ ∑' i, ‖u i‖*‖v i‖ := by
  let F := fun i p => rankOneOp (A.op p (u i)) (A.op p (v i))
  have hF (i : κ) : Integrable (F i) := plane_frame_rank_one_integrable A (u i) (v i)
  have hB (i : κ) : (∫ p : ℝ × ℝ, ‖F i p‖) ≤ ‖u i‖*‖v i‖ := by
    simpa only [F,rankOneOp_norm] using plane_frame_product_bound A (u i) (v i)
  have hN : Summable (fun i => ∫ p : ℝ × ℝ, ‖F i p‖) :=
    hs.of_nonneg_of_le (fun i => integral_nonneg (fun p => norm_nonneg _)) hB
  have hS (p : ℝ × ℝ) : HasSum (fun i => F i p) (planeFrameTerm A p T) := by
    simpa only [plane_frame_term_rank_one,F] using (planeFrameTerm A p).hasSum ht
  have hI := bochner_series_integrable volume F _ hF hN (Eventually.of_forall hS)
  have hPN (p : ℝ × ℝ) : Summable (fun i => ‖F i p‖) := by
    apply (hs.mul_left ‖planeFrameTerm A p‖).of_nonneg_of_le (fun i => norm_nonneg _)
    intro i
    simpa only [F,← plane_frame_term_rank_one,rankOneOp_norm] using
      (planeFrameTerm A p).le_opNorm (rankOneOp (u i) (v i))
  let G := fun p : ℝ × ℝ => ∑' i, ‖F i p‖
  have hGN : Summable (fun i => ∫ p : ℝ × ℝ, ‖‖F i p‖‖) := by
    simpa only [norm_norm] using hN
  have hGI := bochner_series_integrable volume (fun i p => ‖F i p‖) G
    (fun i => (hF i).norm) hGN (Eventually.of_forall (fun p => (hPN p).hasSum))
  have hGS := bochner_series_integral volume (fun i p => ‖F i p‖) G
    (fun i => (hF i).norm) hGN (Eventually.of_forall (fun p => (hPN p).hasSum))
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ p : ℝ × ℝ, G p := by
      apply integral_mono hI.norm hGI
      intro p
      change ‖planeFrameTerm A p T‖ ≤ G p
      rw [← (hS p).tsum_eq]
      exact norm_tsum_le_tsum_norm (hPN p)
    _ = ∑' i, ∫ p : ℝ × ℝ, ‖F i p‖ := hGS.tsum_eq.symm
    _ ≤ _ := hN.tsum_le_tsum hB hs

/-- Every complex trace-class input has an integrable original Kraus output,
with integral trace norm at most its original trace norm. -/
theorem plane_frame_integrable_bound {ι μ : Type*} (A : PlaneFrame ι μ)
    (T : FockTraceClass ι) :
    Integrable (fun p : ℝ × ℝ => planeFrameTerm A p T) ∧
      (∫ p : ℝ × ℝ, ‖planeFrameTerm A p T‖) ≤ ‖T‖ := by
  obtain ⟨S,hc,u,v,hs,hb,ht⟩ := trace_class_countable_nuclear_series T
  letI : Countable S := hc.to_subtype
  have h := plane_frame_nuclear_integrable A T u v hs ht
  exact ⟨h.1,h.2.trans hb⟩

end Mukanov.Bosonic

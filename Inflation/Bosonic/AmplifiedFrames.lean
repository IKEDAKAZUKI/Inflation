import Inflation.Bosonic.PlaneFrames

/-! Every external reference is kept. Only the countable support of the
particular square-summable input is used to justify Tonelli and Bochner sums.
No countability assumption is imposed on the reference index type itself. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal

lemma amplified_frame_continuous {ι κ : Type*} (A : PlaneFrame ι ι) :
    Continuous (fun p : ℝ × ℝ => fockAmplifyOperator (κ:=κ) (A.op p)) :=
  (map_continuous (fockAmplify : FockOperator ι →⋆ₐ[ℂ] FockOperator (ι × κ))).comp A.continuous_op

/-- The full-reference square integral is derived from slice Parseval. -/
theorem amplified_frame_square_integral {ι κ : Type*} (A : PlaneFrame ι ι)
    (x : FockSpace (ι × κ)) :
    Integrable (fun p : ℝ × ℝ => ‖fockAmplifyOperator (A.op p) x‖^2) ∧
      (∫ p : ℝ × ℝ, ‖fockAmplifyOperator (A.op p) x‖^2)=‖x‖^2 := by
  classical
  let S : Set κ := Function.support (fun r => ‖fockSlice r x‖^2)
  have hcount : S.Countable := (fock_slice_square_sum x).summable.countable_support
  let : Countable S := hcount.to_subtype
  have hsrc : HasSum (fun r : S => ‖fockSlice r.val x‖^2) (‖x‖^2) :=
    hasSum_subtype_support.mpr (fock_slice_square_sum x)
  have hz (r : κ) (hr : r ∉ S) : fockSlice r x=0 := by
    simpa only [S,Function.mem_support,not_not,sq_eq_zero_iff,norm_eq_zero] using hr
  have hsum (p : ℝ × ℝ) :
      HasSum (fun r : S => ‖A.op p (fockSlice r.val x)‖^2) (‖fockAmplifyOperator (A.op p) x‖^2) := by
    have hs := fock_slice_square_sum (fockAmplifyOperator (A.op p) x)
    simp only [fock_slice_amplify] at hs
    apply (hasSum_subtype_iff_of_support_subset (s:=S) ?_).mpr hs
    intro r hr
    by_contra hnot
    have h0 := hz r hnot
    simp only [Function.mem_support, h0, map_zero, norm_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), ne_eq, not_true_eq_false] at hr
  have hint (r : S) : Integrable (fun p : ℝ × ℝ => ‖A.op p (fockSlice r.val x)‖^2) :=
    (memLp_two_iff_integrable_sq_norm (A.memLp _).1).mp (A.memLp _)
  have hnorm : Summable (fun r : S => ∫ p : ℝ × ℝ, ‖‖A.op p (fockSlice r.val x)‖^2‖) := by
    simpa only [Real.norm_eq_abs,abs_sq,A.normalized] using hsrc.summable
  refine ⟨bochner_series_integrable volume _ _ hint hnorm (Filter.Eventually.of_forall hsum),?_⟩
  have hi := bochner_series_integral volume _ _ hint hnorm (Filter.Eventually.of_forall hsum)
  simp only [A.normalized] at hi
  exact hi.unique hsrc

/-- Actual amplified Kraus frame for arbitrary reference spaces. -/
def amplifiedPlaneFrame {ι : Type*} (A : PlaneFrame ι ι) (κ : Type*) : PlaneFrame (ι × κ) (ι × κ) where
  op := fun p => fockAmplifyOperator (A.op p)
  continuous_op := amplified_frame_continuous A
  memLp := by
    intro x
    apply (memLp_two_iff_integrable_sq_norm
      (((amplified_frame_continuous A).clm_apply continuous_const).aestronglyMeasurable)).mpr
    exact (amplified_frame_square_integral A x).1
  normalized := fun x => (amplified_frame_square_integral A x).2

end Inflation.Bosonic

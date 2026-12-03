import Inflation.Bosonic.TMSVPhaseOutput
import Inflation.Bosonic.TMSVCutoff
import Inflation.Bosonic.TraceControl

/-! Both independent trace-norm limits are transported through an actual
all-reference local unitary channel. The PT of the same output is recovered
from the finite-cutoff coefficient relations and the closed graph theorem.
This unitary special case does not assert arbitrary noisy Gaussian outputs. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

lemma fock_trace_class_neg {ι : Type*} (T : FockOperator ι) (hT : IsFockTraceClass T) :
    IsFockTraceClass (-T) := by simpa only [IsFockTraceClass,CFC.abs_neg] using hT

lemma fock_trace_norm_neg {ι : Type*} (T : FockOperator ι) :
    fockTraceNorm (-T)=fockTraceNorm T := by simp only [fockTraceNorm,CFC.abs_neg]

lemma fock_trace_class_sub_reverse {ι : Type*} (S T : FockOperator ι)
    (h : IsFockTraceClass (S-T)) : IsFockTraceClass (T-S) := by
  simpa only [neg_sub] using fock_trace_class_neg (S-T) h

lemma fock_trace_norm_sub_reverse {ι : Type*} (S T : FockOperator ι) :
    fockTraceNorm (S-T)=fockTraceNorm (T-S) := by
  simpa only [neg_sub] using (fock_trace_norm_neg (S-T)).symm

def tmsvPhaseCutoff (n : ℝ) (z : ℂ) (hz : ‖z‖=1) (K : ℕ) : FockOperator (ℕ × ℕ) :=
  fockUnitaryChannel (numberPhaseUnitary z hz)
    (schmidtDensity (truncateSchmidt (tmsvCoefficient (tmsvParameter n)) K))

def tmsvPhasePTCutoff (n : ℝ) (z : ℂ) (hz : ‖z‖=1) (K : ℕ) : FockOperator (ℕ × ℕ) :=
  fockUnitaryChannel (numberPhaseUnitary z hz)
    (schmidtPartialTranspose (truncateSchmidt (tmsvCoefficient (tmsvParameter n)) K))

/-- The first cutoff is the physical unnormalized density cutoff, the
second is its actual PT. Their errors are not conflated. -/
theorem tmsv_phase_two_cutoff_bounds (n : ℝ) (hn : 0<n) (z : ℂ) (hz : ‖z‖=1) (K : ℕ) :
    fockTrace (tmsvPhaseCutoff n z hz K)=((1-tmsvParameter n^(2*K):ℝ):ℂ) ∧
    HasReferencePartialTranspose (tmsvPhaseCutoff n z hz K) (tmsvPhasePTCutoff n z hz K) ∧
    IsFockTraceClass ((tmsvPhaseOutput n hn z hz).operator-tmsvPhaseCutoff n z hz K) ∧
    fockTraceNorm ((tmsvPhaseOutput n hn z hz).operator-tmsvPhaseCutoff n z hz K)≤2*tmsvParameter n^K ∧
    IsFockTraceClass (tmsvPhaseOutputPT n z hz-tmsvPhasePTCutoff n z hz K) ∧
    fockTraceNorm (tmsvPhaseOutputPT n z hz-tmsvPhasePTCutoff n z hz K)=
      ((1+tmsvParameter n)/(1-tmsvParameter n))*(2*tmsvParameter n^K-tmsvParameter n^(2*K)) := by
  obtain ⟨h0,h1⟩ := tmsv_parameter_range hn
  let U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ) := numberPhaseUnitary z hz
  have hρ := tmsv_density_cutoff_trace_bound h0.le h1 K
  have hpt := tmsv_partial_transpose_truncation_exact h0.le h1 K
  have hρU := fock_unitary_trace_distance U _ _ hρ.1
  have hptU := fock_unitary_trace_distance U _ _ hpt.1
  have hcutPT := schmidt_partial_transpose_correct _
    (truncate_schmidt_summable (tmsvCoefficient (tmsvParameter n)) K)
    (truncate_schmidt_nonneg _ (tmsv_coefficient_nonneg h0.le) K)
  refine ⟨(fock_phase_channel_trace _ _ _).trans (tmsv_truncation_trace h0.le h1 K),
    local_phase_partial_transpose _ _ _ _ hcutPT,hρU.1,hρU.2.trans_le hρ.2,hptU.1,hptU.2.trans hpt.2.1⟩

/-- The concrete output satisfies BOTH independent trace-norm limits. -/
theorem tmsv_phase_two_cutoff_limits (n : ℝ) (hn : 0<n) (z : ℂ) (hz : ‖z‖=1) :
    Tendsto (fun K=>fockTraceNorm ((tmsvPhaseOutput n hn z hz).operator-tmsvPhaseCutoff n z hz K)) atTop (𝓝 0) ∧
    Tendsto (fun K=>fockTraceNorm (tmsvPhaseOutputPT n z hz-tmsvPhasePTCutoff n z hz K)) atTop (𝓝 0) := by
  obtain ⟨h0,h1⟩ := tmsv_parameter_range hn
  have h := tmsv_density_and_PT_cutoff_limits h0.le h1
  have hρ : ∀ K,fockTraceNorm ((tmsvPhaseOutput n hn z hz).operator-tmsvPhaseCutoff n z hz K)=
      fockTraceNorm (schmidtDensity (tmsvCoefficient (tmsvParameter n))-
        schmidtDensity (truncateSchmidt (tmsvCoefficient (tmsvParameter n)) K)) := by
    intro K
    exact (fock_unitary_trace_distance (numberPhaseUnitary z hz) _ _ (tmsv_density_cutoff_trace_bound h0.le h1 K).1).2
  have hpt : ∀ K,fockTraceNorm (tmsvPhaseOutputPT n z hz-tmsvPhasePTCutoff n z hz K)=
      fockTraceNorm (schmidtPartialTranspose (tmsvCoefficient (tmsvParameter n))-
        schmidtPartialTranspose (truncateSchmidt (tmsvCoefficient (tmsvParameter n)) K)) := by
    intro K
    exact (fock_unitary_trace_distance (numberPhaseUnitary z hz) _ _ (tmsv_partial_transpose_truncation_exact h0.le h1 K).1).2
  simpa only [hρ,hpt] using h

/-- A second, independent derivation of the actual output PT relation: it
passes through the two trace-norm limits and the finite-cutoff relations.
No globally bounded/continuous partial transpose is used. -/
theorem tmsv_phase_PT_via_two_limits (n : ℝ) (hn : 0<n) (z : ℂ) (hz : ‖z‖=1) :
    HasReferencePartialTranspose (tmsvPhaseOutput n hn z hz).operator (tmsvPhaseOutputPT n z hz) := by
  have hb := tmsv_phase_two_cutoff_bounds n hn z hz
  have hl := tmsv_phase_two_cutoff_limits n hn z hz
  apply reference_partial_transpose_two_trace_limits (tmsvPhaseCutoff n z hz) (tmsvPhasePTCutoff n z hz)
    (tmsvPhaseOutput n hn z hz).operator (tmsvPhaseOutputPT n z hz)
  · intro K
    exact fock_trace_class_sub_reverse _ _ (hb K).2.2.1
  · intro K
    exact fock_trace_class_sub_reverse _ _ (hb K).2.2.2.2.1
  · simpa only [fock_trace_norm_sub_reverse (tmsvPhaseCutoff n z hz _) _] using hl.1
  · simpa only [fock_trace_norm_sub_reverse (tmsvPhasePTCutoff n z hz _) _] using hl.2
  · intro K
    exact (hb K).2.1

end Inflation.Bosonic

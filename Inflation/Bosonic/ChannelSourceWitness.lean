import Inflation.Bosonic.ChannelSourceMoments
import Inflation.Bosonic.CanonicalPPTWitness

/-! Actual source witnesses obtained from a proved joint moment law.
This generic layer keeps complex implementation definitions opaque while the
source-facing applications construct every required moment hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Inflation.Bosonic
open FockTraceClass

theorem channel_source_positive_pt_threshold (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hcp : Phi.Physical) (hC : HasJointMomentLaw C Phi.X Phi.Y)
    (n : ℝ) (hn : 0 < n) (hp : 0 ≤ (C.sourceTMSVOutputPT n hn).val) :
    Phi.toOneModeGaussianData.GaussianEBScalar := by
  let rho := channelOutputDensity C (sourceTMSV n hn)
  obtain ⟨he,hV⟩ := channel_moment_law_source C Phi.toOneModeGaussianData hC n hn
  exact actual_positive_pt_implies_gaussian_threshold rho he Phi hcp hn hV
    (C.sourceTMSVOutputPT n hn).val (C.source_tmsv_output_pt_domain n hn).2.1 hp

theorem channel_source_npt_of_moment_law (C : FockChannel ℕ ℕ) (Phi : OneModeGaussianData)
    (hC : HasJointMomentLaw C Phi.X Phi.Y) (n : ℝ) (hn : 0 < n)
    (hw : 0 < gaussianWitness Phi) : ¬ 0 ≤ (C.sourceTMSVOutputPT n hn).val := by
  let rho := channelOutputDensity C (sourceTMSV n hn)
  obtain ⟨he,hV⟩ := channel_moment_law_source C Phi hC n hn
  exact actual_existing_pt_npt_of_witness rho he Phi hn hV
    (C.sourceTMSVOutputPT n hn).val (C.source_tmsv_output_pt_domain n hn).2.1 hw

theorem channel_source_log_positive_of_npt (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0 < n)
    (hnpt : ¬ 0 ≤ (C.sourceTMSVOutputPT n hn).val) :
    0 < Real.log ‖C.sourceTMSVOutputPT n hn‖ := by
  have hz := C.source_tmsv_output_log_zero_iff n hn
  apply lt_of_le_of_ne hz.1
  intro heq
  have hp := hz.2.mp heq.symm
  rw [C.source_tmsv_output_canonical_pt n hn] at hp
  exact hnpt hp

theorem channel_source_log_positive_of_moment_law (C : FockChannel ℕ ℕ) (Phi : OneModeGaussianData)
    (hC : HasJointMomentLaw C Phi.X Phi.Y) (n : ℝ) (hn : 0 < n)
    (hw : 0 < gaussianWitness Phi) : 0 < Real.log ‖C.sourceTMSVOutputPT n hn‖ :=
  channel_source_log_positive_of_npt C n hn (channel_source_npt_of_moment_law C Phi hC n hn hw)

theorem channel_not_eb_of_moment_witness (C : FockChannel ℕ ℕ) (Phi : OneModeGaussianData)
    (hC : HasJointMomentLaw C Phi.X Phi.Y) (hw : 0 < gaussianWitness Phi) :
    ¬ C.IsEntanglementBreaking := by
  intro heb
  have hp := channel_source_log_positive_of_moment_law C Phi hC 1 (by norm_num) hw
  rw [C.eb_source_tmsv_log_zero heb 1 (by norm_num)] at hp
  exact lt_irrefl 0 hp

theorem channel_source_zero_implies_threshold (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hcp : Phi.Physical) (hC : HasJointMomentLaw C Phi.X Phi.Y)
    (n : ℝ) (hn : 0 < n) (hz : Real.log ‖C.sourceTMSVOutputPT n hn‖ = 0) :
    Phi.toOneModeGaussianData.GaussianEBScalar := by
  have hp := (C.source_tmsv_output_log_zero_iff n hn).2.mp hz
  rw [C.source_tmsv_output_canonical_pt n hn] at hp
  exact channel_source_positive_pt_threshold C Phi hcp hC n hn hp

end Inflation.Bosonic

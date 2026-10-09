import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch19

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0126 : ObservationWindow :=
  ⟨⟨595,by decide⟩,⟨(73/16:ℚ),(37/8:ℚ)⟩,.after⟩
theorem observation_window_0126_valid : observationWindow0126.Valid := by decide +kernel

def observationWindow0127 : ObservationWindow :=
  ⟨⟨596,by decide⟩,⟨(37/8:ℚ),(75/16:ℚ)⟩,.after⟩
theorem observation_window_0127_valid : observationWindow0127.Valid := by decide +kernel

def observationWindow0128 : ObservationWindow :=
  ⟨⟨597,by decide⟩,⟨(75/16:ℚ),(19/4:ℚ)⟩,.after⟩
theorem observation_window_0128_valid : observationWindow0128.Valid := by decide +kernel

def observationWindow0129 : ObservationWindow :=
  ⟨⟨598,by decide⟩,⟨(19/4:ℚ),(77/16:ℚ)⟩,.after⟩
theorem observation_window_0129_valid : observationWindow0129.Valid := by decide +kernel

def observationWindow0130 : ObservationWindow :=
  ⟨⟨599,by decide⟩,⟨(77/16:ℚ),(39/8:ℚ)⟩,.after⟩
theorem observation_window_0130_valid : observationWindow0130.Valid := by decide +kernel

def observationWindow0131 : ObservationWindow :=
  ⟨⟨600,by decide⟩,⟨(39/8:ℚ),(79/16:ℚ)⟩,.after⟩
theorem observation_window_0131_valid : observationWindow0131.Valid := by decide +kernel

def observationWindowsBatch21 : List ObservationWindow := [observationWindow0126,observationWindow0127,observationWindow0128,observationWindow0129,observationWindow0130,observationWindow0131]
theorem observation_windows_batch21_valid : ∀ w ∈ observationWindowsBatch21,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch21,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0126_valid
  · exact observation_window_0127_valid
  · exact observation_window_0128_valid
  · exact observation_window_0129_valid
  · exact observation_window_0130_valid
  · exact observation_window_0131_valid

theorem observation_windows_batch21_chain :
    ObservationChain (73/16:ℚ) (79/16:ℚ) observationWindowsBatch21 := by decide +kernel

end Mukanov.Bosonic

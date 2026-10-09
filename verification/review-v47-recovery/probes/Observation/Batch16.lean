import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch14

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0096 : ObservationWindow :=
  ⟨⟨565,by decide⟩,⟨(43/16:ℚ),(11/4:ℚ)⟩,.after⟩
theorem observation_window_0096_valid : observationWindow0096.Valid := by decide +kernel

def observationWindow0097 : ObservationWindow :=
  ⟨⟨566,by decide⟩,⟨(11/4:ℚ),(45/16:ℚ)⟩,.after⟩
theorem observation_window_0097_valid : observationWindow0097.Valid := by decide +kernel

def observationWindow0098 : ObservationWindow :=
  ⟨⟨567,by decide⟩,⟨(45/16:ℚ),(23/8:ℚ)⟩,.after⟩
theorem observation_window_0098_valid : observationWindow0098.Valid := by decide +kernel

def observationWindow0099 : ObservationWindow :=
  ⟨⟨568,by decide⟩,⟨(23/8:ℚ),(47/16:ℚ)⟩,.after⟩
theorem observation_window_0099_valid : observationWindow0099.Valid := by decide +kernel

def observationWindow0100 : ObservationWindow :=
  ⟨⟨569,by decide⟩,⟨(47/16:ℚ),(3/1:ℚ)⟩,.after⟩
theorem observation_window_0100_valid : observationWindow0100.Valid := by decide +kernel

def observationWindow0101 : ObservationWindow :=
  ⟨⟨570,by decide⟩,⟨(3/1:ℚ),(49/16:ℚ)⟩,.after⟩
theorem observation_window_0101_valid : observationWindow0101.Valid := by decide +kernel

def observationWindowsBatch16 : List ObservationWindow := [observationWindow0096,observationWindow0097,observationWindow0098,observationWindow0099,observationWindow0100,observationWindow0101]
theorem observation_windows_batch16_valid : ∀ w ∈ observationWindowsBatch16,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch16,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0096_valid
  · exact observation_window_0097_valid
  · exact observation_window_0098_valid
  · exact observation_window_0099_valid
  · exact observation_window_0100_valid
  · exact observation_window_0101_valid

theorem observation_windows_batch16_chain :
    ObservationChain (43/16:ℚ) (49/16:ℚ) observationWindowsBatch16 := by decide +kernel

end Mukanov.Bosonic

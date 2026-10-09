import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch13

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0090 : ObservationWindow :=
  ⟨⟨559,by decide⟩,⟨(37/16:ℚ),(19/8:ℚ)⟩,.after⟩
theorem observation_window_0090_valid : observationWindow0090.Valid := by decide +kernel

def observationWindow0091 : ObservationWindow :=
  ⟨⟨560,by decide⟩,⟨(19/8:ℚ),(39/16:ℚ)⟩,.after⟩
theorem observation_window_0091_valid : observationWindow0091.Valid := by decide +kernel

def observationWindow0092 : ObservationWindow :=
  ⟨⟨561,by decide⟩,⟨(39/16:ℚ),(5/2:ℚ)⟩,.after⟩
theorem observation_window_0092_valid : observationWindow0092.Valid := by decide +kernel

def observationWindow0093 : ObservationWindow :=
  ⟨⟨562,by decide⟩,⟨(5/2:ℚ),(41/16:ℚ)⟩,.after⟩
theorem observation_window_0093_valid : observationWindow0093.Valid := by decide +kernel

def observationWindow0094 : ObservationWindow :=
  ⟨⟨563,by decide⟩,⟨(41/16:ℚ),(21/8:ℚ)⟩,.after⟩
theorem observation_window_0094_valid : observationWindow0094.Valid := by decide +kernel

def observationWindow0095 : ObservationWindow :=
  ⟨⟨564,by decide⟩,⟨(21/8:ℚ),(43/16:ℚ)⟩,.after⟩
theorem observation_window_0095_valid : observationWindow0095.Valid := by decide +kernel

def observationWindowsBatch15 : List ObservationWindow := [observationWindow0090,observationWindow0091,observationWindow0092,observationWindow0093,observationWindow0094,observationWindow0095]
theorem observation_windows_batch15_valid : ∀ w ∈ observationWindowsBatch15,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch15,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0090_valid
  · exact observation_window_0091_valid
  · exact observation_window_0092_valid
  · exact observation_window_0093_valid
  · exact observation_window_0094_valid
  · exact observation_window_0095_valid

theorem observation_windows_batch15_chain :
    ObservationChain (37/16:ℚ) (43/16:ℚ) observationWindowsBatch15 := by decide +kernel

end Mukanov.Bosonic

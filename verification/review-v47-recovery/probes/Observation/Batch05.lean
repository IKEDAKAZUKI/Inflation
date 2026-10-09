import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch03

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0030 : ObservationWindow :=
  ⟨⟨503,by decide⟩,⟨(-19/16:ℚ),(-9/8:ℚ)⟩,.before⟩
theorem observation_window_0030_valid : observationWindow0030.Valid := by decide +kernel

def observationWindow0031 : ObservationWindow :=
  ⟨⟨504,by decide⟩,⟨(-9/8:ℚ),(-17/16:ℚ)⟩,.before⟩
theorem observation_window_0031_valid : observationWindow0031.Valid := by decide +kernel

def observationWindow0032 : ObservationWindow :=
  ⟨⟨505,by decide⟩,⟨(-17/16:ℚ),(-1/1:ℚ)⟩,.before⟩
theorem observation_window_0032_valid : observationWindow0032.Valid := by decide +kernel

def observationWindow0033 : ObservationWindow :=
  ⟨⟨506,by decide⟩,⟨(-1/1:ℚ),(-15/16:ℚ)⟩,.before⟩
theorem observation_window_0033_valid : observationWindow0033.Valid := by decide +kernel

def observationWindow0034 : ObservationWindow :=
  ⟨⟨507,by decide⟩,⟨(-15/16:ℚ),(-7/8:ℚ)⟩,.before⟩
theorem observation_window_0034_valid : observationWindow0034.Valid := by decide +kernel

def observationWindow0035 : ObservationWindow :=
  ⟨⟨508,by decide⟩,⟨(-7/8:ℚ),(-13/16:ℚ)⟩,.before⟩
theorem observation_window_0035_valid : observationWindow0035.Valid := by decide +kernel

def observationWindowsBatch05 : List ObservationWindow := [observationWindow0030,observationWindow0031,observationWindow0032,observationWindow0033,observationWindow0034,observationWindow0035]
theorem observation_windows_batch05_valid : ∀ w ∈ observationWindowsBatch05,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch05,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0030_valid
  · exact observation_window_0031_valid
  · exact observation_window_0032_valid
  · exact observation_window_0033_valid
  · exact observation_window_0034_valid
  · exact observation_window_0035_valid

theorem observation_windows_batch05_chain :
    ObservationChain (-19/16:ℚ) (-13/16:ℚ) observationWindowsBatch05 := by decide +kernel

end Mukanov.Bosonic

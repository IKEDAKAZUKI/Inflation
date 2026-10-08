import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch09

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0066 : ObservationWindow :=
  ⟨⟨537,by decide⟩,⟨(15/16:ℚ),(4075/4096:ℚ)⟩,.between⟩
theorem observation_window_0066_valid : observationWindow0066.Valid := by decide +kernel

def observationWindow0067 : ObservationWindow :=
  ⟨⟨537,by decide⟩,⟨(4075/4096:ℚ),(1019/1024:ℚ)⟩,.secondRoot⟩
theorem observation_window_0067_valid : observationWindow0067.Valid := by decide +kernel

def observationWindow0068 : ObservationWindow :=
  ⟨⟨537,by decide⟩,⟨(1019/1024:ℚ),(1/1:ℚ)⟩,.after⟩
theorem observation_window_0068_valid : observationWindow0068.Valid := by decide +kernel

def observationWindow0069 : ObservationWindow :=
  ⟨⟨538,by decide⟩,⟨(1/1:ℚ),(17/16:ℚ)⟩,.after⟩
theorem observation_window_0069_valid : observationWindow0069.Valid := by decide +kernel

def observationWindow0070 : ObservationWindow :=
  ⟨⟨539,by decide⟩,⟨(17/16:ℚ),(9/8:ℚ)⟩,.after⟩
theorem observation_window_0070_valid : observationWindow0070.Valid := by decide +kernel

def observationWindow0071 : ObservationWindow :=
  ⟨⟨540,by decide⟩,⟨(9/8:ℚ),(19/16:ℚ)⟩,.after⟩
theorem observation_window_0071_valid : observationWindow0071.Valid := by decide +kernel

def observationWindowsBatch11 : List ObservationWindow := [observationWindow0066,observationWindow0067,observationWindow0068,observationWindow0069,observationWindow0070,observationWindow0071]
theorem observation_windows_batch11_valid : ∀ w ∈ observationWindowsBatch11,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch11,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0066_valid
  · exact observation_window_0067_valid
  · exact observation_window_0068_valid
  · exact observation_window_0069_valid
  · exact observation_window_0070_valid
  · exact observation_window_0071_valid

theorem observation_windows_batch11_chain :
    ObservationChain (15/16:ℚ) (19/16:ℚ) observationWindowsBatch11 := by decide +kernel

end Mukanov.Bosonic

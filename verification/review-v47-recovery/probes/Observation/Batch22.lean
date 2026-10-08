import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch20

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0132 : ObservationWindow :=
  ⟨⟨601,by decide⟩,⟨(79/16:ℚ),(5/1:ℚ)⟩,.after⟩
theorem observation_window_0132_valid : observationWindow0132.Valid := by decide +kernel

def observationWindow0133 : ObservationWindow :=
  ⟨⟨602,by decide⟩,⟨(5/1:ℚ),(81/16:ℚ)⟩,.after⟩
theorem observation_window_0133_valid : observationWindow0133.Valid := by decide +kernel

def observationWindow0134 : ObservationWindow :=
  ⟨⟨603,by decide⟩,⟨(81/16:ℚ),(41/8:ℚ)⟩,.after⟩
theorem observation_window_0134_valid : observationWindow0134.Valid := by decide +kernel

def observationWindow0135 : ObservationWindow :=
  ⟨⟨604,by decide⟩,⟨(41/8:ℚ),(83/16:ℚ)⟩,.after⟩
theorem observation_window_0135_valid : observationWindow0135.Valid := by decide +kernel

def observationWindow0136 : ObservationWindow :=
  ⟨⟨605,by decide⟩,⟨(83/16:ℚ),(21/4:ℚ)⟩,.after⟩
theorem observation_window_0136_valid : observationWindow0136.Valid := by decide +kernel

def observationWindow0137 : ObservationWindow :=
  ⟨⟨606,by decide⟩,⟨(21/4:ℚ),(85/16:ℚ)⟩,.after⟩
theorem observation_window_0137_valid : observationWindow0137.Valid := by decide +kernel

def observationWindowsBatch22 : List ObservationWindow := [observationWindow0132,observationWindow0133,observationWindow0134,observationWindow0135,observationWindow0136,observationWindow0137]
theorem observation_windows_batch22_valid : ∀ w ∈ observationWindowsBatch22,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch22,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0132_valid
  · exact observation_window_0133_valid
  · exact observation_window_0134_valid
  · exact observation_window_0135_valid
  · exact observation_window_0136_valid
  · exact observation_window_0137_valid

theorem observation_windows_batch22_chain :
    ObservationChain (79/16:ℚ) (85/16:ℚ) observationWindowsBatch22 := by decide +kernel

end Mukanov.Bosonic

import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch18

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0120 : ObservationWindow :=
  ⟨⟨589,by decide⟩,⟨(67/16:ℚ),(17/4:ℚ)⟩,.after⟩
theorem observation_window_0120_valid : observationWindow0120.Valid := by decide +kernel

def observationWindow0121 : ObservationWindow :=
  ⟨⟨590,by decide⟩,⟨(17/4:ℚ),(69/16:ℚ)⟩,.after⟩
theorem observation_window_0121_valid : observationWindow0121.Valid := by decide +kernel

def observationWindow0122 : ObservationWindow :=
  ⟨⟨591,by decide⟩,⟨(69/16:ℚ),(35/8:ℚ)⟩,.after⟩
theorem observation_window_0122_valid : observationWindow0122.Valid := by decide +kernel

def observationWindow0123 : ObservationWindow :=
  ⟨⟨592,by decide⟩,⟨(35/8:ℚ),(71/16:ℚ)⟩,.after⟩
theorem observation_window_0123_valid : observationWindow0123.Valid := by decide +kernel

def observationWindow0124 : ObservationWindow :=
  ⟨⟨593,by decide⟩,⟨(71/16:ℚ),(9/2:ℚ)⟩,.after⟩
theorem observation_window_0124_valid : observationWindow0124.Valid := by decide +kernel

def observationWindow0125 : ObservationWindow :=
  ⟨⟨594,by decide⟩,⟨(9/2:ℚ),(73/16:ℚ)⟩,.after⟩
theorem observation_window_0125_valid : observationWindow0125.Valid := by decide +kernel

def observationWindowsBatch20 : List ObservationWindow := [observationWindow0120,observationWindow0121,observationWindow0122,observationWindow0123,observationWindow0124,observationWindow0125]
theorem observation_windows_batch20_valid : ∀ w ∈ observationWindowsBatch20,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch20,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0120_valid
  · exact observation_window_0121_valid
  · exact observation_window_0122_valid
  · exact observation_window_0123_valid
  · exact observation_window_0124_valid
  · exact observation_window_0125_valid

theorem observation_windows_batch20_chain :
    ObservationChain (67/16:ℚ) (73/16:ℚ) observationWindowsBatch20 := by decide +kernel

end Mukanov.Bosonic

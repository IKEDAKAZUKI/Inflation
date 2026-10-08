import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch07

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0054 : ObservationWindow :=
  ⟨⟨525,by decide⟩,⟨(3/16:ℚ),(1/4:ℚ)⟩,.between⟩
theorem observation_window_0054_valid : observationWindow0054.Valid := by decide +kernel

def observationWindow0055 : ObservationWindow :=
  ⟨⟨526,by decide⟩,⟨(1/4:ℚ),(5/16:ℚ)⟩,.between⟩
theorem observation_window_0055_valid : observationWindow0055.Valid := by decide +kernel

def observationWindow0056 : ObservationWindow :=
  ⟨⟨527,by decide⟩,⟨(5/16:ℚ),(3/8:ℚ)⟩,.between⟩
theorem observation_window_0056_valid : observationWindow0056.Valid := by decide +kernel

def observationWindow0057 : ObservationWindow :=
  ⟨⟨528,by decide⟩,⟨(3/8:ℚ),(7/16:ℚ)⟩,.between⟩
theorem observation_window_0057_valid : observationWindow0057.Valid := by decide +kernel

def observationWindow0058 : ObservationWindow :=
  ⟨⟨529,by decide⟩,⟨(7/16:ℚ),(1/2:ℚ)⟩,.between⟩
theorem observation_window_0058_valid : observationWindow0058.Valid := by decide +kernel

def observationWindow0059 : ObservationWindow :=
  ⟨⟨530,by decide⟩,⟨(1/2:ℚ),(9/16:ℚ)⟩,.between⟩
theorem observation_window_0059_valid : observationWindow0059.Valid := by decide +kernel

def observationWindowsBatch09 : List ObservationWindow := [observationWindow0054,observationWindow0055,observationWindow0056,observationWindow0057,observationWindow0058,observationWindow0059]
theorem observation_windows_batch09_valid : ∀ w ∈ observationWindowsBatch09,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch09,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0054_valid
  · exact observation_window_0055_valid
  · exact observation_window_0056_valid
  · exact observation_window_0057_valid
  · exact observation_window_0058_valid
  · exact observation_window_0059_valid

theorem observation_windows_batch09_chain :
    ObservationChain (3/16:ℚ) (9/16:ℚ) observationWindowsBatch09 := by decide +kernel

end Mukanov.Bosonic

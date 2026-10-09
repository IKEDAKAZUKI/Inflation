import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch03

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0054 : ObservationWindow :=
  ⟨⟨525,by decide⟩,⟨(3/16:ℚ),(1/4:ℚ)⟩,.between⟩
theorem integer_observation_window_0054_valid : IntegerObservation.Valid integerObservationWindow0054 := by decide +kernel

def integerObservationWindow0055 : ObservationWindow :=
  ⟨⟨526,by decide⟩,⟨(1/4:ℚ),(5/16:ℚ)⟩,.between⟩
theorem integer_observation_window_0055_valid : IntegerObservation.Valid integerObservationWindow0055 := by decide +kernel

def integerObservationWindow0056 : ObservationWindow :=
  ⟨⟨527,by decide⟩,⟨(5/16:ℚ),(3/8:ℚ)⟩,.between⟩
theorem integer_observation_window_0056_valid : IntegerObservation.Valid integerObservationWindow0056 := by decide +kernel

def integerObservationWindow0057 : ObservationWindow :=
  ⟨⟨528,by decide⟩,⟨(3/8:ℚ),(7/16:ℚ)⟩,.between⟩
theorem integer_observation_window_0057_valid : IntegerObservation.Valid integerObservationWindow0057 := by decide +kernel

def integerObservationWindow0058 : ObservationWindow :=
  ⟨⟨529,by decide⟩,⟨(7/16:ℚ),(1/2:ℚ)⟩,.between⟩
theorem integer_observation_window_0058_valid : IntegerObservation.Valid integerObservationWindow0058 := by decide +kernel

def integerObservationWindow0059 : ObservationWindow :=
  ⟨⟨530,by decide⟩,⟨(1/2:ℚ),(9/16:ℚ)⟩,.between⟩
theorem integer_observation_window_0059_valid : IntegerObservation.Valid integerObservationWindow0059 := by decide +kernel

def integerObservationWindowsBatch09 : List ObservationWindow := [integerObservationWindow0054,integerObservationWindow0055,integerObservationWindow0056,integerObservationWindow0057,integerObservationWindow0058,integerObservationWindow0059]
theorem integer_observation_windows_batch09_valid : ∀ w ∈ integerObservationWindowsBatch09,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch09,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0054_valid
  · exact integer_observation_window_0055_valid
  · exact integer_observation_window_0056_valid
  · exact integer_observation_window_0057_valid
  · exact integer_observation_window_0058_valid
  · exact integer_observation_window_0059_valid

theorem integer_observation_windows_batch09_chain :
    ObservationChain (3/16:ℚ) (9/16:ℚ) integerObservationWindowsBatch09 := by decide +kernel

end Mukanov.Bosonic

import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch15

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0126 : ObservationWindow :=
  ⟨⟨595,by decide⟩,⟨(73/16:ℚ),(37/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0126_valid : IntegerObservation.Valid integerObservationWindow0126 := by decide +kernel

def integerObservationWindow0127 : ObservationWindow :=
  ⟨⟨596,by decide⟩,⟨(37/8:ℚ),(75/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0127_valid : IntegerObservation.Valid integerObservationWindow0127 := by decide +kernel

def integerObservationWindow0128 : ObservationWindow :=
  ⟨⟨597,by decide⟩,⟨(75/16:ℚ),(19/4:ℚ)⟩,.after⟩
theorem integer_observation_window_0128_valid : IntegerObservation.Valid integerObservationWindow0128 := by decide +kernel

def integerObservationWindow0129 : ObservationWindow :=
  ⟨⟨598,by decide⟩,⟨(19/4:ℚ),(77/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0129_valid : IntegerObservation.Valid integerObservationWindow0129 := by decide +kernel

def integerObservationWindow0130 : ObservationWindow :=
  ⟨⟨599,by decide⟩,⟨(77/16:ℚ),(39/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0130_valid : IntegerObservation.Valid integerObservationWindow0130 := by decide +kernel

def integerObservationWindow0131 : ObservationWindow :=
  ⟨⟨600,by decide⟩,⟨(39/8:ℚ),(79/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0131_valid : IntegerObservation.Valid integerObservationWindow0131 := by decide +kernel

def integerObservationWindowsBatch21 : List ObservationWindow := [integerObservationWindow0126,integerObservationWindow0127,integerObservationWindow0128,integerObservationWindow0129,integerObservationWindow0130,integerObservationWindow0131]
theorem integer_observation_windows_batch21_valid : ∀ w ∈ integerObservationWindowsBatch21,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch21,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0126_valid
  · exact integer_observation_window_0127_valid
  · exact integer_observation_window_0128_valid
  · exact integer_observation_window_0129_valid
  · exact integer_observation_window_0130_valid
  · exact integer_observation_window_0131_valid

theorem integer_observation_windows_batch21_chain :
    ObservationChain (73/16:ℚ) (79/16:ℚ) integerObservationWindowsBatch21 := by decide +kernel

end Mukanov.Bosonic

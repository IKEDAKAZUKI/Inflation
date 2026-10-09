import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch14

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0120 : ObservationWindow :=
  ⟨⟨589,by decide⟩,⟨(67/16:ℚ),(17/4:ℚ)⟩,.after⟩
theorem integer_observation_window_0120_valid : IntegerObservation.Valid integerObservationWindow0120 := by decide +kernel

def integerObservationWindow0121 : ObservationWindow :=
  ⟨⟨590,by decide⟩,⟨(17/4:ℚ),(69/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0121_valid : IntegerObservation.Valid integerObservationWindow0121 := by decide +kernel

def integerObservationWindow0122 : ObservationWindow :=
  ⟨⟨591,by decide⟩,⟨(69/16:ℚ),(35/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0122_valid : IntegerObservation.Valid integerObservationWindow0122 := by decide +kernel

def integerObservationWindow0123 : ObservationWindow :=
  ⟨⟨592,by decide⟩,⟨(35/8:ℚ),(71/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0123_valid : IntegerObservation.Valid integerObservationWindow0123 := by decide +kernel

def integerObservationWindow0124 : ObservationWindow :=
  ⟨⟨593,by decide⟩,⟨(71/16:ℚ),(9/2:ℚ)⟩,.after⟩
theorem integer_observation_window_0124_valid : IntegerObservation.Valid integerObservationWindow0124 := by decide +kernel

def integerObservationWindow0125 : ObservationWindow :=
  ⟨⟨594,by decide⟩,⟨(9/2:ℚ),(73/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0125_valid : IntegerObservation.Valid integerObservationWindow0125 := by decide +kernel

def integerObservationWindowsBatch20 : List ObservationWindow := [integerObservationWindow0120,integerObservationWindow0121,integerObservationWindow0122,integerObservationWindow0123,integerObservationWindow0124,integerObservationWindow0125]
theorem integer_observation_windows_batch20_valid : ∀ w ∈ integerObservationWindowsBatch20,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch20,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0120_valid
  · exact integer_observation_window_0121_valid
  · exact integer_observation_window_0122_valid
  · exact integer_observation_window_0123_valid
  · exact integer_observation_window_0124_valid
  · exact integer_observation_window_0125_valid

theorem integer_observation_windows_batch20_chain :
    ObservationChain (67/16:ℚ) (73/16:ℚ) integerObservationWindowsBatch20 := by decide +kernel

end Mukanov.Bosonic

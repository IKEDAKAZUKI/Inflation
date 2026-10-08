import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch02

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0048 : ObservationWindow :=
  ⟨⟨519,by decide⟩,⟨(-3/16:ℚ),(-1/8:ℚ)⟩,.between⟩
theorem integer_observation_window_0048_valid : IntegerObservation.Valid integerObservationWindow0048 := by decide +kernel

def integerObservationWindow0049 : ObservationWindow :=
  ⟨⟨520,by decide⟩,⟨(-1/8:ℚ),(-1/16:ℚ)⟩,.between⟩
theorem integer_observation_window_0049_valid : IntegerObservation.Valid integerObservationWindow0049 := by decide +kernel

def integerObservationWindow0050 : ObservationWindow :=
  ⟨⟨521,by decide⟩,⟨(-1/16:ℚ),(0/1:ℚ)⟩,.between⟩
theorem integer_observation_window_0050_valid : IntegerObservation.Valid integerObservationWindow0050 := by decide +kernel

def integerObservationWindow0051 : ObservationWindow :=
  ⟨⟨522,by decide⟩,⟨(0/1:ℚ),(1/16:ℚ)⟩,.between⟩
theorem integer_observation_window_0051_valid : IntegerObservation.Valid integerObservationWindow0051 := by decide +kernel

def integerObservationWindow0052 : ObservationWindow :=
  ⟨⟨523,by decide⟩,⟨(1/16:ℚ),(1/8:ℚ)⟩,.between⟩
theorem integer_observation_window_0052_valid : IntegerObservation.Valid integerObservationWindow0052 := by decide +kernel

def integerObservationWindow0053 : ObservationWindow :=
  ⟨⟨524,by decide⟩,⟨(1/8:ℚ),(3/16:ℚ)⟩,.between⟩
theorem integer_observation_window_0053_valid : IntegerObservation.Valid integerObservationWindow0053 := by decide +kernel

def integerObservationWindowsBatch08 : List ObservationWindow := [integerObservationWindow0048,integerObservationWindow0049,integerObservationWindow0050,integerObservationWindow0051,integerObservationWindow0052,integerObservationWindow0053]
theorem integer_observation_windows_batch08_valid : ∀ w ∈ integerObservationWindowsBatch08,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch08,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0048_valid
  · exact integer_observation_window_0049_valid
  · exact integer_observation_window_0050_valid
  · exact integer_observation_window_0051_valid
  · exact integer_observation_window_0052_valid
  · exact integer_observation_window_0053_valid

theorem integer_observation_windows_batch08_chain :
    ObservationChain (-3/16:ℚ) (3/16:ℚ) integerObservationWindowsBatch08 := by decide +kernel

end Mukanov.Bosonic

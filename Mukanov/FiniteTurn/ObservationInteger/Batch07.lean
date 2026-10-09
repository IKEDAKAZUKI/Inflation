import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch01

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0042 : ObservationWindow :=
  ⟨⟨515,by decide⟩,⟨(-7/16:ℚ),(-3/8:ℚ)⟩,.before⟩
theorem integer_observation_window_0042_valid : IntegerObservation.Valid integerObservationWindow0042 := by decide +kernel

def integerObservationWindow0043 : ObservationWindow :=
  ⟨⟨516,by decide⟩,⟨(-3/8:ℚ),(-5/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0043_valid : IntegerObservation.Valid integerObservationWindow0043 := by decide +kernel

def integerObservationWindow0044 : ObservationWindow :=
  ⟨⟨517,by decide⟩,⟨(-5/16:ℚ),(-575/2048:ℚ)⟩,.before⟩
theorem integer_observation_window_0044_valid : IntegerObservation.Valid integerObservationWindow0044 := by decide +kernel

def integerObservationWindow0045 : ObservationWindow :=
  ⟨⟨517,by decide⟩,⟨(-575/2048:ℚ),(-1149/4096:ℚ)⟩,.firstRoot⟩
theorem integer_observation_window_0045_valid : IntegerObservation.Valid integerObservationWindow0045 := by decide +kernel

def integerObservationWindow0046 : ObservationWindow :=
  ⟨⟨517,by decide⟩,⟨(-1149/4096:ℚ),(-1/4:ℚ)⟩,.between⟩
theorem integer_observation_window_0046_valid : IntegerObservation.Valid integerObservationWindow0046 := by decide +kernel

def integerObservationWindow0047 : ObservationWindow :=
  ⟨⟨518,by decide⟩,⟨(-1/4:ℚ),(-3/16:ℚ)⟩,.between⟩
theorem integer_observation_window_0047_valid : IntegerObservation.Valid integerObservationWindow0047 := by decide +kernel

def integerObservationWindowsBatch07 : List ObservationWindow := [integerObservationWindow0042,integerObservationWindow0043,integerObservationWindow0044,integerObservationWindow0045,integerObservationWindow0046,integerObservationWindow0047]
theorem integer_observation_windows_batch07_valid : ∀ w ∈ integerObservationWindowsBatch07,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch07,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0042_valid
  · exact integer_observation_window_0043_valid
  · exact integer_observation_window_0044_valid
  · exact integer_observation_window_0045_valid
  · exact integer_observation_window_0046_valid
  · exact integer_observation_window_0047_valid

theorem integer_observation_windows_batch07_chain :
    ObservationChain (-7/16:ℚ) (-3/16:ℚ) integerObservationWindowsBatch07 := by decide +kernel

end Mukanov.Bosonic

import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links11
import Mukanov.FiniteTurn.Cells.Batch14

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch14_linked :
    AnchoredCellChain ((-237/64):ℚ) originalCell0447.rightAnchor ((-21/8):ℚ) originalCell0479.rightAnchor originalCellsBatch14 := by
  decide +kernel

end Mukanov

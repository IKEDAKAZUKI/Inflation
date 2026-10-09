import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links03
import Mukanov.FiniteTurn.Cells.Batch06

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch06_linked :
    AnchoredCellChain ((-707/128):ℚ) originalCell0191.rightAnchor ((-691/128):ℚ) originalCell0223.rightAnchor originalCellsBatch06 := by
  decide +kernel

end Mukanov

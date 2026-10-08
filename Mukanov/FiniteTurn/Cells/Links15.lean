import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links12
import Mukanov.FiniteTurn.Cells.Batch15

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch15_linked :
    AnchoredCellChain ((-21/8):ℚ) originalCell0479.rightAnchor ((-5/8):ℚ) originalCell0511.rightAnchor originalCellsBatch15 := by
  decide +kernel

end Mukanov

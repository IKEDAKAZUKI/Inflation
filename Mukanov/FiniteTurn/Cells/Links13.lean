import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links10
import Mukanov.FiniteTurn.Cells.Batch13

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch13_linked :
    AnchoredCellChain ((-269/64):ℚ) originalCell0415.rightAnchor ((-237/64):ℚ) originalCell0447.rightAnchor originalCellsBatch13 := by
  decide +kernel

end Mukanov

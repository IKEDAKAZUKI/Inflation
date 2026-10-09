import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links06
import Mukanov.FiniteTurn.Cells.Batch09

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch09_linked :
    AnchoredCellChain ((-659/128):ℚ) originalCell0287.rightAnchor ((-321/64):ℚ) originalCell0319.rightAnchor originalCellsBatch09 := by
  decide +kernel

end Mukanov

import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links13
import Mukanov.FiniteTurn.Cells.Batch16

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch16_linked :
    AnchoredCellChain ((-5/8):ℚ) originalCell0511.rightAnchor ((11/8):ℚ) originalCell0543.rightAnchor originalCellsBatch16 := by
  decide +kernel

end Mukanov

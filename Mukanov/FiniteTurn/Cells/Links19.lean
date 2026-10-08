import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links16
import Mukanov.FiniteTurn.Cells.Batch19

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch19_linked :
    AnchoredCellChain ((43/8):ℚ) originalCell0607.rightAnchor (6:ℚ) originalCell0617.rightAnchor originalCellsBatch19 := by
  decide +kernel

end Mukanov

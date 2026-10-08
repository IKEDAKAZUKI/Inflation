import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links15
import Mukanov.FiniteTurn.Cells.Batch18

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch18_linked :
    AnchoredCellChain ((27/8):ℚ) originalCell0575.rightAnchor ((43/8):ℚ) originalCell0607.rightAnchor originalCellsBatch18 := by
  decide +kernel

end Mukanov

import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links07
import Mukanov.FiniteTurn.Cells.Batch10

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch10_linked :
    AnchoredCellChain ((-321/64):ℚ) originalCell0319.rightAnchor ((-305/64):ℚ) originalCell0351.rightAnchor originalCellsBatch10 := by
  decide +kernel

end Mukanov

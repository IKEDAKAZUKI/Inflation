import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links09
import Mukanov.FiniteTurn.Cells.Batch12

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch12_linked :
    AnchoredCellChain ((-289/64):ℚ) originalCell0383.rightAnchor ((-269/64):ℚ) originalCell0415.rightAnchor originalCellsBatch12 := by
  decide +kernel

end Mukanov
